import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128826__k12
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dk:aK:=BitVec.allOnes 64
def gh (a:aK):aK := ~~~a
def bA (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dk
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dq (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fx {u d} (h:aL u d) (a b:aK):bA d a b = bA (dq d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dq,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem ic {u d} (h:aL u d):aL u (dq d) ∧ dq (dq d) = d:=by
  rcases aM h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aD:aK):Nat → Finset aK → Prop
  | 0,S=>S = {aD} ∧ aJ aD
  | k + 1,S => ∃ (U:Finset aK) (a b:aK) (d:Nat),aL u d ∧ S = insert a (insert b U) ∧
      aJ a ∧ aJ b ∧ a ≠ b ∧
      bA d a b ∉ insert a (insert b U) ∧ Live u aD k (insert (bA d a b) U)
theorem Live.stop {u} {aD:aK} (hp:aJ aD):Live u aD 0 {aD}:=⟨rfl,hp⟩
theorem Live.binary {u} {aD:aK} {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
    (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
    (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bA d a b) U)) :
    Live u aD (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aD:aK} {bf : ∀ (k:Nat) (S:Finset aK),Live u aD k S → Prop}
    (stop : ∀ (hp:aJ aD),bf 0 {aD} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
      (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bA d a b) U)),
      bf k (insert (bA d a b) U) tail →
      bf (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aK} (h:Live u aD k S):bf k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dy {u aD k S} (h:Live u aD k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma ik {u aD k S} (h:Live u aD k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bA d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aT) (a:aK):Bool:=a.getLsbD i.val
private lemma ba (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bq (i):bit i dk = true:=by simp only [bit,dk,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cp (i) (a:aK):bit i (gh a) = !(bit i a):=by simp only [bit,gh,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bY (i d) (a b:aK):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aY {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cv (u:Bool) (a:aK):aK:=if u && bit 0 a then gh a else a
theorem it (a:aK):cv false a = a:=rfl
theorem ld (a:aK):bit 0 (cv true a) = false:=by
  cases h:bit 0 a <;> simp only [cv,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cp,Bool.not_true]
theorem gy {u} {a:aK} (h:bit 0 a = false):cv u a = a:=by simp only [cv,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem j8 (a:aK):gh (gh a) = a:=by simp only [gh,BitVec.not_not]
theorem hU (a:aK):cv true (gh a) = cv true a:=by
  cases h:bit 0 a <;> simp only [cv,cp,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,j8]
theorem gA {a:aK} (h:aJ (gh a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gB {u} {a:aK} (h:aJ (cv u a)):aJ a:=by
  unfold cv at h
  split at h
  · exact gA h
  · exact h
def bU (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aK):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem iu (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cv true (bU d a b) = bA e (cv true a) (cv true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aY
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cv,bQ,ha,hb,bY,cp,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dk
  | .or=>xs.foldr (bU true) zero
  | .not=>gh (xs.headD zero)
  | _=>zero
def bN:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cK (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cv u v)
private lemma fy (a:aK) :
    bA 0 a dk = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dk = dk ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dk a = a ∧ bA 1 dk a = dk:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aY <;> intro i <;>
    simp only [bY,ba,bq,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma j7:gh zero = dk ∧ gh dk = zero:=by decide
private lemma cR {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dk ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dk
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cJ (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bA d a b
private lemma gH {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dk ∧ b ≠ dk) :
    aS w (bA d a b) ∨ cJ u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dk:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fy a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fy b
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
theorem dJ (a:aK):cv true a ≠ dk:=by
  intro h
  have:=ld a
  rw [h,bq] at this
  exact Bool.noConfusion this
theorem eP {u w a b} (d:Bool) (ha:cK u w a) (hb:cK u w b) :
    cK u w (bU d a b) ∨ cJ u w (cv u (bU d a b)):=by
  cases u
  · have e:bU d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gH (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cK
    simp only [it] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=iu d a b
    unfold cK
    rw [eq]
    exact gH e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dJ a,dJ b⟩)
theorem bV {u w} {v:aK} (h:v = zero ∨ v = dk):cK u w v:=by
  refine Or.inr fun hp => ?_
  have:=gB hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c8 {u} (w:List aK) (i:Nat):cK u (w.map (cv u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem kf {w a} (h:cK true w a):cK true w (gh a):=by
  unfold cK
  rwa [hU]
def aV (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iF (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aV g = false) :
    cK u (w.map (cv u)) (gv w g) ∨ (aV g = false ∧ cJ u (w.map (cv u)) (cv u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cK u (w.map (cv u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dk)) ∨
      cJ u (w.map (cv u)) (cv u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dk))):=by
    have unit (v:aK):bU d v (if d then zero else dk) = v:=by
      apply aY
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bq,Bool.and_true];simp only [ite_true,bQ,ba,Bool.or_false]]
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
          exact eP d (c8 w i) (c8 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,j7]))
    | cons i l=>exact kf (c8 w i)
private lemma eQ {u aD} {w:List aK} {z:aK} {k S c} (h:Live u aD k S)
    (hz:aS w z ∨ (c = 1 ∧ cJ u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aD k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dy h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bA d a b)
        have ht:Live u aD k (insert (bA d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma kj {u aD} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aV g = false)
    (hp:aJ aD) (hout:aD ∈ (bN gs w).map (cv u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aV g) ∧ Live u aD k S ∧ ∀ a ∈ S,a ∈ w.map (cv u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aD},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iF u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cv u)) (cv u (gv w g)) ∨
        ((if aV g then 0 else 1) = 1 ∧ cJ u (w.map (cv u)) (cv u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eQ ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aV g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma iA (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma li (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,iA]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bq _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact ba _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (gh zero) = !false
      rw [cp,ba]
    | cons a l=>exact cp _ _
private lemma fa (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,li i g w (hg g (List.mem_cons_self ..))]
abbrev aA (R:Type):=R → Bool
def fw {R} (a:aA R):aA R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:aA R):aA R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dp {R} (d:Nat) (a b:aA R):aA R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fw b) else aH false (fw a) b
def ao {R} (a:aA R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:aA R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def dQ {R} (xs:List (aA R)):Nat:=(xs.map bM).sum
def H {R} (u:Bool) (lh:List (aA R)) (v:aA R):Prop :=
  v ∈ lh ∨ ao v ∨ (u = true ∧ fw v ∈ lh)
def em {R} (u:Bool) (lh xs:List (aA R)) := ∀ a ∈ xs,H u lh a
def Reach {R} (u:Bool) (ah:List (aA R)):Nat → List (aA R) → Prop
  | 0,b=>b = ah
  | p + 1,c => ∃ (op:Bool) (ae:List (aA R)) (a b:aA R),Reach u ah p ae ∧ H u ae a ∧
      H u ae b ∧ c = aH op a b :: ae
theorem Reach.start {R u} {ah:List (aA R)}:Reach u ah 0 ah:=rfl
theorem Reach.two {R u} {ah:List (aA R)} {p ae a b} (op:Bool) (h:Reach u ah p ae)
    (ha:H u ae a) (hb:H u ae b):Reach u ah (p + 1) (aH op a b :: ae) :=
  ⟨op,ae,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ah:List (aA R)} {bf : ∀ p ae,Reach u ah p ae → Prop}
    (start:bf 0 ah Reach.start)
    (two : ∀ {p ae a b} (op:Bool) (h:Reach u ah p ae) (ha:H u ae a)
      (hb:H u ae b),bf p ae h →
      bf (p + 1) (aH op a b :: ae) (Reach.two op h ha hb))
    {p ae} (h:Reach u ah p ae):bf p ae h:=by
  induction p generalizing ae with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ae,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (sI:Bool) (x:α) (xs:List α):=if sI then x :: xs else xs
def Run {R} (u:Bool) (bw:aA R):Nat → List (aA R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aA R) (aj:List (aA R)),aL u op ∧ (a :: b :: aj).Perm zs ∧
      Run u bw s (dp op a b :: aI ka a (aI kb b aj))
theorem Run.stop {R u} {bw:aA R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:aA R} {s:Nat} {xs zs:List (aA R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,aj,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,aj,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:aA R} {s:Nat} {a b:aA R} {aj:List (aA R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bw s (dp op a b :: aI ka a (aI kb b aj))):Run u bw (s + 1) (a :: b :: aj) :=
  ⟨op,ka,kb,a,b,aj,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:aA R} {bf : ∀ s ws,Run u bw s ws → Prop}
    (stop:bf 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bf s xs h → bf s zs (Run.perm p h))
    (two : ∀ {s a b aj} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bw s (dp op a b :: aI ka a (aI kb b aj))),
      bf s _ h → bf (s + 1) (a :: b :: aj) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bf s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,aj,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ck {R} (a:aA R) (xs):dQ (a :: xs) = bM a + dQ xs:=by simp only [dQ,List.map_cons,List.sum_cons]
theorem ez {R} (a:aA R) (xs) (k:Bool):dQ xs ≤ dQ (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:aA R} (h:ao a):ao (fw a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ci {R} (a:aA R):fw (fw a) = a:=by funext r;simp only [fw,Bool.not_not]
theorem fA {R} (a:aA R):bM (fw a) = bM a:=by
  have:ao (fw a) ↔ ao a:=⟨fun h=>ci a ▸ bO h,bO⟩
  by_cases h:ao a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ao (fw a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {ae:List (aA R)} {a} (hu:u = true) (h:H u ae a):H u ae (fw a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ci a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem ep {R} {a b:aA R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem es {R u} (op) {a b:aA R} {ae}
    (h:ao a ∨ ao b) (ha:H u ae a) (hb:H u ae b):H u ae (aH op a b):=by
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
theorem bn {R u} {ae v} (w:aA R) (h:H u ae v):H u (w :: ae) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gj {R u} (ah:List (aA R)) {p ae a b} (op) (hp:Reach u ah p ae)
    (ha:H u ae a) (hb:H u ae b) :
    ∃ q az,Reach u ah q az ∧ H u az (aH op a b) ∧
      (∀ v,H u ae v → H u az v) ∧ q + bM a + bM b ≤ p + 1 + bM (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ae,hp,es op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bM,ca,cb,ep op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bn _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem dW {R u} {ae:List (aA R)} {d a b} (hd:aL u d) (ha:H u ae a) (hb:H u ae b) :
    ∃ op x y,dp d a b = aH op x y ∧ H u ae x ∧ H u ae y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fw b,rfl,ha,bz hu hb,rfl,fA b⟩
  · exact ⟨false,fw a,b,rfl,bz hu ha,hb,fA a,rfl⟩
theorem fB {R u} (ah:List (aA R)) {p ae a b} (d) (hd:aL u d) (hp:Reach u ah p ae)
    (ha:H u ae a) (hb:H u ae b) :
    ∃ q az,Reach u ah q az ∧ H u az (dp d a b) ∧
      (∀ v,H u ae v → H u az v) ∧ q + bM a + bM b ≤ p + 1 + bM (dp d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dW hd ha hb
  rw [e,← cx,← cy]
  exact gj ah op hp hx hy
theorem db {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dw {R u} {bw:aA R} (nc : ¬ao bw) {s ws}
    (h:Run u bw s ws) (ah:List (aA R)) {p ae}
    (hp:Reach u ah p ae) (hs:em u ae ws) :
    ∃ q az,Reach u ah q az ∧ H u az bw ∧ q + dQ ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ae with
  | stop=>exact ⟨p,ae,hp,hs _ (List.mem_cons_self ..),by simp only [dQ,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iG:em u ae _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iG
    exact ⟨q,W,hW,hv,by simpa only [dQ,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b aj op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fB ah op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:em u T (dp op a b :: aI ka a (aI kb b aj)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases db hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (db hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dO:=ez a (aI kb b aj) ka
    have hlen' := ez b aj kb
    rw [ck] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ck,ck]
    omega
def ag (a:aK):aA aT:=fun r=>bit r a
def bL (f:aA aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bi (f:aA aT) (r:aT):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ch (v:aK):bL (ag v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bi (ag v) ⟨j,hj⟩
theorem et (f:aA aT):ag (bL f) = f:=by funext r;exact bi f r
theorem lf (a:aK):ag (gh a) = fw (ag a):=by funext r;exact cp _ _
theorem hV (d:Nat) (a b:aK):ag (bA d a b) = dp d (ag a) (ag b):=by
  funext r;simp only [ag,bY,dp];split_ifs <;> rfl
theorem fF {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cF {α:Type} (k:Bool) (a:α) (l:List α)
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
theorem fD {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ag T) k (v.map ag):=by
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
    have bm:=cF kb b aj hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cF ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b aj)).toFinset = U
      rw [c9,c9,er]
      exact bZ a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aI ka a (aI kb b aj)).map ag) at progress
    rw [List.map_cons,fF,fF,hV] at progress
    have perm:(a :: b :: aj).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem iw (f:aA aT):bL (fw f) = gh (bL f):=by
  rw [← ch (gh (bL f)),lf,et]
theorem ge (d:Bool) (f g:aA aT):bL (aH d f g) = bU d (bL f) (bL g):=by
  apply aY;intro r;rw [bi,bQ,bi,bi];cases d <;> rfl
theorem ce {u} {ae:List (aA aT)} {a} (h:H u ae a) :
    cK u ((ae.map bL).map (cv u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aY fun i=>(bi _ i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(bi _ i).trans (bq i).symm)
  · have:=iw a
    refine Or.inl ?_
    rw [← hU,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ek {u} {ah:List (aA aT)} {p ae}
    (h:Reach u ah p ae) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ae.map bL).map (cv u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ah.map bL).map (cv u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ae a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,ge] at sub
    have rep:=eP d (ce ha) (ce hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eQ (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aX (a:aK):Bool := !(bit 0 a)
theorem hS {u} {w:List aK} (h:w.all aX = true):w.map (cv u) = w:=by
  have e:w.map (cv u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gy (by have hw:=List.all_eq_true.mp h a ha;simp only [aX,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gC {u} {ah:List aK} {p ae T} (hp:aJ T) (nT:aX T = true) (nR:ah.all aX = true)
    (h:Reach u (ah.map ag) p ae) (hit:H u ae (ag T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ah:=by
  have hm:=ce hit
  rw [ch] at hm
  unfold cK at hm
  rw [gy (by simp only [aX,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ek h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ah.map ag).map bL = ah:=by simp only [List.map_map,Function.comp_def,ch,List.map_id']
  rw [e,hS nR] at hs
  exact hs
theorem bK {u T k S} (h:Live u T k S) {r s:aT}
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
theorem di {u T k S} (h:Live u T k S) (ah:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ah) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ah,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cM {u T k S} (h:Live u T k S) (none:u = false) {r s:aT}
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
def lq (u:Bool) (ah:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ae,Reach u (ah.map ag) p ae → H u ae (ag T) → L ≤ p
def ak (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dl (T:aK) (ah:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ah,v ≠ a → bit r v = bit s v
theorem dr {u ah T L} (hp:aJ T) (nT:aX T = true) (nR:ah.all aX = true)
    (essential : ∀ a ∈ ah,dl T ah a)
    (noRun:ak u T L ah.toFinset):lq u ah T (L + 1):=by
  intro p ae h ha
  obtain ⟨k,S,hk,run,hs⟩:=gC hp nT nR h ha
  have he:ah.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact di run ah a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aK} (hv:aJ v) : ¬ao (ag v):=by
  rintro ⟨b,h⟩
  have hr:cK false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aY fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(congrFun h i).trans (bq i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def ft (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gG (w p:Nat):ft w p = w.testBit p:=by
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
theorem aB (r:aT) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aE (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cC (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem lc {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cd (w p:Nat):fu w (Nat.pow 2 p) = w.testBit p:=by
  unfold fu
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aE,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aE,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [lc hnz];rfl
theorem iy (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aY;intro r;rw [bY,aB,aB,aB]
  by_cases h0:o = 0
  · subst h0;exact aE a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [lc h0,lc h1,lc h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iB (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem os:W bB = dk:=by
  apply aY;intro r;rw [aB,bq];revert r;decide +kernel
theorem lr {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bg (R:List Nat):List aK:=R.map fun i=>W (xN i)
def h8 (u:Bool) (R:List Nat) (T L:Nat):Prop:=lq u (bg R) (W T) L
def bo (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bg R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev pu (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aX (W T) = true ∧ (bg R).Nodup ∧ (bg R).all aX = true ∧
  (∀ a ∈ bg R,dl (W T) (bg R) a) ∧ aJ (W T)
theorem bP {T R E} (h:bo T R E = true):pu T R:=by
  simp only [bo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bg R,dl (W T) (bg R) a:=by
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
  · have:bit 0 (W T) = false:=(aB 0 T).trans h0;simp only [aX,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aB 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aX,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,ba,ba] at hd;exact hd rfl
      · intro hh;rw [hh,bq,bq] at hd;exact hd rfl
theorem py {u T R E K} (hB:bo T R E = true) (h:ak u (W T) K (bg R).toFinset) :
    h8 u R T (K + 1):=by
  have b:=bP hB
  exact dr b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eU : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bA d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem ex {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem ib {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aJ (bA d a b) → (bc ws a b d ka kb).length ≤ cap →
      ak u T (cap - 1) (bc ws a b d ka kb).toFinset) :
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
    have hz:=dy tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let aj:=(ws.erase a).erase b
    have er:aj.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show aj = (ws.erase a).erase b by rfl,ex (hn.erase _) b,ex hn a]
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
    have nk:=cF kb b aj rn br
    have ax:a ∉ aI kb b aj:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cF ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aI ka a (aI kb b aj)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=ik tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fp (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (aj:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (aj.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def be (aj:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: aj else aj) else bif kb then b :: aj else aj)
theorem dY (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((be aj a b z ka kb).map W).toFinset = (bE aj a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gn (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    (be aj a b z ka kb).length = (bE aj a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem go {aj:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ be aj a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ aj:=by
  cases ka <;> cases kb <;> simp only [be,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem ij {aj:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE aj a b z ka kb).Nodup) :
    ((be aj a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((be aj a b z ka kb).map W).toFinset.card = (bE aj a b z ka kb).length:=by
    rw [dY,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gn]
def rV:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>rV xs n
theorem fn : ∀ {l:List α} {n:Nat} {x:α},rV l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fn h)
def ot:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && ot (y :: l)
theorem iz {l:List Nat} (h:ot l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [ot,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [ot,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem h9 {l:List Nat} (h:ot l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=iz h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>lr (h2 x hx) (h2 y hy) e⟩
def dm (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ak u (W T) k (s.map W).toFinset
theorem gi (u T k):dm u T k []:=fun _ h=>by cases h
private lemma bj {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dk) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact os))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem X {u R T E K W'} (hB:bo T R E = true) (hI:dm u T K W')
    (h:W'.contains (R.map xN) = true):h8 u R T (K + 1):=by
  apply py hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bg,List.map_map,Function.comp_def] using this
def af {R S:Type} (rows:S → R) (a:aA R):aA S:=fun r=>a (rows r)
theorem ew {R S:Type} (rows:S → R) (k:Bool) (a:aA R) (ws) :
    (aI k a ws).map (af rows) = aI k (af rows a) (ws.map (af rows)):=by cases k <;> rfl
theorem cS {R S:Type} (rows:S → R) (d) (a b:aA R) :
    af rows (dp d a b) = dp d (af rows a) (af rows b):=by unfold dp;split_ifs <;> rfl
theorem fq {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (af rows bw) s (ws.map (af rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ew,cS] at ih ⊢;exact Run.two op hd ka kb ih
theorem dR {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ao (af rows bw)) {ah:List (aA S)} {p ae L}
    (hp:Reach u ah p ae) (hs:em u ae (ws.map (af rows)))
    (hl : ∀ q bs,Reach u ah q bs → H u bs (af rows bw) → L ≤ q) :
    L + dQ (ws.map (af rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dw nc (fq rows h) ah hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ab:=Nat × Nat × List Nat × Bool
def cD (u:Bool) (R:List Nat) (T:Nat) (s:ab):Prop :=
  (∃ (f:aT → aT) (ah:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bg R,H u (ah.map ag) (af f (ag a))) ∧
    ¬ao (af f (ag (W T))) ∧
    ∀ p ae,Reach u (ah.map ag) p ae → H u ae (af f (ag (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def gc (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (gc d l)
def gp (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gp u (bif fp u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fC (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):aA aT:=af f (ag (W v))
def PS (u:Bool) (f:aT → aT) (ae:List (aA aT)) (P:List Nat):Prop := ∀ v ∈ P,H u ae (RF f v)
theorem cB (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aB _ _
theorem dT {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aB] at h;rw [cB,cB]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fr {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cB];exact Nat.zero_testBit _
theorem kg {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gF {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fw (RF f m):=by
  funext r;have h:=dom r;rw [aB] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cB,cB]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iD {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← dT dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fr];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,kg dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem pv {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P v} (hP:PS u f ae P)
    (h:av u d P v = true):H u ae (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dT dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fr];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,kg dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gF dom] at e
    have e' := bz hu e;rwa [ci] at e'
theorem j9 {u} {f:aT → aT} {ah ae p P} (o a b:Nat) (ho:fp u o = true) (hr:Reach u ah p ae) (hP:PS u f ae P)
    (ha:H u ae (RF f a)) (hb:H u ae (RF f b)) :
    ∃ az,Reach u ah (p + 1) az ∧ PS u f az P ∧ H u az (RF f (nb o a b)) ∧ ∀ v,H u ae v → H u az v:=by
  obtain ⟨e,he,heq⟩:=iB u o ho
  have hn:RF f (nb o a b) = dp e (RF f a) (RF f b):=by unfold RF;rw [iy,heq,hV,cS]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dW (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bn _ (hP v hv),?_,fun v hv=>bn _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gI {u} {f:aT → aT} {ae P} (hP:PS u f ae P) (i:Nat):H u ae (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fr⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem il {u} {f:aT → aT} {ah} (cs:List (Nat × Nat × Nat)) {ae p P} (hr:Reach u ah p ae)
    (hP:PS u f ae P) : ∃ az,Reach u ah (p + cs.length) az ∧ PS u f az (gp u P cs):=by
  induction cs generalizing ae p P with
  | nil=>exact ⟨ae,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ az,Reach u ah (p + 1) az ∧ PS u f az (bif fp u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fp u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bn _ (hP v hv)⟩
      · obtain ⟨az,h1,h2,h3,_⟩:=j9 c.1 _ _ ho hr hP (gI hP c.2.1) (gI hP c.2.2)
        refine ⟨az,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨az,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cE (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cE u d m)
def cq (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cq u d P vs (Nat.add acc 1)
    else if avD u d P m then cq u d P vs acc
    else none
def dx (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eZ (u:Bool) (k:Nat) (aj:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match cq u c.1 c.2.2.2 aj 0 with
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
theorem cU {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P} (hP:PS u f ae P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ae (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact pv dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cE u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dT dom v]
    unfold cE at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gF dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ci] at out
    · exact got
theorem cV {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P} (hP:PS u f ae P) :
    ∀ (l:List Nat) (acc s0:Nat),cq u d P l acc = some s0 →
      (∀ v ∈ l,H u ae (RF f v)) ∧ acc + gc d l = s0
  | [],acc,s0,h=>by
    simp only [cq,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [gc,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cq at h;dsimp only at h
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gc d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cV dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cU dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem lm {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    gc d l ≤ dQ (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ck];exact Nat.add_le_add (iD dom v) ih
theorem ey {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aA aT)) :
    dx d ka a + dQ l ≤ dQ (aI ka (RF f a) l):=by
  cases ka
  · simp only [dx,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iD dom a) _
theorem gK (f:aT → aT) (aj:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE aj a b z ka kb).map ag).map (af f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (aj.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def ki (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aT → aT) (ah:List aK) (ae:List (aA aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (af f (ag (W T))) ∧ Reach u (ah.map ag) c.2.2.1 ae ∧ PS u f ae c.2.2.2 ∧
    ∀ p ae,Reach u (ah.map ag) p ae → H u ae (af f (ag (W T))) → c.2.1 ≤ p
theorem ia {u R T c k aj a b o ka kb} (hc:ki u R T c) (ho:fp u o = true)
    (nd:(bE aj a b (nb o a b) ka kb).Nodup)
    (h:eZ u k aj a b (nb o a b) ka kb c = true) :
    ak u (W T) k (bE aj a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ah,ae,dom,nc,hr,hP,lo⟩:=hc
  unfold eZ at h
  cases hr0:cq u c.1 c.2.2.2 aj 0 with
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
        (gc c.1 aj + cn c.1 (nb o a b)) + (dx c.1 ka a + dx c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dx c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dx c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ah.map ag) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ae v → H u bank' v) ∧
        k + q < c.2.1 + ((gc c.1 aj + cn c.1 (nb o a b)) + (dx c.1 ka a + dx c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨az,n1,n2,n3,n4⟩:=j9 o a b ho hr hP (cU dom hP ha') (cU dom hP hb')
        refine ⟨_,az,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ae,hr,hP,cU dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:em u bank' (((bE aj a b (nb o a b) ka kb).map ag).map (af f)):=by
      rw [gK]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (aj.map (RF f)),H u bank' v:=by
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
    have cY:=dR f (fD run _ nd rfl) nc r1 supp lo
    rw [gK,ck] at cY
    have m1:=ey dom ka a (aI kb (RF f b) (aj.map (RF f)))
    have m2:=ey dom kb b (aj.map (RF f))
    have m3:=lm dom aj
    have m4:=iD dom (nb o a b)
    omega
def aw (u:Bool) (Z:List ab) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gp u (fC s.1 s.2.2.1) c.2).map (cE u s.1))
theorem e9 {u d} {f:aT → aT} {ae P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ae P):PS u f ae (P.map (cE u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cE
  dsimp only
  split
  · rename_i hn
    rw [gF dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem ad {u R T} {Z:List ab} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cD u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aw u Z),ki u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ah,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ah.map ag) (fC (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dT dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ae,b1,b2⟩:=il q.2 (Reach.start (u:=u) (ah:=ah.map ag)) ps
  exact ⟨f,ah,ae,dom,nc,by simpa only [aw,Nat.zero_add] using b1,
    by simpa only [aw] using e9 dom b2,lo⟩
def bv (f:aT → aT) (a:aK):=bL fun r=>bit (f r) a
theorem aZ (f:aT → aT) (a:aK) (r:aT):bit r (bv f a) = bit (f r) a:=bi _ _
theorem gD (f:aT → aT) (d:Nat) (a b:aK):bv f (bA d a b) = bA d (bv f a) (bv f b):=by
  apply aY;intro r;simp only [aZ,bY]
theorem gE (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bv f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem du (f:aT → aT):bv f zero = zero ∧ bv f dk = dk:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dk ⟨j,hj⟩).trans ((bq _).trans (bq ⟨j,hj⟩).symm)
theorem fE {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bv f T) k (S.image (bv f)):=by
  have inj:=gE f onto
  obtain ⟨fz,fo⟩:=du f
  have pp (v) (p:aJ v):aJ (bv f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bv f (bA d a b) ∉ (insert a (insert b U)).image (bv f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gD] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def kl:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def km:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def pw:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dj:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def co (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (pw i)) (Nat.land v (kl i) <<< dj i)) (Nat.land v (km i) >>> dj i)
def hY (i:Nat) (r:aT):aT :=
  if (kl i).testBit r.val then Fin.ofNat 64 (r.val + dj i) else
    if (km i).testBit r.val then Fin.ofNat 64 (r.val - dj i) else r
def eT (i:Nat) (r:aT):Prop :=
  ((pw i).testBit r.val = true ∧ (hY i r).val = r.val ∧ (decide (dj i ≤ r.val) && (kl i).testBit (r.val - dj i)) = false ∧ (km i).testBit (dj i + r.val) = false) ∨
  ((pw i).testBit r.val = false ∧ dj i ≤ r.val ∧ (hY i r).val = r.val - dj i ∧ (kl i).testBit (r.val - dj i) = true ∧ (km i).testBit (dj i + r.val) = false) ∨
  ((pw i).testBit r.val = false ∧ (hY i r).val = dj i + r.val ∧ (decide (dj i ≤ r.val) && (kl i).testBit (r.val - dj i)) = false ∧ (km i).testBit (dj i + r.val) = true)
theorem cW : ∀ (i:Fin 5) (r:aT),eT i.val r ∧ hY i.val (hY i.val r) = r:=by
  unfold eT;decide +kernel
theorem dU (i:Nat) (hi:i < 5) (v:Nat):W (co i v) = bv (hY i) (W v):=by
  apply aY;intro r;rw [aB,aZ,aB]
  have e:(co i v).testBit r.val = (((v.testBit r.val && (pw i).testBit r.val) ||
      (decide (dj i ≤ r.val) && (v.testBit (r.val - dj i) && (kl i).testBit (r.val - dj i)))) ||
      (v.testBit (dj i + r.val) && (km i).testBit (dj i + r.val))):=by
    have s1:((Nat.land v (kl i) <<< dj i).testBit r.val) =
        (decide (dj i ≤ r.val) && (Nat.land v (kl i)).testBit (r.val - dj i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (kl i))
    have s2:((Nat.land v (km i) >>> dj i).testBit r.val) =
        (Nat.land v (km i)).testBit (dj i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (km i))
    unfold co;rw [bC,bC,s1,s2,aE,aE,aE]
  rw [e]
  rcases (cW ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (hY i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dj i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (hY i r).val = r.val - dj i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (hY i r).val = dj i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dj i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>co i v) v
theorem eO : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (co i a) = W (co i b):=eO l hl' h
    rw [dU i hi a,dU i hi b] at e
    apply aY;intro r
    have e' := congrArg (bit (hY i r)) e
    rw [aZ,aZ,(cW ⟨i,hi⟩ r).2] at e'
    exact e'
def gd (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem gz {u T k} (l:List Nat) (hT:gd T l = true) (s:List Nat)
    (h:ak u (W T) k ((s.map (bH l)).map W).toFinset):ak u (W T) k (s.map W).toFinset:=by
  simp only [gd,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ak u (W (bH l T)) k ((s.map (bH l)).map W).toFinset),
      ak u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bH [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ak u (W (co i T)) k ((s.map (co i)).map W).toFinset:=by
        apply ih hl' (co i T) (s.map (co i))
        have e1:(s.map (co i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (co i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (hY i):=fun r=>⟨hY i r,(cW ⟨i,hi⟩ r).2⟩
      have r2:=fE run (hY i) onto
      rw [← dU i hi T] at r2
      apply hs' k' hk
      have e:((s.map (co i)).map W).toFinset = (s.map W).toFinset.image (bv (hY i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dU i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev rY:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev ix:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:rY):ix :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def px (T:Nat) (q:rY):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  ft T q.1 && ft T q.2.2.2.1 && ft T q.2.2.2.2.2 &&
  !(ft T q.2.1) && !(ft T q.2.2.1) && !(ft T q.2.2.2.2.1)
theorem cL (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dV (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cL (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem cc {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dV b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dL {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eW {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aE,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dM {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eW hv]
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
def aW (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aW N m) (Nat.pow 2 N))
theorem dc (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aW N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aW,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dc N m x hx
    change x * (1 + aW N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aW N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aW N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aW N m * x * 2 ^ N < 2 ^ N + aW N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aW N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aW N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aW N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem dd (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact dd N m x hx i' j (by omega) hj
def bu (bX bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fu w m then bX else 0) (Nat.mul (bu bX bd w ms) bd)
theorem fZ (N w:Nat) : ∀ P:List Nat,
    bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bu,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fZ N w ps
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
theorem f0 (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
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
      have iG:i' * N + N + j - N = i' * N + j:=by omega
      rw [iG]
      exact f0 N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aC (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fu w m then 1 else 0) (Nat.mul (aC w ms) 2)
theorem cA (w:Nat) : ∀ Q:List Nat,aC w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aC,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cA w qs
    simp only [List.map_cons,aC,List.length_cons,Nat.pow_succ,cd]
    change ((bif w.testBit q then 1 else 0) ||| (aC w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dK (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aC w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aC,bC,cd]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aC w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aC w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aC w (qs.map (Nat.pow 2)) * 2 = aC w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (aC w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aC w (qs.map (Nat.pow 2)) * 2 = aC w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dK w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dZ {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ak uB (W T) k (l.map W).toFinset:=by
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cM run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aB];exact hpi.2) (by rw [aB];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aB] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aB,aB,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aB,aB];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def ds:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (ds fuel mid (xs.take mid)) (ds fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=ds 16 l.length l
def c7:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>rV xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c7 l i else c7 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cN {fv:Index α} {i:Nat} {x:α} (h:c7 fv i = some x) :
    x ∈ Index.flatten fv:=by
  induction fv generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fn h
    | inr mid =>
      simp only [c7] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List rY × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List rY:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def fb (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (aj:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c7 cuts i with
    | some c=>eZ u k aj a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match rV perms (Nat.div d nl),c7 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=be aj a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cZ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aG:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aF) then some hs
  else match hs with
    | h :: hs' => if fb u k n0 n1 nl cuts aO perms nx (I ++ aG) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cO dS au kz:Nat) (I aG hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor au kz
  match cZ u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cO dS)) hs with
  | none=>none
  | some hs1 =>
  match cZ u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true false (Nat.lor m0 cO) hs1 with
  | none=>none
  | some hs2 =>
  match cZ u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false true (Nat.lor m0 dS) hs2 with
  | none=>none
  | some hs3 =>
  cZ u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false false m0 hs3
def bG (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cO b ub vb dS au:Nat) (I aG hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z0 cO dS au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z1 cO dS au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z2 cO dS au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z3 cO dS au (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aG hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z0 cO dS au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z1 cO dS au (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aG hs1
def gl (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cO:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dS) :: bs,_ :: aG,_ :: sfs,aR,hs =>
    let lk:=match sfs with | x :: _=>x | []=>0
    let au:=Nat.lor aR lk
    match bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO b ub vb dS au I aG hs with
    | none=>none
    | some hs' => gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO (b :: I) bs aG sfs (Nat.lor aR dS) hs'
  | _,_,_,_,hs=>some hs
def ig (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cO) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO I as asWs sfs aR hs with
    | none=>none
    | some hs' => ig u aF k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cO) hs'
  | _,_,_,_,hs=>some hs
def pz (u:Bool) (bX bd cr aF:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bu bX bd w PM
  let vw:=Nat.mul (aC w QM) cr
  let vw' := bif u then vw else Nat.sub aF vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def ll (u:Bool) (T:Nat) (k n0 n1 nl bX bd cr aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index ix)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(ot s && !(mem1 T s)) then none
  else
    let cT:=s.map (pz u bX bd cr aF PM QM)
    ig u aF k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cT s (aP cT) 0 hs
def cj (u:Bool) (T k n0 n1 nl bX bd cr aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index ix) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match ll u T k n0 n1 nl bX bd cr aF PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => cj u T k n0 n1 nl bX bd cr aF PM QM cuts aO perms nx ss hs'
abbrev ap (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,ki u R T c) ∧ t.kws.all (px T) = true ∧ t.perms.all (gd T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def en (T:Nat) (t:Tabs):Bool :=
  t.kws.all (px T) && t.perms.all (gd T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ft T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ft T n))
theorem ai {u R T t} (hc : ∀ c ∈ t.cuts,ki u R T c) (h:en T t = true):ap u R T t:=by
  simp only [en,gG,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gm {u R T t k az o aj a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ s ∈ az,ak u (W T) k (s.map W).toFinset)
    (ho4:fp u o = true) (nk:(bE aj a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ be aj a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:fb u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx aj a b (nb o a b) ja jb i = true) :
    ak u (W T) k (bE aj a b (nb o a b) ja jb).toFinset:=by
  unfold fb at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:rV t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c7 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dO,hall0⟩:=hi
        have hall : ∀ x ∈ be aj a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fn hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gd,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dY]
        apply gz l hsym
        have iG:(((be aj a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((be aj a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bH l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eO l hlt5 he⟩
          exact hgen _ (ij nk)
        have hcard:(s.map W).toFinset.card ≤ (((be aj a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dO]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iG hcard]
        exact hn s (hnx ▸ cN hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c7 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact ia (ht.1 q (hct ▸ cN hg)) ho4 nk hi
def cX (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def aq (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem d0 (u:Bool) (P Q:List Nat):aq u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:aq u P Q m1 l1) (h2:aq u P Q m2 l2) :
    aq u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bt {u P Q x} (hx:cX u P Q x):aq u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem lp (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aW Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cX u P Q (w,bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aW N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fZ N w P
  have hvw:vw < 2 ^ (M * N):=dc N M (aC w (Q.map (Nat.pow 2))) (cA w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dL
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=f0 N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [dd N M (aC w (Q.map (Nat.pow 2))) (cA w Q) i j hi hj,dK w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dM hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aE,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cC,etu,etv']
    simp only [↓reduceIte]
theorem eS (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cX u P Q x) →
    aq u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d0 u P Q
  | x :: xs,hxs=>by
    have ih:=eS u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem d1 {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    aq u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem fc {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    aq u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dL
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aE,dM hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cC,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bh (aj:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((aj ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bE aj a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c6 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aG hs hs' : List Nat} {extra:List Nat}
    (ht:ap u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ak u (W T0) k (sx.map W).toFinset)
    (ho4:fp u o = true) (nk:(bE (I ++ aG) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ be (I ++ aG) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aG).length) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (hmc:aq u t.mts t.xts m ((I ++ aG) ++ extra))
    (hefin:(((I ++ aG) ++ extra).map W).toFinset = (bE (I ++ aG) a b (nb o a b) ja jb).toFinset)
    (hbr:cZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
      I aG a b (nb o a b) ja jb m hs = some hs') :
    ak u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  unfold cZ at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:fb u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx (I ++ aG) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gm ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dZ ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eX {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cO dS au kz:Nat} {I aG hs hs' : List Nat}
    (ht:ap u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ak u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s)
    (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:aq u t.mts t.xts au (I ++ aG))
    (hka:aq u t.mts t.xts cO [a]) (hkb:aq u t.mts t.xts dS [b])
    (hkz:aq u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cO dS au kz I aG hs = some hs') :
    ak u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fp u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fp,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (I ++ aG)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (I ++ aG) a b z ja jb).Nodup:=by
    have n1:=cF jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aI jb (W b) ((I ++ aG).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aI,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cF ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (I ++ aG)).map W:=by
      rcases db hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases db h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ be (I ++ aG) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases go hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aQ at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (I ++ aG).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aF:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=az.length
  set cuts:=ct
  set aO:=bx (t.kws.map bF)
  set m0:=Nat.lor au kz
  cases h1:cZ u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cO dS)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cZ u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true false (Nat.lor m0 cO) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cZ u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z false true (Nat.lor m0 dS) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bh (I ++ aG) a b z false false) hchk
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z false true) h3
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true false) h2
        · exact c6 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true true) h1
theorem ga {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cO b ub vb dS au o:Nat} {ja jb:Bool}
    {I aG hs hs_out:List Nat}
    (ht:ap u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,ak u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha:cX u t.mts t.xts (a,ua,va,cO)) (hb:cX u t.mts t.xts (b,ub,vb,dS))
    (hkR:aq u t.mts t.xts au (I ++ aG))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dk)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cO b ub vb dS au I aG hs = some hs_out) :
    ak u (W T) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eX ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bt ha) (bt hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else aQ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cO dS au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d1 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aE,aE,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aE,aE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=d1 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aE,bC,aE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bC,bC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cO dS au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cO dS au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cO dS au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=fc (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aE,aE];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=fc (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=fc (u:=true) (z:=nb 2 a b) (@cc ua ub _ ha.1) (@cc va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=fc (u:=true) (z:=nb 3 a b) (@cc ub ua _ hb.1) (@cc vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gJ {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index ix}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cO:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cX u P Q x) → aq u P Q aR I →
    gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      aq u P Q au (pW ++ bW) ∧
      bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO w.1 w.2.1 w.2.2.1 w.2.2.2 au pW bW hs' = some hs_r:=by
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
      have hsuf:=eS u P Q tl htl
      unfold gl at hgo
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
        have hsf_cov:aq u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aN hkP hsf_cov
        cases hpk_eq:bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) I tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨I,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : aq u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cO (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,au,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem kk {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index ix}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cX u P Q x) → aq u P Q aR I →
    ig u aF k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        aq u P Q au (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 au pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        aq u P Q au (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 au pW bW hs' = some hs_r):=by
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
      unfold ig at hgo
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
        cases hbk0:gl u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gl u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gJ tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,au,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gJ tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,au,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : aq u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ig u aF k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem pt {u R T E t k az s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,ak u (W T) k (sx.map W).toFinset)
    (h:ll u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    ak u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold ll at h
  dsimp only at h
  cases hpre:ot s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=h9 ha
    have lt:=(iz ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=lr (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cT:=s.map (pz u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aW t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cT.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cT,cX u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact lp u t.mts t.xts (lt w hw)
    apply ib ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dO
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
    have hgo' : ig u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cT s (aP cT) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=kk cT s [] 0 hs hs_out hfst.symm hwinfo (d0 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb},
        cX u t.mts t.xts (p1,u1,v1,k1) → cX u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        aq u t.mts t.xts au (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 au pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ak u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact ga ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,au,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,au,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dO;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (iy d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bE;rw [iy];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dO;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=ic hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [iy];exact (fx hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dq d) c a) kb ka).toFinset:=by
        unfold bc bE;rw [iy,fx hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem da {u R T E t k az} {ct:Index bR} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,ak u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cj u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    dm u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cj at hl
    cases h1:ll u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact pt hB ht hct hnx hn h1
      · exact da hB ht hct hnx hn ss hs' hl st hst
def iC (t:Tabs) (n0 n1 bX M N bd cr aF:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cr (aW t.xts.length t.mts.length) &&
  Nat.beq aF (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eV (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N bd cr aF:Nat) (PM QM:List Nat) (cuts:Index bR) (aO:Index ix):Prop :=
  bo T R E = true ∧ ap u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cr = aW t.xts.length t.mts.length ∧
  aF = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bx (t.kws.map bF)
theorem O {u R T E t n0 n1 bX M N bd cr aF PM QM cuts} (hB:bo T R E = true) (ht:ap u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iC t n0 n1 bX M N bd cr aF PM QM = true) :
    eV u R T E t n0 n1 bX M N bd cr aF PM QM cuts (bx (t.kws.map bF)):=by
  simp only [iC,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dP {u R T E t k az Wpart n0 n1 nl bX M N bd cr aF PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eV u R T E t n0 n1 bX M N bd cr aF PM QM cuts aO)
    (hI:dm u T k az) (hnl:nl = az.length) (hnx:(Index.flatten nx) = az)
    (h:cj u T k n0 n1 nl bX bd cr aF PM QM cuts aO t.perms nx Wpart hs = true) :
    dm u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact da hB ht ecuts hnx hI Wpart hs h
def ls (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def lg (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def ay:List aK:=bg [0,1,2,3,4,5]
def cg (r:aT) (i:Fin 6):Bool:=bit r (ay.getD i.val zero)
theorem ln:List.ofFn (fun i:Fin 6=>ay.getD i.val zero) = ay:=rfl
theorem lj (r:aT):List.ofFn (cg r) = ay.map (bit r):=by rw [← ln,List.map_ofFn];rfl
theorem kh : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eR (r:aT) (i:Fin 6):cg r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aB r (xN 0)).trans (eU 0 r)
  | ⟨1,_⟩=>exact (aB r (xN 1)).trans (eU 1 r)
  | ⟨2,_⟩=>exact (aB r (xN 2)).trans (eU 2 r)
  | ⟨3,_⟩=>exact (aB r (xN 3)).trans (eU 3 r)
  | ⟨4,_⟩=>exact (aB r (xN 4)).trans (eU 4 r)
  | ⟨5,_⟩=>exact (aB r (xN 5)).trans (eU 5 r)
theorem iv (r:aT):PEqualNP.MetaComplexity.tableIndex (cg r) = r.val:=by
  have he:cg r = fun i:Fin 6=>r.val.testBit i.val:=funext (eR r)
  rw [he];exact kh r
theorem gf (T:Nat) : ∀ r:aT,bit r (W T) = ls T (cg r):=by
  intro r;rw [aB];simp only [ls,iv]
theorem h6 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bN C.gates ay).getD i zero) = (C.wires (List.ofFn (cg r))).getD i false:=by
  rw [← iA,fa _ _ _ (fun g hg=>(h g hg).1),lj];rfl
def hX (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fs (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cg (hX b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eR]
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
theorem gb (x:Fin 6 → Bool) :
    cg (hX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fs]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem gg {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates ay).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ls T x:=by
  have heq' : (bN C.gates ay).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gb x]
  change (C.wires (List.ofFn (cg (hX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← h6 C h C.output (hX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gf]
theorem kc {T_raw:Nat} {E} (hB:bo (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aV g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ls T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aV g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k ay.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates ay).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (h6 C legal C.output r).trans ((computes (cg r)).trans (gf T_raw r).symm)
  have hnorm:cv u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aB 0 T_raw).trans hb0
      rw [ht,gy hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aB 0 T_raw).trans hb0
      rw [ht];unfold cv;simp only [hbw,Bool.true_and,ite_true]
      apply aY;intro r;rw [cp,aB,aB]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c8 (u:=u) (bN C.gates ay) C.output
  unfold cK at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=kj (u:=u) C.gates ay legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ay at sub
  rw [hS b.2.2.2.1] at sub
  have eq:S = ay.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact di run ay a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem iE {u:Bool} {T L:Nat} {E} (hB:bo T [0,1,2,3,4,5] E = true) (low:h8 u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ay.toFinset:=by
  intro k small run
  have nd:ay.Nodup:=(bP hB).2.2.1
  have steps:=fD run ay nd rfl
  obtain ⟨q,ae,built,hit,_⟩:=dw (bT (bP hB).2.2.2.2.2) steps (ay.map ag) Reach.start (fun _ h=>Or.inl h)
  have cY:=low q ae built hit
  omega
theorem ie (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dO:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dO]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dO ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dO,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact ie g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cl (gs:List Gate)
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
private lemma dN (gs:List Gate) (h:gs.countP aV = 1) :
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
private lemma cI (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cG (p q:Nat) (hle:p &&& q = p) :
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
private lemma d2 {wa wb:List Bool} {va vb:Bool} (dO:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dO ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dO,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma eY (gs:List Gate) :
    gs.countP aV + gs.countP (fun q => !aV q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aV g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def oq (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dv {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (lg T) Tp = true)
    (hnm:oq T p0 p1 p2 p3 = true)
    (hB:bo Tp [0,1,2,3,4,5] E = true)
    (hf:h8 true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ls T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bo (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [oq,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold ls;have:=kh ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aV) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aV g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cl C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cG p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aV = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dN C.gates h1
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
        bD pre (cl pre lgpre hpre) (x p0) (x p1) rfl (cG p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p1) (x p2) rfl (cG p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p2) (x p3) rfl (cG p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cI,cI];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cI,cI];simp only [x,List.length_ofFn]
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
        have hstep23:=d2 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cl post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cf g hgop hpre01 hv1
        have hstep01:=d2 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cl post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eY C.gates
  have lt:C.gates.countP (fun q => !aV q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=kc hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact iE hB hf k (by omega) (hTpEq ▸ run)
def dX (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dX base n (Nat.div w base)
def ii (base rW:Nat) (rX:List Nat):List Nat :=
  rX.flatMap (dX base rW)
def fd (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cw (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ft (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ft c 0
def fe (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cw (fd m i) r then Nat.pow 2 i else 0)) 0) 64

def dz (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fd m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ft (xN i) (fe m r) == cw c r)) &&
  (List.range 64).all (fun r=>let q:=fe m r;ft d q && ((ft T q ^^ fl) == ft G r))
theorem al {R T R' E' G d k vs m fl} (b:bo G R' E' = true) (lo:h8 true R' G k)
    (h:dz R T R' G d vs m fl = true):cD true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dz,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gG] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨fe m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aB _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bg R,H true ((bg R').map ag) (af f (ag a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fd m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cw c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aB]
      exact (he r.val r.isLt).trans (by simp only [cw,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bg R').map ag) (ag (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:af f (ag (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ft c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ft c 0)
        rw [aB,aB]
        exact (he r.val r.isLt).trans (by simp only [cw,hc,Bool.cond_false,j,gG])
      rw [e]
      cases hp:ft c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:af f (ag (W T)) = if fl then fw (ag (W G)) else ag (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aB]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aB _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fe m r.val) = !(bit r (W G))
      rw [aB,← hr,Bool.not_not]
  refine ⟨⟨f,bg R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← ci (ag (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ae hp ha
      change H true ae (fw (ag (W G))) at ha
      have hh:=bz rfl ha
      rw [ci] at hh
      exact lo p ae hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=ii b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def gk (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let aj:=Nat.div w base
    let gates:=(dX 256 count aj).map gk
    (Nat.div head 8,gates) :: JC base fuel (Nat.div aj (Nat.pow 256 count))
def eo (dict:Index Nat) (cY:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cY then eo dict cY xs ((c7 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: eo dict cY xs ((row.take (Nat.sub x cY)).reverse)
def F (dict:Index Nat) (cY:Nat) (ws:List Nat):List (List Nat) :=
  eo dict cY ws []
abbrev L:=dm true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gi true
theorem S {T R E t n0 n1 bX M N bd cr aF PM QM cuts aO k pq nl} {nx:Index (List Nat)}
    (hc:eV true R T E t n0 n1 bX M N bd cr aF PM QM cuts aO)
    (hp:L T k pq) (hn:nl = pq.length) (hx:Index.flatten nx = pq)
    (d:List (List Nat)) (hs:List Nat)
    (h:cj true T k n0 n1 nl bX bd cr aF PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dP hs hc hp hn hx h
abbrev bk:=BinaryTree (Option Nat)
abbrev V (value:Nat):bk := .node (some value) .nil .nil
abbrev J (left right:bk):bk := .node none left right
def dn:Nat → Nat → List Nat → List bk → bk
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let aj:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dn fuel aj more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dn fuel aj xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bk :=
  dn len shape (U b n ws) []
def el:bk → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then el l (Nat.div w 2) else el r (Nat.div w 2)
def dt (fv:bk) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,aj):=el fv w
      if Nat.beq v escape then Nat.mod aj b :: dt fv escape b fuel (Nat.div aj b)
      else v :: dt fv escape b fuel aj
def Y (fv:bk) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dt fv escape b 512)
abbrev A R T (ss:List ab) := ∀ s ∈ ss,cD true R T s
theorem aU {R T}:A R T []:=fun _ h=>by cases h
theorem an {R T s ss} (h:cD true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem h7 {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bo T R E = true
abbrev Lo R T k:=h8 true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eV true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aW n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ac (z:List ab):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aw true z))
  | .node (.inr k) l r=>Index.branch k (ac z l) (ac z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem D (z b):Index.flatten (ac z b) = (Index.flatten b).map (aw true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ac,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 94 18446744073709551616 32 [0x8c8c8c8c8c8c8c8c88888888888888884c4c4c4c4c4c4c4c44444444444444443333cccc3333cccc3330331033303310330033003300330030303232f0f0fafa303032320000222230303030303030302a2a2a2a2a2a2a2a22222222222222220f00ff000f00ff000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a00fc00fc00fc00fc00f000fa00f000fa00f000fa000000aa00f000f000f000f000aa00aa00aa00aa0000ff000000ff000000f0f00000f0f00000cccc0000cccc0000aaaaf0f0fafa0000aaaa0000aaaa000000aa00f000fa00000000ffff000000000000f0f0f0f000000000cccccccc00000000aaaaaaaa,0xf3f3fcfcf3f3fcfcf3f3f3f3f3f30000f0fa00aaf0fa00aaf0f0fcfcf0f0fcfcf0f0fcfc0000ccccf0f0fafaf0f0fafaf0f0fafa30303232f0f0fafa0000aaaaf0f0f0f0f0f0f0f0f0f0f0f000000000f0f05050fcfcdcdcf0f05050f0f05050f0f00000f0f00000f000ff00f000ff00f000fa000000aa00f000f000f000f000eeeeeeeeeeeeeeeecececececececececcffccffc0f0c0f0ccfcccfeccfcccfecccccccccccccccccccccccc00000000cccc0000cccc0000ccc0cc40ccc0cc40cc0ccc04cc0ccc04cc00cc00cc00cc00c0f0c8fa000088aac0c0c8c800008888c0c0c0c0c0c0c0c0aaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a0a0a0a0a0a0a0a0,0xffffffffffff0000fffffffff0f0f0f0ffffffffccccccccffffffff0000aaaaffffffff00000000ffffff55fff0ff50ffffff55ff00ff00ffffff00ffffff00fffff0f0fffff0f0fffff0f0ffff0000ffffccccffffccccffffaaaaffffaaaaffff5555f0f05050ffff555500000000ffff3333f0f03030ffff0000ffffaaaaffff0000ffff0000fff0fff0fff0fff0fff0fff0fff00000fff0fff0ff00ff00fff0ff50fff0ff50ffccffccffccffccff00ff00ff00ff00ff00f000ff00f000ff000000ff000000fcfcfcfcfcfcfcfcfcfcdcdcf0f05050fcf0fcf0cc00cc00fafafafafafafafaf8f8f8f8f8f8f8f8]
def ff:=0x4848484848484848
def iI:List Nat:=[0,1,2]
def pB:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6)]
theorem iH:Bp ff iI pB:=by decide +kernel
def ov:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:A iI ff ov :=
  aU
def pA:=(BC [])
def rZ:=ac ov pA
def pC:Tabs:=((Index.flatten pA).map (aw true ov),[],[[],[1,0,1]],[3,6],[0,1,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pD:ap true iI ff pC :=
  ai (ad kn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gq:Cf iI ff pB pC 0 2 6 rZ:=O iH pD (D _ _) (by decide +kernel)
def sK:bk:=K 17 0x1d264 128 585 [0x2b4672f3744788ee]
def ko:=F Wd 94 ((U 128 73 [0x233d78e11]).take 5)
def r0:=(B ko)
def kp:=F Wd 94 (Y sK 110 128 [0x27abf4])
def r5:=(B kp)
def pE:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ou:Lo iI ff 4:=by
  have f1:=S gq (nx:=B []) (nl:=0) (Z ff 0) rfl rfl
  have q1:L ff 1 ko:=(f1 ko (U 2 512 []) (by decide +kernel))
  have e1:2 = ko.length:=by decide +kernel
  have f2:=S gq (nx:=r0) q1 e1 rfl
  have q2:L ff 2 kp:=(f2 kp (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = kp.length:=by decide +kernel
  have f3:=S gq (nx:=r5) q2 e2 rfl
  have q3:L ff 3 pE:=(f3 pE (U 4 256 [0x39]) (by decide +kernel))
  exact X iH q3 (by decide +kernel)
def fh:=0x1212121212121212
def i8:List Nat:=[0,1,2]
def pV:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem oG:Bp fh i8 pV:=by decide +kernel
def oH:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:A i8 fh oH :=
  aU
def pU:=(BC [])
def sb:=ac oH pU
def pX:Tabs:=((Index.flatten pU).map (aw true oH),[],[[],[1,0,1]],[1,4],[0,2,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pY:ap true i8 fh pX :=
  ai (ad kC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gr:Cf i8 fh pV pX 0 2 6 sb:=O oG pY (D _ _) (by decide +kernel)
def sL:bk:=K 17 0x1d264 128 585 [0x2b5e5af446e88a6e]
def kD:=F Wd 94 ((U 128 73 [0x445f78b14]).take 5)
def sd:=(B kD)
def kE:=F Wd 94 (Y sL 110 128 [0x27abbc])
def se:=(B kE)
def pZ:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sa:Lo i8 fh 4:=by
  have f1:=S gr (nx:=B []) (nl:=0) (Z fh 0) rfl rfl
  have q1:L fh 1 kD:=(f1 kD (U 2 512 []) (by decide +kernel))
  have e1:2 = kD.length:=by decide +kernel
  have f2:=S gr (nx:=sd) q1 e1 rfl
  have q2:L fh 2 kE:=(f2 kE (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = kE.length:=by decide +kernel
  have f3:=S gr (nx:=se) q2 e2 rfl
  have q3:L fh 3 pZ:=(f3 pZ (U 4 256 [0x93]) (by decide +kernel))
  exact X oG q3 (by decide +kernel)
def fQ:=0x1020102010201020
def im:List Nat:=[0,1,2,3]
def qt:List (Nat × Nat × Nat):=[(0,4,5),(1,5,7),(2,1,5),(3,4,12)]
theorem oS:Bp fQ im qt:=by decide +kernel
def qx:List ab:=[(0x3333,4,[0,2,3],false)]
def oT:List ab:=qx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:A im fQ oT :=
  (show A im fQ qx from an (al (m:=0x6402) iH ou (by decide +kernel)) (aU))
def qr:=(BC (JC 16 5 0x4614412312010))
def sm:=ac oT qr
def qu:Tabs:=((Index.flatten qr).map (aw true oT),[],[],[5,12],[0,1,2,3,4,6,7,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qv:ap true im fQ qu :=
  ai (ad kM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oU:Cf im fQ qt qu 5 2 14 sm:=O oS qv (D _ _) (by decide +kernel)
def qw:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sl:Lo im fQ 5:=by
  have f4:=S oU (nx:=B []) (nl:=0) (Z fQ 3) rfl rfl
  have q4:L fQ 4 qw:=(f4 qw (U 8 170 [0x4600000440]) (by decide +kernel))
  exact X oS q4 (by decide +kernel)
def fj:=0xbcbcbcbcbcbcbcbc
def j3:List Nat:=[0,1,2]
def rc:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem o8:Bp fj j3 rc:=by decide +kernel
def o9:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kU:A j3 fj o9 :=
  aU
def rb:=(BC [])
def sp:=ac o9 rb
def rd:Tabs:=((Index.flatten rb).map (aw true o9),[],[[],[1]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem re:ap true j3 fj rd :=
  ai (ad kU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gt:Cf j3 fj rc rd 0 5 3 sp:=O o8 re (D _ _) (by decide +kernel)
def sM:bk:=K 15 0x7914 128 585 [0x4478e9c6eaf75e]
def kV:=F Wd 94 ((U 64 85 [0xddd]).take 2)
def sq:=(B kV)
def kW:=F Wd 94 (Y sM 110 128 [0xb3863])
def sr:=(B kW)
def rf:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem so:Lo j3 fj 4:=by
  have f1:=S gt (nx:=B []) (nl:=0) (Z fj 0) rfl rfl
  have q1:L fj 1 kV:=(f1 kV (U 2 512 []) (by decide +kernel))
  have e1:1 = kV.length:=by decide +kernel
  have f2:=S gt (nx:=sq) q1 e1 rfl
  have q2:L fj 2 kW:=(f2 kW (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = kW.length:=by decide +kernel
  have f3:=S gt (nx:=sr) q2 e2 rfl
  have q3:L fj 3 rf:=(f3 rf (U 4 256 [0xb1]) (by decide +kernel))
  exact X o8 q3 (by decide +kernel)
def fV:=0xb0c0b0c0b0c0b0c0
def io:List Nat:=[0,1,2,3]
def rh:List (Nat × Nat × Nat):=[(0,14,15),(1,4,6),(2,2,6),(3,4,12)]
theorem pc:Bp fV io rh:=by decide +kernel
def rl:List ab:=[(0x5555,4,[1,2,3],false)]
def pd:List ab:=rl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kX:A io fV pd :=
  (show A io fV rl from an (al (m:=0x6420) iH ou (by decide +kernel)) (aU))
def rg:=(BC (JC 16 5 0x4614412312010))
def sv:=ac pd rg
def ri:Tabs:=((Index.flatten rg).map (aw true pd),[],[],[6,7,12,13,15],[0,1,2,3,4,5,8,9,10,11,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rj:ap true io fV ri :=
  ai (ad kX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pe:Cf io fV rh ri 5 5 11 sv:=O pc rj (D _ _) (by decide +kernel)
def rk:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem su:Lo io fV 5:=by
  have f4:=S pe (nx:=B []) (nl:=0) (Z fV 3) rfl rfl
  have q4:L fV 4 rk:=(f4 rk (U 8 170 [0x23440000]) (by decide +kernel))
  exact X pc q4 (by decide +kernel)
def fW:=0xab8cab8cab8cab8c
def ip:List Nat:=[0,1,2,3]
def rq:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem kY:Bp fW ip rq:=by decide +kernel
def rv:List ab:=[(0x5555,4,[1,2,3],false)]
def pf:List ab:=rv
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:A ip fW pf :=
  (show A ip fW rv from an (al (m:=0x6420) oG sa (by decide +kernel)) (aU))
def rm:=(BC (JC 16 1 0x0))
def sw:=ac pf rm
def rs:Tabs:=((Index.flatten rm).map (aw true pf),[],[],[2,3,7,8,9,11,13,15],[0,1,4,5,6,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rt:ap true ip fW rs :=
  ai (ad kZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pg:Cf ip fW rq rs 1 8 8 sw:=O kY rt (D _ _) (by decide +kernel)
def ru:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rr:Lo ip fW 5:=by
  have f4:=S pg (nx:=B []) (nl:=0) (Z fW 3) rfl rfl
  have q4:L fW 4 ru:=(f4 ru (U 2 512 [0x0]) (by decide +kernel))
  exact X kY q4 (by decide +kernel)
def fX:=0xab008c00ab008c00
def iq:List Nat:=[0,1,2,3,4]
def ry:List (Nat × Nat × Nat):=[(0,14,15),(1,8,10),(2,10,14),(3,2,10),(4,8,24)]
theorem ph:Bp fX iq ry:=by decide +kernel
def rD:List ab:=[(0x55555555,5,[1,2,3,4],false)]
def pi:List ab:=rD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k0:A iq fX pi :=
  (show A iq fX rD from an (al (m:=0x86420) oS sl (by decide +kernel)) (aU))
def rx:=(BC (JC 16 7 0x6a16814714414314010))
def sz:=ac pi rx
def rA:Tabs:=((Index.flatten rx).map (aw true pi),[],[],[10,11,15,24,25,27,29,31],[0,2,3,7,8,9,13,14,16,17,19,21,23,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rB:ap true iq fX rA :=
  ai (ad k0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pj:Cf iq fX ry rA 7 8 16 sz:=O ph rB (D _ _) (by decide +kernel)
def rC:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sy:Lo iq fX 6:=by
  have f5:=S pj (nx:=B []) (nl:=0) (Z fX 4) rfl rfl
  have q5:L fX 5 rC:=(f5 rC (U 8 170 [0x358d1000]) (by decide +kernel))
  exact X ph q5 (by decide +kernel)
def fk:=0xa4a4a4a4a4a4a4a4
def j4:List Nat:=[0,1,2]
def rF:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem k3:Bp fk j4 rF:=by decide +kernel
def pk:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k4:A j4 fk pk :=
  aU
def rE:=(BC [])
def sA:=ac pk rE
def rH:Tabs:=((Index.flatten rE).map (aw true pk),[],[[],[1,0,1]],[2,5,7],[0,1,3,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rI:ap true j4 fk rH :=
  ai (ad k4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gu:Cf j4 fk rF rH 0 3 5 sA:=O k3 rI (D _ _) (by decide +kernel)
def sN:bk:=K 15 0x7914 128 585 [0x5eac91144df75e]
def k5:=F Wd 94 ((U 64 85 [0x892]).take 2)
def sB:=(B k5)
def k6:=F Wd 94 (Y sN 110 128 [0xde893])
def sC:=(B k6)
def rJ:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rG:Lo j4 fk 4:=by
  have f1:=S gu (nx:=B []) (nl:=0) (Z fk 0) rfl rfl
  have q1:L fk 1 k5:=(f1 k5 (U 2 512 []) (by decide +kernel))
  have e1:1 = k5.length:=by decide +kernel
  have f2:=S gu (nx:=sB) q1 e1 rfl
  have q2:L fk 2 k6:=(f2 k6 (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = k6.length:=by decide +kernel
  have f3:=S gu (nx:=sC) q2 e2 rfl
  have q3:L fk 3 rJ:=(f3 rJ (U 4 256 [0x39]) (by decide +kernel))
  exact X k3 q3 (by decide +kernel)
def fY:=0xeedceedceedceedc
def ir:List Nat:=[0,1,2,3]
def rL:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem pl:Bp fY ir rL:=by decide +kernel
def rP:List ab:=[(0x3333,4,[0,2,3],false)]
def pm:List ab:=rP
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k7:A ir fY pm :=
  (show A ir fY rP from an (al (m:=0x6402) k3 rG (by decide +kernel)) (aU))
def rK:=(BC (JC 16 5 0x4614512312110))
def sE:=ac pm rK
def rM:Tabs:=((Index.flatten rK).map (aw true pm),[],[],[2,3,4,6,7,9,10,11,13,14,15],[0,1,5,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rN:ap true ir fY rM :=
  ai (ad k7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pn:Cf ir fY rL rM 5 11 5 sE:=O pl rN (D _ _) (by decide +kernel)
def rO:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sD:Lo ir fY 5:=by
  have f4:=S pn (nx:=B []) (nl:=0) (Z fY 3) rfl rfl
  have q4:L fY 4 rO:=(f4 rO (U 8 170 [0x23000440]) (by decide +kernel))
  exact X pl q4 (by decide +kernel)
def fm:=0x2424242424242424
def j6:List Nat:=[0,1,2]
def rR:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem gw:Bp fm j6 rR:=by decide +kernel
def po:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k8:A j6 fm po :=
  aU
def rQ:=(BC [])
def sF:=ac po rQ
def rS:Tabs:=((Index.flatten rQ).map (aw true po),[],[[],[1,0,1]],[2,5],[0,1,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rT:ap true j6 fm rS :=
  ai (ad k8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gx:Cf j6 fm rR rS 0 2 6 sF:=O gw rT (D _ _) (by decide +kernel)
def sJ:bk:=K 41 0x1cb9327c4c8 128 585 [0x2bbc897ae427cf162a5090f82808eec17e037]
def k9:=F Wd 94 (Y sJ 110 128 [0x46642f59e96ef665259e17efcea26])
def sG:=(B k9)
def lb:=F Wd 94 (Y sJ 110 128 [0x2e1473eb3db33dc59e82cf4ccf5e])
def sH:=(B lb)
def rU:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:Lo j6 fm 5:=by
  have f2:=S gx (nx:=B []) (nl:=0) (Z fm 1) rfl rfl
  have q2:L fm 2 k9:=(f2 k9 (U 2 512 []) (by decide +kernel))
  have e2:8 = k9.length:=by decide +kernel
  have f3:=S gx (nx:=sG) q2 e2 rfl
  have q3:L fm 3 lb:=(f3 lb (U 16 128 [0x41d4a680b7]) (by decide +kernel))
  have e3:7 = lb.length:=by decide +kernel
  have f4:=S gx (nx:=sH) q3 e3 rfl
  have q4:L fm 4 rU:=(f4 rU (U 16 128 [0x91ca70648253]) (by decide +kernel))
  exact X gw q4 (by decide +kernel)
def dA:=0x254025402540254
def eA:List Nat:=[0,1,2,3]
def lv:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
theorem gL:Bp dA eA lv:=by decide +kernel
def lz:List ab:=[(0x3333,5,[0,2,3],false)]
def iJ:List ab:=lz
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:A eA dA iJ :=
  (show A eA dA lz from an (al (m:=0x6402) gw j5 (by decide +kernel)) (aU))
def lu:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def pF:=ac iJ lu
def lx:Tabs:=((Index.flatten lu).map (aw true iJ),[],[],[2,4,6,9],[0,1,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ow:ap true eA dA lx :=
  ai (ad iK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:Cf eA dA lv lx 13 4 12 pF:=O gL ow (D _ _) (by decide +kernel)
def r6:bk:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def ly:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lw:Lo eA dA 6:=by
  have f5:=S kq (nx:=B []) (nl:=0) (Z dA 4) rfl rfl
  have q5:L dA 5 ly:=(f5 ly (Y r6 13 16 [0xc079dfffb1b4a90b8cf]) (by decide +kernel))
  exact X gL q5 (by decide +kernel)
def d3:=0x44fc44fc44fc44fc
def fG:List Nat:=[0,1,2,3]
def lB:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,3,11)]
theorem gM:Bp d3 fG lB:=by decide +kernel
def iL:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:A fG d3 iL :=
  aU
def lA:=(BC [])
def pG:=ac iL lA
def lD:Tabs:=((Index.flatten lA).map (aw true iL),[],[],[2,3,4,5,6,7,10,14],[0,1,8,9,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ox:ap true fG d3 lD :=
  ai (ad iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ks:Cf fG d3 lB lD 0 8 8 pG:=O gM ox (D _ _) (by decide +kernel)
def lE:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lC:Lo fG d3 4:=by
  have f3:=S ks (nx:=B []) (nl:=0) (Z d3 2) rfl rfl
  have q3:L d3 3 lE:=(f3 lE (U 2 512 []) (by decide +kernel))
  exact X gM q3 (by decide +kernel)
def d4:=0x5744574457445744
def fH:List Nat:=[0,1,2,3]
def lG:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,9,13),(3,0,8)]
theorem gN:Bp d4 fH lG:=by decide +kernel
def iN:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:A fH d4 iN :=
  aU
def lF:=(BC [])
def pH:=ac iN lF
def lI:Tabs:=((Index.flatten lF).map (aw true iN),[],[],[2,6,8,9,10,12,14],[0,1,3,4,5,7,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oy:ap true fH d4 lI :=
  ai (ad iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:Cf fH d4 lG lI 0 7 9 pH:=O gN oy (D _ _) (by decide +kernel)
def lJ:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lH:Lo fH d4 4:=by
  have f3:=S kt (nx:=B []) (nl:=0) (Z d4 2) rfl rfl
  have q3:L d4 3 lJ:=(f3 lJ (U 2 512 []) (by decide +kernel))
  exact X gN q3 (by decide +kernel)
def dB:=0x4c304c304c304c30
def eB:List Nat:=[0,1,2,3]
def lL:List (Nat × Nat × Nat):=[(0,14,15),(1,4,6),(2,0,4),(3,2,10)]
theorem gO:Bp dB eB lL:=by decide +kernel
def lP:List ab:=[(0xaaaa,5,[1,2,3],false)]
def iP:List ab:=lP
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:A eB dB iP :=
  (show A eB dB lP from an (al (m:=0x6421) gw j5 (by decide +kernel)) (aU))
def lK:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def pI:=ac iP lK
def lN:Tabs:=((Index.flatten lK).map (aw true iP),[],[],[4,5,10,11,14],[0,1,2,3,6,7,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oz:ap true eB dB lN :=
  ai (ad iQ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:Cf eB dB lL lN 13 5 11 pI:=O gO oz (D _ _) (by decide +kernel)
def r7:bk:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def lO:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lM:Lo eB dB 6:=by
  have f5:=S ku (nx:=B []) (nl:=0) (Z dB 4) rfl rfl
  have q5:L dB 5 lO:=(f5 lO (Y r7 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact X gO q5 (by decide +kernel)
def dC:=0x5c705c705c705c70
def eC:List Nat:=[0,1,2,3]
def lR:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,2,10)]
theorem gP:Bp dC eC lR:=by decide +kernel
def lV:List ab:=[(0xaaaa,5,[1,2,3],false)]
def iR:List ab:=lV
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:A eC dC iR :=
  (show A eC dC lV from an (al (m:=0x6421) gw j5 (by decide +kernel)) (aU))
def lQ:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def pJ:=ac iR lQ
def lT:Tabs:=((Index.flatten lQ).map (aw true iR),[],[],[4,5,6,10,11,12,14],[0,1,2,3,7,8,9,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oA:ap true eC dC lT :=
  ai (ad iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:Cf eC dC lR lT 13 7 9 pJ:=O gP oA (D _ _) (by decide +kernel)
def lU:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lS:Lo eC dC 6:=by
  have f5:=S kv (nx:=B []) (nl:=0) (Z dC 4) rfl rfl
  have q5:L dC 5 lU:=(f5 lU (U 16 128 [0xcba98765432100000000000000]) (by decide +kernel))
  exact X gP q5 (by decide +kernel)
def d5:=0x7370737073707370
def fI:List Nat:=[0,1,2,3]
def lX:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
theorem gQ:Bp d5 fI lX:=by decide +kernel
def iT:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:A fI d5 iT :=
  aU
def lW:=(BC [])
def pK:=ac iT lW
def lZ:Tabs:=((Index.flatten lW).map (aw true iT),[],[],[4,5,6,8,9,12,13,14],[0,1,2,3,7,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oB:ap true fI d5 lZ :=
  ai (ad iU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:Cf fI d5 lX lZ 0 8 8 pK:=O gQ oB (D _ _) (by decide +kernel)
def l0:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lY:Lo fI d5 4:=by
  have f3:=S kx (nx:=B []) (nl:=0) (Z d5 2) rfl rfl
  have q3:L d5 3 l0:=(f3 l0 (U 2 512 []) (by decide +kernel))
  exact X gQ q3 (by decide +kernel)
def d6:=0x545c545c545c545c
def fJ:List Nat:=[0,1,2,3]
def l4:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,3,11)]
theorem iV:Bp d6 fJ l4:=by decide +kernel
def iW:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:A fJ d6 iW :=
  aU
def l3:=(BC [])
def pM:=ac iW l3
def l5:Tabs:=((Index.flatten l3).map (aw true iW),[],[],[2,3,4,6,10,12,14],[0,1,5,7,8,9,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oC:ap true fJ d6 l5 :=
  ai (ad iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:Cf fJ d6 l4 l5 0 7 9 pM:=O iV oC (D _ _) (by decide +kernel)
def l6:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pL:Lo fJ d6 4:=by
  have f3:=S ky (nx:=B []) (nl:=0) (Z d6 2) rfl rfl
  have q3:L d6 3 l6:=(f3 l6 (U 2 512 []) (by decide +kernel))
  exact X iV q3 (by decide +kernel)
def cP:=0x545c7370545c7370
def eD:List Nat:=[0,1,2,3,4]
def l8:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,2,18)]
theorem iY:Bp cP eD l8:=by decide +kernel
def md:List ab:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],true),(0xffff,4,[0,1,2,3],false)]
def iZ:List ab:=md
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i0:A eD cP iZ :=
  (show A eD cP md from an (al (m:=0x86420) pl sD (by decide +kernel)) (an (al (m:=0x86421) gL lw (by decide +kernel)) (an (al (m:=0x86402) gM lC (by decide +kernel)) (an (al (m:=0x86412) gN lH (by decide +kernel)) (an (al (m:=0x86042) gO lM (by decide +kernel)) (an (al (m:=0x80642) gP lS (by decide +kernel)) (an (al (m:=0x81642) kY rr (by decide +kernel)) (an (al (m:=0x8642) gQ lY (by decide +kernel)) (aU)))))))))
def l7:=(IC 16 (BC (JC 64 16 0x1959226465898580a63864a5921428818c9622584960248)) (BC (JC 64 5 0x3066a59a165a5961)))
def pO:=ac iZ l7
def l9:Tabs:=((Index.flatten l7).map (aw true iZ),[],[[],[3,2,1,2,3]],[4,5,6,8,9,12,13,14,18,19,20,22,26,28,30],[0,1,2,3,7,10,11,15,16,17,21,23,24,25,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:ap true eD cP l9 :=
  ai (ad i0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fg:Cf eD cP l8 l9 21 15 16 pO:=O iY oD (D _ _) (by decide +kernel)
def r9:bk:=K 21 0x1d9318 128 585 [0xdf75fbc1e9a99aad147]
def r8:bk:=K 43 0x73d19319d24 32 819 [0x50bd8b8b9a940e07308949aab2]
def gR:=F Wd 94 ((U 128 73 [0x538edd4a2]).take 5)
def pP:=(B gR)
def gS:=F Wd 94 (Y r9 110 128 [0x749f2c9f2a993e43])
def pQ:=(B gS)
def mc:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pN:Lo eD cP 8:=by
  have f5:=S fg (nx:=B []) (nl:=0) (Z cP 4) rfl rfl
  have q5:L cP 5 gR:=(f5 gR (U 16 128 [0xeeb7ddcb]) (by decide +kernel))
  have e5:1 = gR.length:=by decide +kernel
  have f6:=S fg (nx:=pP) q5 e5 rfl
  have q6:L cP 6 gS:=(f6 gS (U 32 102 [0xe389a26816058421059167aa8f080040101eb121073d54721cc9498a841467004019494739e5211cc69ce93398b29142718003]) (by decide +kernel))
  have e6:3 = gS.length:=by decide +kernel
  have f7:=S fg (nx:=pQ) q6 e6 rfl
  have q7:L cP 7 mc:=(f7 mc (Y r8 21 32 [0x5249b6db6dbc4562f1684926dbffffffffffff]) (by decide +kernel))
  exact X iY q7 (by decide +kernel)
def d7:=0xe2e2e2e2e2e2e2e2
def fK:List Nat:=[0,1,2]
def mf:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6)]
theorem gT:Bp d7 fK mf:=by decide +kernel
def i3:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i4:A fK d7 i3 :=
  aU
def me:=(BC [])
def pR:=ac i3 me
def mh:Tabs:=((Index.flatten me).map (aw true i3),[],[],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oE:ap true fK d7 mh :=
  ai (ad i4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:Cf fK d7 mf mh 0 4 4 pR:=O gT oE (D _ _) (by decide +kernel)
def mi:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mg:Lo fK d7 3:=by
  have f2:=S kA (nx:=B []) (nl:=0) (Z d7 1) rfl rfl
  have q2:L d7 2 mi:=(f2 mi (U 2 512 []) (by decide +kernel))
  exact X gT q2 (by decide +kernel)
def d8:=0x3202320232023202
def fL:List Nat:=[0,1,2,3]
def mk:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,4,12)]
theorem i5:Bp d8 fL mk:=by decide +kernel
def i6:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:A fL d8 i6 :=
  aU
def mj:=(BC [])
def pT:=ac i6 mj
def ml:Tabs:=((Index.flatten mj).map (aw true i6),[],[],[1,9,12,13],[0,2,3,4,5,6,7,8,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oF:ap true fL d8 ml :=
  ai (ad i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:Cf fL d8 mk ml 0 4 12 pT:=O i5 oF (D _ _) (by decide +kernel)
def mm:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pS:Lo fL d8 4:=by
  have f3:=S kB (nx:=B []) (nl:=0) (Z d8 2) rfl rfl
  have q3:L d8 3 mm:=(f3 mm (U 2 512 []) (by decide +kernel))
  exact X i5 q3 (by decide +kernel)
def d9:=0xcacacacacacacaca
def fM:List Nat:=[0,1,2]
def mo:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem gU:Bp d9 fM mo:=by decide +kernel
def i9:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:A fM d9 i9 :=
  aU
def mn:=(BC [])
def p4:=ac i9 mn
def mr:Tabs:=((Index.flatten mn).map (aw true i9),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oI:ap true fM d9 mr :=
  ai (ad jc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Cf fM d9 mo mr 0 4 4 p4:=O gU oI (D _ _) (by decide +kernel)
def mt:=F Wd 94 ((U 64 85 [0x37ae2]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mq:Lo fM d9 3:=by
  have f2:=S kF (nx:=B []) (nl:=0) (Z d9 1) rfl rfl
  have q2:L d9 2 mt:=(f2 mt (U 2 512 []) (by decide +kernel))
  exact X gU q2 (by decide +kernel)
def cQ:=0x32ca32ca32ca32ca
def eE:List Nat:=[0,1,2,3]
def mv:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem gV:Bp cQ eE mv:=by decide +kernel
def mA:List ab:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],true),(0x3333,3,[0,2,3],false),(0xff,3,[0,1,2],false)]
def jd:List ab:=mA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:A eE cQ jd :=
  (show A eE cQ mA from an (al (m:=0x6420) iH ou (by decide +kernel)) (an (al (m:=0x6421) k3 rG (by decide +kernel)) (an (al (m:=0x6402) gT mg (by decide +kernel)) (an (al (m:=0x642) gU mq (by decide +kernel)) (aU)))))
def mu:=(BC (JC 32 7 0x2325ac8558214c100))
def p5:=ac jd mu
def mx:Tabs:=((Index.flatten mu).map (aw true jd),[],[[],[2,1,2]],[1,3,6,7,9,12,13],[0,2,4,5,8,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oJ:ap true eE cQ mx :=
  ai (ad je (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fi:Cf eE cQ mv mx 7 7 9 p5:=O gV oJ (D _ _) (by decide +kernel)
def sh:bk:=K 21 0x1cb1c8 128 585 [0xdd5a21c2f761bd22247]
def sg:bk:=K 15 0x7648 8 1365 [0xe756a0]
def gW:=F Wd 94 ((U 64 85 [0xdeb88e]).take 4)
def p6:=(B gW)
def gX:=F Wd 94 (Y sh 110 128 [0x34705dd63ba9])
def p7:=(B gX)
def my:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mw:Lo eE cQ 6:=by
  have f3:=S fi (nx:=B []) (nl:=0) (Z cQ 2) rfl rfl
  have q3:L cQ 3 gW:=(f3 gW (U 8 170 [0x5]) (by decide +kernel))
  have e3:1 = gW.length:=by decide +kernel
  have f4:=S fi (nx:=p6) q3 e3 rfl
  have q4:L cQ 4 gX:=(f4 gX (U 8 170 [0xbc781]) (by decide +kernel))
  have e4:3 = gX.length:=by decide +kernel
  have f5:=S fi (nx:=p7) q4 e4 rfl
  have q5:L cQ 5 my:=(f5 my (Y sg 7 16 [0x4bfbe4d9f6bd8f406c0]) (by decide +kernel))
  exact X gV q5 (by decide +kernel)
def ea:=0xc0a0c0a0c0a0c0a
def fN:List Nat:=[0,1,2,3]
def mC:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,1,5),(3,1,9)]
theorem jf:Bp ea fN mC:=by decide +kernel
def jg:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:A fN ea jg :=
  aU
def mB:=(BC [])
def p9:=ac jg mB
def mD:Tabs:=((Index.flatten mB).map (aw true jg),[],[],[1,3,10,11],[0,2,4,5,6,7,8,9,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oK:ap true fN ea mD :=
  ai (ad jh (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf fN ea mC mD 0 4 12 p9:=O jf oK (D _ _) (by decide +kernel)
def mE:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p8:Lo fN ea 4:=by
  have f3:=S kG (nx:=B []) (nl:=0) (Z ea 2) rfl rfl
  have q3:L ea 3 mE:=(f3 mE (U 2 512 []) (by decide +kernel))
  exact X jf q3 (by decide +kernel)
def dD:=0x3020c0a03020c0a
def eF:List Nat:=[0,1,2,3,4]
def mG:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,1,5),(3,1,9),(4,3,19)]
theorem ji:Bp dD eF mG:=by decide +kernel
def mJ:List ab:=[(0xf0f0f0f,6,[0,1,3,4],false)]
def jj:List ab:=mJ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jk:A eF dD jj :=
  (show A eF dD mJ from an (al (m:=0x86042) gV mw (by decide +kernel)) (aU))
def mF:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314012312212112014214110)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def qb:=ac jj mF
def mH:Tabs:=((Index.flatten mF).map (aw true jj),[],[],[1,3,10,11,17,24,25],[0,2,4,5,7,8,9,14,15,16,19,21,26,27,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oL:ap true eF dD mH :=
  ai (ad jk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Cf eF dD mG mH 25 7 16 qb:=O ji oL (D _ _) (by decide +kernel)
def si:bk:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def mI:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qa:Lo eF dD 7:=by
  have f6:=S kH (nx:=B []) (nl:=0) (Z dD 5) rfl rfl
  have q6:L dD 6 mI:=(f6 mI (Y si 25 32 [0x1ca621000fdfbcfdd79c703b6eb2f36b6b54c08c3f5d]) (by decide +kernel))
  exact X ji q6 (by decide +kernel)
def ec:=0xfa02fa02fa02fa02
def fO:List Nat:=[0,1,2,3]
def mL:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
theorem gY:Bp ec fO mL:=by decide +kernel
def jl:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jm:A fO ec jl :=
  aU
def mK:=(BC [])
def qc:=ac jl mK
def mN:Tabs:=((Index.flatten mK).map (aw true jl),[],[],[1,9,11,12,13,14,15],[0,2,3,4,5,6,7,8,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oM:ap true fO ec mN :=
  ai (ad jm (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:Cf fO ec mL mN 0 7 9 qc:=O gY oM (D _ _) (by decide +kernel)
def mO:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mM:Lo fO ec 4:=by
  have f3:=S kI (nx:=B []) (nl:=0) (Z ec 2) rfl rfl
  have q3:L ec 3 mO:=(f3 mO (U 2 512 []) (by decide +kernel))
  exact X gY q3 (by decide +kernel)
def dE:=0xf2caf2caf2caf2ca
def eG:List Nat:=[0,1,2,3]
def mQ:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem gZ:Bp dE eG mQ:=by decide +kernel
def mU:List ab:=[(0xaaaa,5,[1,2,3],true)]
def jn:List ab:=mU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:A eG dE jn :=
  (show A eG dE mU from an (al (m:=0x6421) gw j5 (by decide +kernel)) (aU))
def mP:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def qd:=ac jn mP
def mS:Tabs:=((Index.flatten mP).map (aw true jn),[],[],[1,3,6,7,9,12,13,14,15],[0,2,4,5,8,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oN:ap true eG dE mS :=
  ai (ad jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:Cf eG dE mQ mS 13 9 7 qd:=O gZ oN (D _ _) (by decide +kernel)
def mT:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mR:Lo eG dE 6:=by
  have f5:=S kJ (nx:=B []) (nl:=0) (Z dE 4) rfl rfl
  have q5:L dE 5 mT:=(f5 mT (U 16 128 [0xcba98765432100000000000000]) (by decide +kernel))
  exact X gZ q5 (by decide +kernel)
def dF:=0xa28aa28aa28aa28a
def eH:List Nat:=[0,1,2,3]
def mW:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem jp:Bp dF eH mW:=by decide +kernel
def mZ:List ab:=[(0xaaaa,5,[1,2,3],true)]
def jq:List ab:=mZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:A eH dF jq :=
  (show A eH dF mZ from an (al (m:=0x6421) gw j5 (by decide +kernel)) (aU))
def mV:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def qf:=ac jq mV
def mX:Tabs:=((Index.flatten mV).map (aw true jq),[],[],[1,3,7,9,13,15],[0,2,4,5,6,8,10,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oO:ap true eH dF mX :=
  ai (ad jr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Cf eH dF mW mX 13 6 10 qf:=O jp oO (D _ _) (by decide +kernel)
def sj:bk:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def mY:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qe:Lo eH dF 6:=by
  have f5:=S kK (nx:=B []) (nl:=0) (Z dF 4) rfl rfl
  have q5:L dF 5 mY:=(f5 mY (Y sj 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact X jp q5 (by decide +kernel)
def ed:=0xcc8acc8acc8acc8a
def fP:List Nat:=[0,1,2,3]
def m6:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem g0:Bp ed fP m6:=by decide +kernel
def js:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:A fP ed js :=
  aU
def m5:=(BC [])
def qg:=ac js m5
def m8:Tabs:=((Index.flatten m5).map (aw true js),[],[],[1,3,7,10,11,14,15],[0,2,4,5,6,8,9,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oP:ap true fP ed m8 :=
  ai (ad jt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf fP ed m6 m8 0 7 9 qg:=O g0 oP (D _ _) (by decide +kernel)
def m9:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m7:Lo fP ed 4:=by
  have f3:=S kL (nx:=B []) (nl:=0) (Z ed 2) rfl rfl
  have q3:L ed 3 m9:=(f3 m9 (U 2 512 []) (by decide +kernel))
  exact X g0 q3 (by decide +kernel)
def cu:=0xffa2cc8affa2cc8a
def eI:List Nat:=[0,1,2,3,4]
def ne:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9),(4,3,19)]
theorem ju:Bp cu eI ne:=by decide +kernel
def nh:List ab:=[(0xaaaaaaaa,6,[1,2,3,4],true),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
def jv:List ab:=nh
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:A eI cu jv :=
  (show A eI cu nh from an (al (m:=0x86421) gL lw (by decide +kernel)) (an (al (m:=0x86402) gY mM (by decide +kernel)) (an (al (m:=0x86042) gZ mR (by decide +kernel)) (an (al (m:=0x80642) jp qe (by decide +kernel)) (an (al (m:=0x8642) g0 m7 (by decide +kernel)) (aU))))))
def na:=(IC 16 (BC (JC 64 16 0x646569919526564698580260610a06444864650618c1620584160040)) (BC (JC 32 7 0x3366259b50ac42668b2c5972cac92)))
def qi:=ac jv na
def nf:Tabs:=((Index.flatten na).map (aw true jv),[],[[],[3,2,1,2,3]],[1,3,7,10,11,14,15,17,21,23,24,25,26,27,28,29],[0,2,4,5,6,8,9,12,13,16,18,19,20,22])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oQ:ap true eI cu nf :=
  ai (ad jw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem de:Cf eI cu ne nf 23 16 14 qi:=O ju oQ (D _ _) (by decide +kernel)
def qj:bk:=K 27 0x7526724 128 585 [0x23d3dd79ba29aadfbc361efa9]
def sk:bk:=K 47 0x7b43c931a5c8 32 819 [0x29c90902b4626d30a846b8d0f73571]
def g1:=F Wd 94 ((U 128 73 [0xa71dfa2]).take 4)
def qk:=(B g1)
def g2:=F Wd 94 ((U 128 73 [0x538edd11b]).take 5)
def ql:=(B g2)
def g3:=F Wd 94 (Y qj 110 128 [0xeec517e81])
def qm:=(B g3)
def g4:=F Wd 94 (Y qj 110 128 [0x1bdea8dea023dea24])
def qn:=(B g4)
def ng:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qh:Lo eI cu 8:=by
  have f3:=S de (nx:=B []) (nl:=0) (Z cu 2) rfl rfl
  have q3:L cu 3 g1:=(f3 g1 (U 2 512 []) (by decide +kernel))
  have e3:1 = g1.length:=by decide +kernel
  have f4:=S de (nx:=qk) q3 e3 rfl
  have q4:L cu 4 g2:=(f4 g2 (U 32 102 [0x17]) (by decide +kernel))
  have e4:1 = g2.length:=by decide +kernel
  have f5:=S de (nx:=ql) q4 e4 rfl
  have q5:L cu 5 g3:=(f5 g3 (U 32 102 [0x2b5422b4a520dba1ef739ac6316b]) (by decide +kernel))
  have e5:2 = g3.length:=by decide +kernel
  have f6:=S de (nx:=qm) q5 e5 rfl
  have q6:L cu 6 g4:=(f6 g4 (U 32 102 [0x103896258c64691a5294544522ea44632900401085110842124e845d48220a7394c94986838421004019d948422d69cec318c63120b6b14c69cf134182818003]) (by decide +kernel))
  have e6:3 = g4.length:=by decide +kernel
  have f7:=S de (nx:=qn) q6 e6 rfl
  have q7:L cu 7 ng:=(f7 ng (Y sk 23 32 [0x1ffffdb6db7edaabd66b15ffffb6cdb6fdb6db6db6db]) (by decide +kernel))
  exact X ju q7 (by decide +kernel)
def df:=0xcf8a000acf8a000a
def eJ:List Nat:=[0,1,2,3,4]
def nj:List (Nat × Nat × Nat):=[(0,0,1),(1,21,23),(2,1,5),(3,1,9),(4,7,23)]
theorem jx:Bp df eJ nj:=by decide +kernel
def np:List ab:=[(0xaaaaaaaa,4,[1,2,3,4],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false)]
def jy:List ab:=np
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:A eJ df jy :=
  (show A eJ df np from an (al (m:=0x86421) gM lC (by decide +kernel)) (an (al (m:=0x86402) i5 pS (by decide +kernel)) (an (al (m:=0x86412) gY mM (by decide +kernel)) (aU))))
def ni:=(BC (JC 32 3 0x4100))
def qp:=ac jy ni
def nm:Tabs:=((Index.flatten ni).map (aw true jy),[],[[]],[1,3,17,19,23,24,25,26,27,30,31],[0,2,5,7,8,9,10,11,14,15,16,18,21,22,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oR:ap true eJ df nm :=
  ai (ad jz (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:Cf eJ df nj nm 3 11 16 qp:=O jx oR (D _ _) (by decide +kernel)
def g6:=F Wd 94 ((U 128 73 [0x4d8edd58a]).take 5)
def qq:=(B g6)
def nn:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qo:Lo eJ df 6:=by
  have f4:=S g5 (nx:=B []) (nl:=0) (Z df 3) rfl rfl
  have q4:L df 4 g6:=(f4 g6 (U 2 512 []) (by decide +kernel))
  have e4:1 = g6.length:=by decide +kernel
  have f5:=S g5 (nx:=qq) q4 e4 rfl
  have q5:L df 5 nn:=(f5 nn (U 4 256 [0x99c]) (by decide +kernel))
  exact X jx q5 (by decide +kernel)
def ee:=0xc0fac0fac0fac0fa
def fR:List Nat:=[0,1,2,3]
def nr:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,1,9)]
theorem g7:Bp ee fR nr:=by decide +kernel
def jA:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jB:A fR ee jA :=
  aU
def nq:=(BC [])
def qy:=ac jA nq
def nt:Tabs:=((Index.flatten nq).map (aw true jA),[],[],[1,3,4,5,6,7,14,15],[0,2,8,9,10,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oV:ap true fR ee nt :=
  ai (ad jB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:Cf fR ee nr nt 0 8 8 qy:=O g7 oV (D _ _) (by decide +kernel)
def nu:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ns:Lo fR ee 4:=by
  have f3:=S kN (nx:=B []) (nl:=0) (Z ee 2) rfl rfl
  have q3:L ee 3 nu:=(f3 nu (U 2 512 []) (by decide +kernel))
  exact X g7 q3 (by decide +kernel)
def ef:=0x808a808a808a808a
def fS:List Nat:=[0,1,2,3]
def ny:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
theorem jC:Bp ef fS ny:=by decide +kernel
def jD:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jE:A fS ef jD :=
  aU
def nw:=(BC [])
def qA:=ac jD nw
def nz:Tabs:=((Index.flatten nw).map (aw true jD),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oW:ap true fS ef nz :=
  ai (ad jE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kO:Cf fS ef ny nz 0 4 12 qA:=O jC oW (D _ _) (by decide +kernel)
def nA:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qz:Lo fS ef 4:=by
  have f3:=S kO (nx:=B []) (nl:=0) (Z ef 2) rfl rfl
  have q3:L ef 3 nA:=(f3 nA (U 2 512 []) (by decide +kernel))
  exact X jC q3 (by decide +kernel)
def dG:=0xcc80cf8acc80cf8a
def eK:List Nat:=[0,1,2,3,4]
def nC:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,1,17)]
theorem jF:Bp dG eK nC:=by decide +kernel
def nF:List ab:=[(0xaaaaaaaa,4,[1,2,3,4],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false)]
def jG:List ab:=nF
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jH:A eK dG jG :=
  (show A eK dG nF from an (al (m:=0x86421) gN lH (by decide +kernel)) (an (al (m:=0x86042) g7 ns (by decide +kernel)) (an (al (m:=0x80642) jC qz (by decide +kernel)) (aU))))
def nB:=(BC (JC 32 3 0x2200))
def qC:=ac jG nB
def nD:Tabs:=((Index.flatten nB).map (aw true jG),[],[],[1,3,7,8,9,10,11,14,15,23,26,27,30,31],[0,2,4,5,6,12,13,17,18,19,21,22,24,25,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oX:ap true eK dG nD :=
  ai (ad jH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Cf eK dG nC nD 3 14 16 qC:=O jF oX (D _ _) (by decide +kernel)
def nE:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qB:Lo eK dG 6:=by
  have f5:=S kP (nx:=B []) (nl:=0) (Z dG 4) rfl rfl
  have q5:L dG 5 nE:=(f5 nE (U 4 256 [0xa4]) (by decide +kernel))
  exact X jF q5 (by decide +kernel)
def eg:=0xcf0acf0acf0acf0a
def fT:List Nat:=[0,1,2,3]
def nH:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,1,5),(3,0,8)]
theorem g8:Bp eg fT nH:=by decide +kernel
def jI:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jJ:A fT eg jI :=
  aU
def nG:=(BC [])
def qD:=ac jI nG
def nJ:Tabs:=((Index.flatten nG).map (aw true jI),[],[],[1,3,8,9,10,11,14,15],[0,2,4,5,6,7,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oY:ap true fT eg nJ :=
  ai (ad jJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:Cf fT eg nH nJ 0 8 8 qD:=O g8 oY (D _ _) (by decide +kernel)
def nK:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nI:Lo fT eg 4:=by
  have f3:=S kQ (nx:=B []) (nl:=0) (Z eg 2) rfl rfl
  have q3:L eg 3 nK:=(f3 nK (U 2 512 []) (by decide +kernel))
  exact X g8 q3 (by decide +kernel)
def cm:=0xcf0af0aacf0af0aa
def eh:List Nat:=[0,1,2,3,4]
def nM:List (Nat × Nat × Nat):=[(0,0,1),(1,28,30),(2,8,12),(3,1,9),(4,5,21)]
theorem jK:Bp cm eh nM:=by decide +kernel
def nP:List ab:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],true),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0x3030303,3,[0,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0x55005500,4,[1,2,4],false),(0x3333,3,[0,2,3],false)]
def nQ:List ab:=[(0xffff0000,4,[0,1,2,3],false)]
def jL:List ab:=(nP ++ nQ)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:A eh cm jL :=
  (h7 (show A eh cm nP from an (al (m:=0x86420) pc su (by decide +kernel)) (an (al (m:=0x86421) gO lM (by decide +kernel)) (an (al (m:=0x86402) gV mw (by decide +kernel)) (an (al (m:=0x86412) gZ mR (by decide +kernel)) (an (al (m:=0x64002) gT mg (by decide +kernel)) (an (al (m:=0x86142) g7 ns (by decide +kernel)) (an (al (m:=0x61420) o8 so (by decide +kernel)) (an (al (m:=0x6402) gU mq (by decide +kernel)) (aU))))))))) (show A eh cm nQ from an (al (m:=0x18642) g8 nI (by decide +kernel)) (aU)))
def nL:=(IC 16 (BC (JC 64 16 0x430010994245a896925a0967259896525909472518944248)) (IC 16 (BC (JC 128 16 0x646524cac829919454532126432c845a80b5116a32e202050886510898)) (BC (JC 32 8 0x8a67533459b2cb9658b2b26995924c8cba))))
def qF:=ac jL nL
def nN:Tabs:=((Index.flatten nL).map (aw true jL),[],[[],[3,2,3]],[1,3,5,7,12,13,14,15,17,19,24,25,26,27,30,31],[0,2,4,6,8,9,10,11,16,18,20,21,22,23,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oZ:ap true eh cm nN :=
  ai (ad jM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dg:Cf eh cm nM nN 40 16 16 qF:=O jK oZ (D _ _) (by decide +kernel)
def o0:bk:=K 39 0x74bc299964 128 585 [0x8f79137604c4d58c2374d56cf00abf15eb2]
def qG:bk:=K 81 0x1f1e899362d9393197898 64 682 [0x1534e1479cc9a369844a2c11904c481f79d7192480c28a800f8569646d7494]
def g9:=F Wd 94 ((U 128 73 [0x8ccd58a]).take 4)
def qH:=(B g9)
def hA:=F Wd 94 (Y o0 110 128 [0xef0557e388ef46a27e28])
def qI:=(B hA)
def hD:=F Wd 94 (Y o0 110 128 [0xef1a89f89bd011def51b9b4ef537b8a2fdc46cdf42a3c37aa21])
def qJ:=(B hD)
def hF:=F Wd 94 (Y o0 110 128 [0x53bd4dee26f7ca3bdea8bdea366f7a8e1])
def qK:=(B hF)
def nO:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qE:Lo eh cm 8:=by
  have f3:=S dg (nx:=B []) (nl:=0) (Z cm 2) rfl rfl
  have q3:L cm 3 g9:=(f3 g9 (U 2 512 []) (by decide +kernel))
  have e3:1 = g9.length:=by decide +kernel
  have f4:=S dg (nx:=qH) q3 e3 rfl
  have q4:L cm 4 hA:=(f4 hA (U 64 85 [0x28a28]) (by decide +kernel))
  have e4:4 = hA.length:=by decide +kernel
  have f5:=S dg (nx:=qI) q4 e4 rfl
  have q5:L cm 5 hD:=(f5 hD (U 64 85 [0xa903e93404ea4d48a18a181fa1e51d40f9cd01c3d03403a9a0c2e830b36b6532cc]) (by decide +kernel))
  have e5:9 = hD.length:=by decide +kernel
  have f6:=S dg (nx:=qJ) q5 e5 rfl
  have q6:L cm 6 hF:=(f6 hF (Y qG 40 64 [0x777775bddddd7bdef493def7eeeb7baeefffd5b04f04f04c30dc3a1721f8267f2269953c23c3749061fe9df99fb15b15b15d195f73be77fe3f92bacb5b115495,0xdfbf39e05dcdb9dc0afc8cc8cc8cca4673399caf629e0c562b1cb025de5c7fe0c194174234234232a11c8e471f5d754f7d56ab57777c751acd5e77776f77775b,0x1955e670d377337efc9682e170b9417417416bdaf766f756713f]) (by decide +kernel))
  have e6:6 = hF.length:=by decide +kernel
  have f7:=S dg (nx:=qK) q6 e6 rfl
  have q7:L cm 7 nO:=(f7 nO (Y qG 40 64 [0x17a73e3aed46b759afcef5e2c9242c9242c924492556492492492]) (by decide +kernel))
  exact X jK q7 (by decide +kernel)
def ei:=0x880a880a880a880a
def fU:List Nat:=[0,1,2,3]
def nU:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,1,5),(3,1,9)]
theorem jN:Bp ei fU nU:=by decide +kernel
def jO:List ab:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:A fU ei jO :=
  aU
def nS:=(BC [])
def qM:=ac jO nS
def nV:Tabs:=((Index.flatten nS).map (aw true jO),[],[],[1,3,11,15],[0,2,4,5,6,7,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o3:ap true fU ei nV :=
  ai (ad jP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Cf fU ei nU nV 0 4 12 qM:=O jN o3 (D _ _) (by decide +kernel)
def nW:=F Wd 94 ((U 128 73 [0x8edd5a2]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qL:Lo fU ei 4:=by
  have f3:=S kR (nx:=B []) (nl:=0) (Z ei 2) rfl rfl
  have q3:L ei 3 nW:=(f3 nW (U 2 512 []) (by decide +kernel))
  exact X jN q3 (by decide +kernel)
def dH:=0x880a80aa880a80aa
def eL:List Nat:=[0,1,2,3,4]
def nY:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,5,21)]
theorem jQ:Bp dH eL nY:=by decide +kernel
def n6:List ab:=[(0xaaaaaaaa,6,[1,2,3,4],true)]
def jR:List ab:=n6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:A eL dH jR :=
  (show A eL dH n6 from an (al (m:=0x86421) gP lS (by decide +kernel)) (aU))
def nX:=(IC 16 (BC (JC 16 16 0x4614514416316216116014214112312212112014314010)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def qO:=ac jR nX
def nZ:Tabs:=((Index.flatten nX).map (aw true jR),[],[],[1,3,5,7,15,17,19,27,31],[0,2,4,6,9,11,13,14,16,18,21,23,25,26,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o4:ap true eL dH nZ :=
  ai (ad jS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:Cf eL dH nY nZ 25 9 16 qO:=O jQ o4 (D _ _) (by decide +kernel)
def sn:bk:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def n5:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qN:Lo eL dH 7:=by
  have f6:=S kS (nx:=B []) (nl:=0) (Z dH 5) rfl rfl
  have q6:L dH 6 n5:=(f6 n5 (Y sn 25 32 [0x1ca621fdfbcfdd79c7edbacb6b734eb58c3f5d000000]) (by decide +kernel))
  exact X jQ q6 (by decide +kernel)
def dh:=0xc0f080aac0f080aa
def eM:List Nat:=[0,1,2,3,4]
def n8:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,1,17)]
theorem jT:Bp dh eM n8:=by decide +kernel
def ob:List ab:=[(0xaaaaaaaa,4,[1,2,3,4],true),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false)]
def jU:List ab:=ob
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:A eM dh jU :=
  (show A eM dh ob from an (al (m:=0x86421) gQ lY (by decide +kernel)) (an (al (m:=0x86402) jf p8 (by decide +kernel)) (an (al (m:=0x86412) g0 m7 (by decide +kernel)) (aU))))
def n7:=(BC (JC 32 3 0x4100))
def qQ:=ac jU n7
def n9:Tabs:=((Index.flatten n7).map (aw true jU),[],[[]],[1,3,5,7,15,20,21,22,23,30,31],[0,2,4,6,9,11,13,14,16,17,18,19,26,27,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o5:ap true eM dh n9 :=
  ai (ad jV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:Cf eM dh n8 n9 3 11 16 qQ:=O jT o5 (D _ _) (by decide +kernel)
def hH:=F Wd 94 ((U 128 73 [0x4d8edd585]).take 5)
def qR:=(B hH)
def oa:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qP:Lo eM dh 6:=by
  have f4:=S hG (nx:=B []) (nl:=0) (Z dh 3) rfl rfl
  have q4:L dh 4 hH:=(f4 hH (U 2 512 []) (by decide +kernel))
  have e4:1 = hH.length:=by decide +kernel
  have f5:=S hG (nx:=qR) q4 e4 rfl
  have q5:L dh 5 oa:=(f5 oa (U 4 256 [0x99c]) (by decide +kernel))
  exact X jT q5 (by decide +kernel)
def dI:=0xcccf880acccf880a
def eN:List Nat:=[0,1,2,3,4]
def od:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,1,5),(3,1,9),(4,0,16)]
theorem jW:Bp dI eN od:=by decide +kernel
def oh:List ab:=[(0xaaaaaaaa,4,[1,2,3,4],true),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
def jX:List ab:=oh
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:A eN dI jX :=
  (show A eN dI oh from an (al (m:=0x86421) iV pL (by decide +kernel)) (an (al (m:=0x80642) g8 nI (by decide +kernel)) (an (al (m:=0x8642) jN qL (by decide +kernel)) (aU))))
def oc:=(BC (JC 32 3 0x2200))
def qT:=ac jX oc
def oe:Tabs:=((Index.flatten oc).map (aw true jX),[],[],[1,3,11,15,16,17,18,19,22,23,26,27,30,31],[0,2,4,5,6,7,9,10,13,14,20,21,24,25,28,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o6:ap true eN dI oe :=
  ai (ad jY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Cf eN dI od oe 3 14 16 qT:=O jW o6 (D _ _) (by decide +kernel)
def og:=F Wd 94 ((U 128 73 [0x4d8edd5a2]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qS:Lo eN dI 6:=by
  have f5:=S kT (nx:=B []) (nl:=0) (Z dI 4) rfl rfl
  have q5:L dI 5 og:=(f5 og (U 4 256 [0xa4]) (by decide +kernel))
  exact X jW q5 (by decide +kernel)
def bS:=0xcccf880ac0f080aa
def ej:List Nat:=[0,1,2,3,4,5]
def oj:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,11,15),(3,1,9),(4,1,17),(5,5,37)]
theorem jZ:Bp bS ej oj:=by decide +kernel
def om:List ab:=[(0x5555555555555555,6,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],true),(0x3333333333333333,7,[0,2,3,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],false),(0xff00ff00ff00ff,8,[0,1,2,4,5],false),(0xffff0000ffff,7,[0,1,2,3,5],false)]
def oo:List ab:=[(0x5555000055550000,5,[1,2,3,5],false),(0xffffffff,6,[0,1,2,3,4],false),(0xffffffff00000000,6,[0,1,2,3,4],false)]
def j0:List ab:=(om ++ oo)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:A ej bS j0 :=
  (h7 (show A ej bS om from an (al (m:=0xa86420) ph sy (by decide +kernel)) (an (al (m:=0xa86421) iY pN (by decide +kernel)) (an (al (m:=0xa86402) ji qa (by decide +kernel)) (an (al (m:=0xa86412) ju qh (by decide +kernel)) (an (al (m:=0xa86042) jx qo (by decide +kernel)) (an (al (m:=0xa86142) jF qB (by decide +kernel)) (an (al (m:=0xa80642) jK qE (by decide +kernel)) (an (al (m:=0xa08642) jQ qN (by decide +kernel)) (aU))))))))) (show A ej bS oo from an (al (m:=0x816420) kY rr (by decide +kernel)) (an (al (m:=0xa8642) jT qP (by decide +kernel)) (an (al (m:=0x1a8642) jW qS (by decide +kernel)) (aU)))))
def oi:=(IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 16 16 0x8496796696596498e98d96a96998298196296192392098)) (BC (JC 128 16 0x8292c91c2aa59c52341b1626562c46ac588954b13262434ac468031198f130e26184c289))) (IC 16 (BC (JC 128 16 0x61475544d289180b13180c90429861953143326282cf042905cb111625353054aba10550)) (BC (JC 128 16 0x4502c50c89aa0854101a28d1486e6aa0a958b122ae871554c4ca9988d41516185555e82eaad89130a22a)))) (IC 32 (IC 16 (BC (JC 128 16 0x8d20051a058a349223920828945120a92231328e2014c488c8800a2c1ad4375068b0a0116154b20a)) (BC (JC 128 16 0x666234d4c4c99988933016266250ce619899388d6244d2894a3588946b132238d151ac46a34805412252))) (IC 16 (BC (JC 128 16 0x85840510e62189942311a6288654310ea311a13241ab8404c5086a100b1353262663515459a08140b30a)) (BC (JC 128 16 0x8a7314c4ca1988d59b20aae861512e62589942b11aac8514c512c98a14d42818889751310e99592142c20a))))) (IC 64 (IC 32 (IC 16 (BC (JC 128 16 0x82430446064c1223aad82448904eab608956c132238f155b046a09cc1318232c514c98a18d4301)) (BC (JC 128 16 0x69431b45a4891b48a6932d2402881a452020c11189890892512099412232))) (IC 16 (BC (JC 64 16 0x448ec88e38a8e648238a8e44ca391448dca3c80aa23618d44ca3518dc6359208d29a880a)) (BC (JC 128 16 0x846214c3082a10cc431b162155d086acd90d53471a86934b10e9990c211628414ccc6390c731)))) (IC 32 (IC 16 (BC (JC 128 16 0x86a34f12e9960b0c28a853312c6148b1428a66530b086a262194242928584250ec42a2199943310a)) (BC (JC 64 16 0x69c595182652a1b1668ac98618a86662b162862a299b28646259b285622ac591aaf202a9988a))) (IC 16 (BC (JC 128 16 0x69821502d22a09a453543326632d4c6099853311668214d30cca190c4d165821502ca2994cc329)) (IC 16 (BC (JC 128 16 0x69843508d26a11a4534c20a69531112ca1214d42428a8d535b10cab610d56c20aa288754510ca8a10d46c9)) (BC (JC 128 13 0x35430a698634d30c299a0c3349a6a8514d30a6a15a4d34c28a856914d5082a1da4543348a)))))))
def qV:=ac j0 oi
def ok:Tabs:=((Index.flatten oi).map (aw true j0),[],[[],[4,3,2,3,4]],[1,3,5,7,15,20,21,22,30,31,33,43,47,48,49,58],[0,4,6,9,11,13,14,16,17,18,19,26,37,39,52,53])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o7:ap true ej bS ok :=
  ai (ad j1 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cH:Cf ej bS oj ok 269 16 16 qV:=O jZ o7 (D _ _) (by decide +kernel)
def j2:bk:=K 129 0x1f3c994c2e2d939326be4c99393179318 128 585 [0x5f57babce94d130cb7631086d666a30b81107a5465c48709f3b72d58ad6f796284e94d182e1b1d098a9219080c100bb1ed5592e8681c2e2b5c]
def qW:bk:=K 539 0x7fab24992f249fb9322f264e4c937c99393278993e4c9c993c99327e4c9c9939327864f8ae895c993e2693a1fc327e4c9c993c4c9e4c4f45392a7a4e49bc9939327c498 512 455 [0x503510c1e0d027ba450a2c08944180703435ce781b09de44a4b0401cee71369a4d16833188c60faf976b8572a1409c439f0f6773b1d4d66933a7536043316ca4502713484411c8e06e33180bc5c291100e090174b91bad66430d84ba5cacd1a8b401f8c2602e95cac5427924883d1d8983c1b0d401fefd66b0162a951a40da592a90c6431168a83a13094157ea1479e4e26f0c05810b0499c91c5e1a36596200002812058640daad42c0ada6cf64a31026c2e0958aaf75b857a6e533d9e8ca41a7896974c1144686263c5b07f3d42610fe73381b6c151248fa74299007e3e0e064050b853f1f4f376b95ae9935194c43c23ba94aa405bec2a146e2f16ab253a553e70781a128df569681e885617c90240085df2f8763a1bcce63ad968ab4522504733218c8c3a71add54f577a69080d]
def hJ:=F Wd 94 (Y j2 110 128 [0x2ecc72a77714bd02c60fec1c03f053757fb90ce59a7a1cfa2])
def qX:=(B hJ)
def hK:=F Wd 94 (Y j2 110 128 [0x66077dd9903f053789617b9ff76c6797c160eaff04e4a25bbddcfddb1b65f0583b17dd9965f8bbb92eef925dc249775cb47ddcf97669dcf668a9db192eed0ca8,0x16ef4c6fbb8680be9d98657a7661b8a9dbd929cd3b30cc54ecc34cabc3ced4ae7e8a770cf97a053791c34dde8852ece0a5d])
def qY:=(B hK)
def hL:=F Wd 94 (Y j2 110 128 [0x7c3b36bbe9dbd9b9a73fdec4bb2829761077c0851df1a0583c70d3b6086a1b087661920b077fc13cfe1e9352b373f773f47dd99e32669d86325d9b5d2e64eca8,0xf876184bb30df])
def qZ:=(B hL)
def hO:=F Wd 94 (Y j2 110 128 [0xcc2514f407664bb30f1c34dc6703b087618c97661d2ecdaeffbb373f733d3b34e6e62454d0b9f1fbb3470fdd99ece1534290dc59a3f7668a7fbb332a29d9b942,0x176f667d01a148753de6482c21a170effb429009e704ecdcc69d99e43de9d])
def q0:=(B hO)
def hR:=F Wd 94 (Y j2 110 128 [0x168521b8ce07a4dc5992ecc3bfeecdcc69d99f14f4ecd1c34eccf669ccf89153b33e3854ecd1514eccf42])
def ra:=(B hR)
def ol:=F Wd 94 ((U 128 73 [0x2ccd8edd5a2]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qU:Lo ej bS 10:=by
  have f4:=S cH (nx:=B []) (nl:=0) (Z bS 3) rfl rfl
  have q4:L bS 4 hJ:=(f4 hJ (U 128 73 [0x34d6]) (by decide +kernel))
  have e4:7 = hJ.length:=by decide +kernel
  have f5:=S cH (nx:=qX) q4 e4 rfl
  have q5:L bS 5 hK:=(f5 hK (U 512 56 [0x34448d0688985cd01d0e448d03b87820830f88c38ac421b440e26f188cc381817860600833c347a29]) (by decide +kernel))
  have e5:32 = hK.length:=by decide +kernel
  have f6:=S cH (nx:=qY) q5 e5 rfl
  have q6:L bS 6 hL:=(f6 hL (U 512 56 [0x16c943a1d0e8b85a2d168200e003e43c5814121ec0c2a868a04e268f8907c06150a21c3c124787c3415168c462309847c2703018c05f2f1782e5d0b974b85b,0x2a8d0aa542a14ca40128944024b2892894502793c9c4d238049332244d448452291c8a450a8649647009223024a011c641c188ca1b14190c86231038222313,0x1dc591c12050e82100440581412084ca65329944672391c846173985c2f1d1188ce4728b4682e17381c0de6f0b85cde6f2611c92170b95c2e578c9546855,0x379c8e49f4f9c4e2723931d6a735aad64472391c4e2b55ab1d86c6633158ac45a9bd86432202010440390c2e408750486438bc6c2e171fd308040038207e3f,0x4b3399cd16833d9e150ab399ccd66ad96eb65b0ed76ba4a25174964b2d56eb95c2dd6eb65b1a0d0150abece2fb393158afb4f9cd3efb7d9c4e2723927d3e6f,0xf87cd46a93caa4d290b85c73441c0dc3e2005078374c0c8680201461288a5146231184b4622d172844880968944a24568a44a211087432e5a4ce67a512896,0xe11084401f0507a4a1b0d064d41f351a8120a10800002191cac2e6a]) (by decide +kernel))
  have e6:21 = hL.length:=by decide +kernel
  have f7:=S cH (nx:=qZ) q6 e6 rfl
  have q7:L bS 7 hO:=(f7 hO (Y qW 269 512 [0x1bf31bfbf2994ca653a414ca748bfbfbfbfbfbf434343750d0d0d0d0e54343417f7f7e82fdd6e3c441042293ff47ae4e45dcf73dcf7329ff14ff90da43434343,0x6cb2cb3fffffffeedd533a06a61e3c7ffa9bfffffffe1d75343eea6b1b5552492592497e739ce73bf39e249249246a4924924ed89e904e4f48bfbfbfbfbfbf,0x1f3c36f679fcfe7f3f9d1859d0b3805a55a2d12b33b3ce3c7f9ea5b934591a304d04ac958426844d089a11b2cb00ecb3fffffffffffffecffffbb0303bbb21b7,0xeeceeec8ecc5616f39ed28f6947b59668bb02d6598adc07b80f7070b1c1c1c1c1c1beeccc6fbb6a11d423a8475165cb81d422b457669ad16833d968b2c0b59a6,0x6cb2c9562e54158d8c119cce6733d867b2cb2c21624081020408102040810b081020408102043becd9b33dbb76eddbb76edd96edc56eddbb76e2d168b45a2d16,0x61a186a28c36701e2275de318c4ec46200f0b3b0b85c46170b85c3ae9f3e32f11851961f15c4ec4ead675fe97d2ef9986daaa9b6aa46db0d622176a0ac6c60ac,0xcead6741713ec6cdbec6edbed16173e7e17398abb4eb0e5cb92ecbb317cd3bcde6f3435dafbfab97061b0d86f9bcdc5e559d3aaca15c2b64d3e5f9ebd7f9a21,0xb469bde7990c8643cc8643cf3cf1818183c6060f131313131358fed3ac5718d828a28a29d62d66b7ed39acd66b35a2b1ab55aad3aad56ab2362fda2962ac53a2,0x71882cb8001008040220a08b4082da000f2f2f2f2f9be6f9be6f2f2f2f2f2f2606060e981831bcbcbcb1bc99d9c38d09da3468d1a3468d1a3468d1a3468d1a34,0x1f863fb1fd235249249070707078c63107070707521b7a952a54a952a5483a952a54a98a98c600f1883838383baad6a54a9531525d34174d2c161105844221108,0x1fddfeff7f69e79e8a5de78a142850a1428f14298c630f61e79e78a142850a14924900e49249247a492f942852f9475aaaa25727fe2789dff84104f87f7c3e1f0,0xe22d76beacccf096cef0c3c30f0babbc01e3f76db756dd5d5d5fbf67b3c62f67c5f01a875efef0bfdfecf7fc55262ff55feabfb51fbdd5d35676acf6769ac358,0x2d486ffbfdfeda09e2eb0d34d78dad376b9e9c622b7bbc6348678ad74e9974e2b7d735cef9fc5da174a150ab9a171549842d485a90b77766186643bc3586a417,0x5cee7c45eed3f34eba1c3d6c4778775b016509815f80dfaeff76dbfbb6eae80b7e23709bf04efdf09ca05c0140ad2f87dfc605f1f8c27578eaf1d523f78fc78,0xb4f9161e766450a0f23908f2118ddf97211d97b2f07e57e1d51d51d51c0793bf93bf93c9e4c73f066fd88adeef181d93c9d4e7a9cf548fce703738e73b9f26e7,0x3c51dc5e2f163b7945151a2a345468aec7dbd1224345a2d141582bd3613b69e5ca337b0e4f2f956ba74cba795594ed3b32fcf95834f4b4da6d3d72f269eb69eb,0x1ddbb76edd4fbb76eddb83b8cb4cb4c692cd352b496a7a7a7a730c31addbb76e6b772fcc75475473141ac81ac81a0d068e943cb94728cdec390341baf8baf8ac5,0xcaf7af4799e65b0ec21393ef13789bc9f7ef8a5dedfbf7efdfbf7d4ea68d1a591a34b53d3d3d3d3d3d3cb4f4e1084c4b04296a7a7a7a7dc8f76eddbb74bbb76e,0xefdfbf7efdfbf7efdfbf7efa9d4ea753a9d4de26edb4efb679e79e783120c483060c18c5e0c1a913d486a435217aa6a5e0c1bd23e9175df48faf4efaf5ebd7a,0x70399cce673399ccf133c183060c183060c4f535353535353535352183060c1837af5e9df5ebd7af5e9df5ebd1e779de7799e77996c3b0edbc9f7efdfbf793ef,0x182cac563131313179e78c5e78929d928a28a28a28a27a279e79eb76edd8dbb6636eddbb76eddbb6f5bb72766cde031c183060c183060c18303d83060c183060,0x17442850a142840505a608543fc5146af0510145169a57101452c55ae9d32e98ab85c50485a1605a50b42e2376e2bd8ddec6ef6822b158ada4ad3e58a0b9f05cf,0x7e6357f9f9a410851010851196cb65b2d96cb3dbdbdbdd27b7b8cddedededededededefe5efd01f47a3d1e8850a1428515bc2850a142850a14284e80ba1d0e8,0x42193a421094949494d04742850a1425a142850a14285029a142850a01a1251c993264c9964c993264c993264c993264c993264c99326961d2c3f9f9f9f9f9f9,0x1a8ea8ea8eb1138fe754acea28d5e0a28871be99be99bb675d3b1e9a3f8163ba7d3e9f4e29e8d9e8db146b2b656391a8d4683fcdd3c6a34652525252525252521,0x3d3a74e9d3a74e9d0ffa74e8b2dd7565cb2cb29f9f9fca7e7fd3a74e8f9d7cf9f3e7cf9f3e95f3e3f7cf9f3e7cf9f3ee8f9f3e7cfa3d77d161729d1d01729d0e,0xc676c676c667f199f9fba7e7ed71a7fd3a74]) (by decide +kernel))
  have e7:28 = hO.length:=by decide +kernel
  have f8:=S cH (nx:=q0) q7 e7 rfl
  have q8:L bS 8 hR:=(f8 hR (Y qW 269 512 [0x9fbae9fa040810204082540811baea33f9653f4081020e2ef1e3c78f1978f1e3c78f1e3c5071e3c78f186df8db6da7eeb528bba7e8102040eb4eb5c78f1e2d71,0x1952a54a9511bca948dd751d90fbc42f64a952a50f7478f1e3c7c3ae3c78f1e3c78f1e3c78f1e3c7d8df3c4514654518f2a54a8f2828a28a288f1e3c78f1e8dd,0x174f9f3e7cfc4ae7cf9f3e7cf9f3e7cf9f3e7cf9f3e7cf9f3e1c21ace08650d67475cb972e5d1d71810fdfbe79f7ef9f51fa1fa7cfda7ed3e7cfa376c75db254a,0x1ad6b5a9c3870e1cacd9b366cd46ece75d9cb972e5cb972e8a5d72e461084210ce08672e5cb972e5df5dfbf7efdfb13bfdfbf7efdfbf7eaefbf7efdfbf7e87e9f,0xb51abb5555554d54c6c6c6c68dd751b1b1b1b19c74e1c3870e1c38718ce1c3870e456e726bb366cd9b366cd9b366cd9b366cd9b366cd9bc6d6ac6c6c756363,0x6b59c5eb5bf7efdfbf7efd6fdf975e2578dde337ac5af5ad6b7efdfbf543af555555556aaaaaaaaaaaafd555555517bd534bbad3b36bb56db6df6afdfbf7e317,0x1ab264c993264caac994bef13bc7af1dbd6b5ab264c996b975ebd7af5d75ebd7af5ebd7af5ebd7af5eb45145d45172bf3c8ec99328ec828a28a28ebd7af5ebd75,0x172e5c85c8128000000116bd40000000000000000000000000000000011842174210af0d63c68d1a3468f1aeab572e7cf1cb9f1ca2e42e4002d02d00002b5acb5,0x1104104122f7104104104104104104104104104104ad6b2d6b1a3468d1a3468d2d63468c108435ad435ad63468d19cc3eee5cb972e6ae5cb972e5cb97319cb9,0x130cb4c905c26196996986186186186193bbc56ef48af21bbc48912244891291dc91208421782178912244891245145d4514514654518e489128e49d6f3c121b7,0x1d210c9af28435d31c50a1428547147c21328cc993264cc76e64c993264c993228c993264c84cf865109933e19f0c993262330c30c3233730c30c30c30c30c30c,0x15ebd7afb57af5f6af5ebd7afaaf5ebd7af5ebd7af5ebd7af5ebd7af5ebd7af5e8d1e9468f48a142850a142a4971428210864b74610e908748a1428506610d6a1,0x42056e5cb972e5c8f72e5c8f72e5cb95b972906906bfbad6a1ad6b5b972e5cb310bd9b366cf967cb366cf9651a566cd9ad9b366cd9b366cdcb366cd9b21b2be5,0x17af5ebd8f5debd7af5ebd7af44bd7af5ebd7af42f6d0e1c3da1c3870ee870e1c3878ddc3870e1c3870e1c3870e1c3870e1c3870e1e95276952a48e956b596b5,0x19e13e196954752a551c8dd1ceba384898e244898e24489122448912244c9ee244d20ce952a410c96e8c211c1a4384891224489f1ef8f5ebdf1ea349ebd7aebd,0x35ac771c7985e29793de497965965acb5ad6a6e237366cd9b366cd9b94d9ba9b366cd9b366cdc8ee6e7cb3e7cf9f3e7cf9f3e7cfacf9f3e7cf9f3e7cf9f3e7cf,0x32cb2cb5ad65]) (by decide +kernel))
  have e8:13 = hR.length:=by decide +kernel
  have f9:=S cH (nx:=ra) q8 e8 rfl
  have q9:L bS 9 ol:=(f9 ol (U 512 56 [0x4b2592c964a43928944a25129124a25128944a25128944b25128944a2522894004340000000000111000000000000000000000000000000000000000000000,0x90440b125919612c964b2592c964b4652c968e43e2f152c44e2c58]) (by decide +kernel))
  exact X jZ q9 (by decide +kernel)

def raw:Nat:=14758164083684442282
def wit:Circuit:=⟨[⟨.or,[4,3]⟩,⟨.and,[5,2]⟩,⟨.and,[6,1]⟩,⟨.or,[5,2]⟩,⟨.not,[6]⟩,⟨.or,[10,9]⟩,⟨.or,[7,3]⟩,⟨.not,[12]⟩,⟨.or,[4,0]⟩,⟨.and,[14,11]⟩,⟨.or,[13,8]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (ls raw) 12 :=
  ⟨wit,legal,by decide,gg legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ls raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dv (T:=raw) (Tp:=bS) (V:=12) (p0:=1) (p1:=17) (p2:=21) (p3:=29)
    (by decide +kernel) (by decide +kernel) jZ qU h hlt
end PEqualNP.Outside.V_meta_128826__k12

theorem PEqualNP.Outside.V_meta_128826__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758164083684442282 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758164083684442282 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128826__k12.upper, PEqualNP.Outside.V_meta_128826__k12.lower⟩
