import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129080__k12
open PEqualNP.CircuitLowerBounds
abbrev aI:=BitVec 64
abbrev aS:=Fin 64
def zero:aI:=0
def df:aI:=BitVec.allOnes 64
def fA (a:aI):aI := ~~~a
def bx (d:Nat) (a b:aI):aI :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aH (a:aI):Prop:=a ≠ zero ∧ a ≠ df
def aJ (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dk (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aK {u d} (h:aJ u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eX {u d} (h:aJ u d) (a b:aI):bx d a b = bx (dk d) b a:=by
  rcases aK h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bx,dk,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gx {u d} (h:aJ u d):aJ u (dk d) ∧ dk (dk d) = d:=by
  rcases aK h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aA:aI):Nat → Finset aI → Prop
  | 0,S=>S = {aA} ∧ aH aA
  | k + 1,S => ∃ (U:Finset aI) (a b:aI) (d:Nat),aJ u d ∧ S = insert a (insert b U) ∧
      aH a ∧ aH b ∧ a ≠ b ∧
      bx d a b ∉ insert a (insert b U) ∧ Live u aA k (insert (bx d a b) U)
theorem Live.stop {u} {aA:aI} (hp:aH aA):Live u aA 0 {aA}:=⟨rfl,hp⟩
theorem Live.binary {u} {aA:aI} {k:Nat} {U:Finset aI} {a b:aI} {d:Nat} (hd:aJ u d)
    (ha:aH a) (hb:aH b) (hab:a ≠ b)
    (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u aA k (insert (bx d a b) U)) :
    Live u aA (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aA:aI} {be : ∀ (k:Nat) (S:Finset aI),Live u aA k S → Prop}
    (stop : ∀ (hp:aH aA),be 0 {aA} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aI} {a b:aI} {d:Nat} (hd:aJ u d)
      (ha:aH a) (hb:aH b) (hab:a ≠ b)
      (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u aA k (insert (bx d a b) U)),
      be k (insert (bx d a b) U) tail →
      be (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aI} (h:Live u aA k S):be k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dt {u aA k S} (h:Live u aA k S) : ∀ a ∈ S,aH a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gC {u aA k S} (h:Live u aA k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bx d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aS) (a:aI):Bool:=a.getLsbD i.val
private lemma aZ (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bn (i):bit i df = true:=by simp only [bit,df,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma co (i) (a:aI):bit i (fA a) = !(bit i a):=by simp only [bit,fA,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aI):bit i (bx d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bx
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aI} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cr (u:Bool) (a:aI):aI:=if u && bit 0 a then fA a else a
theorem gJ (a:aI):cr false a = a:=rfl
theorem i5 (a:aI):bit 0 (cr true a) = false:=by
  cases h:bit 0 a <;> simp only [cr,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,co,Bool.not_true]
theorem fO {u} {a:aI} (h:bit 0 a = false):cr u a = a:=by simp only [cr,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem ii (a:aI):fA (fA a) = a:=by simp only [fA,BitVec.not_not]
theorem gm (a:aI):cr true (fA a) = cr true a:=by
  cases h:bit 0 a <;> simp only [cr,co,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,ii]
theorem fQ {a:aI} (h:aH (fA a)):aH a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fR {u} {a:aI} (h:aH (cr u a)):aH a:=by
  unfold cr at h
  split at h
  · exact fQ h
  · exact h
def bT (d:Bool) (a b:aI):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aI):bit i (bT d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bT,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bT,bit,ite_true,BitVec.getLsbD_or]]
theorem gK (d:Bool) (a b:aI) :
    ∃ e,e < 4 ∧ cr true (bT d a b) = bx e (cr true a) (cr true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cr,bQ,ha,hb,bX,co,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aI) (g:Gate):aI :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bT false) df
  | .or=>xs.foldr (bT true) zero
  | .not=>fA (xs.headD zero)
  | _=>zero
def bM:List Gate → List aI → List aI
  | [],w=>w
  | g :: gs,w=>bM gs (w ++ [gv w g])
def aR (w:List aI) (v:aI):Prop:=v ∈ w ∨ ¬aH v
def cH (u:Bool) (w:List aI) (v:aI):Prop:=aR w (cr u v)
private lemma eY (a:aI) :
    bx 0 a df = a ∧ bx 1 a zero = a ∧
    bx 0 a zero = zero ∧ bx 1 a df = df ∧
    bx 0 a a = a ∧ bx 1 a a = a ∧ bx 2 a a = zero ∧ bx 3 a a = zero ∧ bx 2 a zero = a ∧
    bx 3 zero a = a ∧ bx 2 zero a = zero ∧ bx 3 a zero = zero ∧ bx 0 zero a = zero ∧ bx 1 zero a = a ∧
    bx 0 df a = a ∧ bx 1 df a = df:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bX,aZ,bn,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma ig:fA zero = df ∧ fA df = zero:=by decide
private lemma cM {w:List aI} {a:aI} (h:aR w a) :
    a = zero ∨ a = df ∨ a ∈ w ∧ aH a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = df
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cG (u:Bool) (w:List aI) (z:aI):Prop :=
  ∃ d a b,aJ u d ∧ a ∈ w ∧ b ∈ w ∧ aH a ∧ aH b ∧ a ≠ b ∧ z = bx d a b
private lemma fX {u w a b} (d:Nat) (hd:aJ u d) (ha:aR w a) (hb:aR w b)
    (no:u = true → a ≠ df ∧ b ≠ df) :
    aR w (bx d a b) ∨ cG u w (bx d a b):=by
  have rz:aR w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aR w df:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eY a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eY b
  by_cases he:a = b
  · subst b
    left
    rcases aK hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cM ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cM hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dD (a:aI):cr true a ≠ df:=by
  intro h
  have:=i5 a
  rw [h,bn] at this
  exact Bool.noConfusion this
theorem em {u w a b} (d:Bool) (ha:cH u w a) (hb:cH u w b) :
    cH u w (bT d a b) ∨ cG u w (cr u (bT d a b)):=by
  cases u
  · have e:bT d a b = bx (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fX (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cH
    simp only [gJ] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gK d a b
    unfold cH
    rw [eq]
    exact fX e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dD a,dD b⟩)
theorem bU {u w} {v:aI} (h:v = zero ∨ v = df):cH u w v:=by
  refine Or.inr fun hp => ?_
  have:=fR hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cX {u} (w:List aI) (i:Nat):cH u (w.map (cr u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bU (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem il {w a} (h:cH true w a):cH true w (fA a):=by
  unfold cH
  rwa [gm]
def aT (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gV (u:Bool) (w:List aI) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aT g = false) :
    cH u (w.map (cr u)) (gv w g) ∨ (aT g = false ∧ cG u (w.map (cr u)) (cr u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cH u (w.map (cr u)) ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else df)) ∨
      cG u (w.map (cr u)) (cr u ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else df))):=by
    have unit (v:aI):bT d v (if d then zero else df) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bn,Bool.and_true];simp only [ite_true,bQ,aZ,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bU (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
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
          exact em d (cX w i) (cX w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bU (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,ig]))
    | cons i l=>exact il (cX w i)
private lemma en {u aA} {w:List aI} {z:aI} {k S c} (h:Live u aA k S)
    (hz:aR w z ∨ (c = 1 ∧ cG u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aA k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dt h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bx d a b)
        have ht:Live u aA k (insert (bx d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma iq {u aA} (gs:List Gate) (w:List aI)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aT g = false)
    (hp:aH aA) (hout:aA ∈ (bM gs w).map (cr u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aT g) ∧ Live u aA k S ∧ ∀ a ∈ S,a ∈ w.map (cr u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aA},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gV u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aR (w.map (cr u)) (cr u (gv w g)) ∨
        ((if aT g then 0 else 1) = 1 ∧ cG u (w.map (cr u)) (cr u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=en ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aT g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gQ (i) (w:List aI) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aZ _).symm
  | some a=>rfl
private lemma i9 (i) (g:Gate) (w:List aI)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gQ]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bn _
    | cons a l ih =>
      change bit i (bT false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aZ _
    | cons a l ih =>
      change bit i (bT true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fA zero) = !false
      rw [co,aZ]
    | cons a l=>exact co _ _
private lemma eC (gs:List Gate) (i) (w:List aI)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bM gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bM gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,i9 i g w (hg g (List.mem_cons_self ..))]
abbrev aq (R:Type):=R → Bool
def eW {R} (a:aq R):aq R:=fun r => !(a r)
def aE {R} (isOr:Bool) (a b:aq R):aq R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dj {R} (d:Nat) (a b:aq R):aq R :=
  if d = 0 then aE false a b else if d = 1 then aE true a b else
    if d = 2 then aE false a (eW b) else aE false (eW a) b
def ah {R} (a:aq R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bL {R} (a:aq R):Nat:=by
  classical exact if ah a then 1 else 0
noncomputable def dK {R} (xs:List (aq R)):Nat:=(xs.map bL).sum
def A {R} (u:Bool) (i8:List (aq R)) (v:aq R):Prop :=
  v ∈ i8 ∨ ah v ∨ (u = true ∧ eW v ∈ i8)
def d1 {R} (u:Bool) (i8 xs:List (aq R)) := ∀ a ∈ xs,A u i8 a
def Reach {R} (u:Bool) (ac:List (aq R)):Nat → List (aq R) → Prop
  | 0,b=>b = ac
  | p + 1,c => ∃ (op:Bool) (O:List (aq R)) (a b:aq R),Reach u ac p O ∧ A u O a ∧
      A u O b ∧ c = aE op a b :: O
theorem Reach.start {R u} {ac:List (aq R)}:Reach u ac 0 ac:=rfl
theorem Reach.two {R u} {ac:List (aq R)} {p O a b} (op:Bool) (h:Reach u ac p O)
    (ha:A u O a) (hb:A u O b):Reach u ac (p + 1) (aE op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ac:List (aq R)} {be : ∀ p O,Reach u ac p O → Prop}
    (start:be 0 ac Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ac p O) (ha:A u O a)
      (hb:A u O b),be p O h →
      be (p + 1) (aE op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ac p O):be p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aG {α:Type} (nn:Bool) (x:α) (xs:List α):=if nn then x :: xs else xs
def Run {R} (u:Bool) (bu:aq R):Nat → List (aq R) → Prop
  | 0,zs=>List.Perm [bu] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aq R) (ad:List (aq R)),aJ u op ∧ (a :: b :: ad).Perm zs ∧
      Run u bu s (dj op a b :: aG ka a (aG kb b ad))
theorem Run.stop {R u} {bu:aq R}:Run u bu 0 [bu]:=List.Perm.refl _
theorem Run.perm {R u} {bu:aq R} {s:Nat} {xs zs:List (aq R)} (p:xs.Perm zs)
    (h:Run u bu s xs):Run u bu s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ad,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ad,hd,q.trans p,h⟩
theorem Run.two {R u} {bu:aq R} {s:Nat} {a b:aq R} {ad:List (aq R)} (op:Nat) (hd:aJ u op) (ka kb:Bool)
    (h:Run u bu s (dj op a b :: aG ka a (aG kb b ad))):Run u bu (s + 1) (a :: b :: ad) :=
  ⟨op,ka,kb,a,b,ad,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bu:aq R} {be : ∀ s ws,Run u bu s ws → Prop}
    (stop:be 0 [bu] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bu s xs),be s xs h → be s zs (Run.perm p h))
    (two : ∀ {s a b ad} (op:Nat) (hd:aJ u op) (ka kb:Bool) (h:Run u bu s (dj op a b :: aG ka a (aG kb b ad))),
      be s _ h → be (s + 1) (a :: b :: ad) (Run.two op hd ka kb h))
    {s ws} (h:Run u bu s ws):be s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ad,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cj {R} (a:aq R) (xs):dK (a :: xs) = bL a + dK xs:=by simp only [dK,List.map_cons,List.sum_cons]
theorem ec {R} (a:aq R) (xs) (k:Bool):dK xs ≤ dK (aG k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bN {R} {a:aq R} (h:ah a):ah (eW a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ch {R} (a:aq R):eW (eW a) = a:=by funext r;simp only [eW,Bool.not_not]
theorem eZ {R} (a:aq R):bL (eW a) = bL a:=by
  have:ah (eW a) ↔ ah a:=⟨fun h=>ch a ▸ bN h,bN⟩
  by_cases h:ah a
  · simp only [bL,h,this.mpr h,ite_true]
  · simp only [bL,h,show ¬ah (eW a) from fun x=>h (this.mp x),ite_false]
theorem bw {R u} {O:List (aq R)} {a} (hu:u = true) (h:A u O a):A u O (eW a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ch a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bN h))
  · exact Or.inl h
theorem d4 {R} {a b:aq R} (op) (h:ah a) (g:ah b):ah (aE op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem d5 {R u} (op) {a b:aq R} {O}
    (h:ah a ∨ ah b) (ha:A u O a) (hb:A u O b):A u O (aE op a b):=by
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
theorem bj {R u} {O v} (w:aq R) (h:A u O v):A u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fC {R u} (ac:List (aq R)) {p O a b} (op) (hp:Reach u ac p O)
    (ha:A u O a) (hb:A u O b) :
    ∃ q ap,Reach u ac q ap ∧ A u ap (aE op a b) ∧
      (∀ v,A u O v → A u ap v) ∧ q + bL a + bL b ≤ p + 1 + bL (aE op a b):=by
  classical
  by_cases c:ah a ∨ ah b
  · refine ⟨p,O,hp,d5 op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ah a <;> by_cases cb:ah b
    · simp only [bL,ca,cb,d4 op ca cb,ite_true];omega
    · simp only [bL,ca,cb,ite_true,ite_false];omega
    · simp only [bL,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ah a:=fun h=>c (Or.inl h)
    have cb : ¬ah b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bj _ h,?_⟩
    simp only [bL,ca,cb,ite_false];omega
theorem dQ {R u} {O:List (aq R)} {d a b} (hd:aJ u d) (ha:A u O a) (hb:A u O b) :
    ∃ op x y,dj d a b = aE op x y ∧ A u O x ∧ A u O y ∧ bL x = bL a ∧ bL y = bL b:=by
  rcases aK hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eW b,rfl,ha,bw hu hb,rfl,eZ b⟩
  · exact ⟨false,eW a,b,rfl,bw hu ha,hb,eZ a,rfl⟩
theorem e9 {R u} (ac:List (aq R)) {p O a b} (d) (hd:aJ u d) (hp:Reach u ac p O)
    (ha:A u O a) (hb:A u O b) :
    ∃ q ap,Reach u ac q ap ∧ A u ap (dj d a b) ∧
      (∀ v,A u O v → A u ap v) ∧ q + bL a + bL b ≤ p + 1 + bL (dj d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dQ hd ha hb
  rw [e,← cx,← cy]
  exact fC ac op hp hx hy
theorem c6 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aG k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dr {R u} {bu:aq R} (nc : ¬ah bu) {s ws}
    (h:Run u bu s ws) (ac:List (aq R)) {p O}
    (hp:Reach u ac p O) (hs:d1 u O ws) :
    ∃ q ap,Reach u ac q ap ∧ A u ap bu ∧ q + dK ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dK,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bL,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gW:d1 u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gW
    exact ⟨q,W,hW,hv,by simpa only [dK,← (eq.map bL).sum_eq] using hl⟩
  | @two s a b ad op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=e9 ac op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:d1 u T (dj op a b :: aG ka a (aG kb b ad)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c6 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c6 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dI:=ec a (aG kb b ad) ka
    have hlen' := ec b ad kb
    rw [cj] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cj,cj]
    omega
def ab (a:aI):aq aS:=fun r=>bit r a
def bK (f:aq aS):aI:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bh (f:aq aS) (r:aS):bit r (bK f) = f r:=by
  simp only [bit,bK,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cg (v:aI):bK (ab v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bh (ab v) ⟨j,hj⟩
theorem d7 (f:aq aS):ab (bK f) = f:=by funext r;exact bh f r
theorem i6 (a:aI):ab (fA a) = eW (ab a):=by funext r;exact co _ _
theorem gn (d:Nat) (a b:aI):ab (bx d a b) = dj d (ab a) (ab b):=by
  funext r;simp only [ab,bX,dj];split_ifs <;> rfl
theorem fd {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aG d a l).map f = aG d (f a) (l.map f):=by cases d <;> rfl
theorem cD {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aG k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cY (k:Bool) (a:aI) (l:List aI) :
    (aG k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bY (a b:aI) (U:Finset aI) :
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
theorem fb {u} {T:aI} {k S} (h:Live u T k S) (v:List aI)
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
    let mid:=aG kb b ad
    let tail:=aG ka a mid
    have er:ad.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ad:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ad:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ad.Nodup:=Finset.nodup_toList _
    have bm:=cD kb b ad hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aG];rw [h];exact ar
      · dsimp only [mid,aG];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cD ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aG ka a (aG kb b ad)).toFinset = U
      rw [cY,cY,er]
      exact bY a b U
    have hf:bx d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bx d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bx d a b :: aG ka a (aG kb b ad)).map ab) at progress
    rw [List.map_cons,fd,fd,gn] at progress
    have perm:(a :: b :: ad).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gM (f:aq aS):bK (eW f) = fA (bK f):=by
  rw [← cg (fA (bK f)),i6,d7]
theorem fw (d:Bool) (f g:aq aS):bK (aE d f g) = bT d (bK f) (bK g):=by
  apply aX;intro r;rw [bh,bQ,bh,bh];cases d <;> rfl
theorem cd {u} {O:List (aq aS)} {a} (h:A u O a) :
    cH u ((O.map bK).map (cr u)) (bK a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bU
    cases b
    · exact Or.inl (aX fun i=>(bh _ i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(bh _ i).trans (bn i).symm)
  · have:=gM a
    refine Or.inl ?_
    rw [← gm,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dZ {u} {ac:List (aq aS)} {p O}
    (h:Reach u ac p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bK).map (cr u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ac.map bK).map (cr u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fw] at sub
    have rep:=em d (cd ha) (cd hb)
    obtain ⟨k',S',hk,run',sub'⟩:=en (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aV (a:aI):Bool := !(bit 0 a)
theorem gl {u} {w:List aI} (h:w.all aV = true):w.map (cr u) = w:=by
  have e:w.map (cr u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fO (by have hw:=List.all_eq_true.mp h a ha;simp only [aV,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fS {u} {ac:List aI} {p O T} (hp:aH T) (nT:aV T = true) (nR:ac.all aV = true)
    (h:Reach u (ac.map ab) p O) (hit:A u O (ab T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ac:=by
  have hm:=cd hit
  rw [cg] at hm
  unfold cH at hm
  rw [fO (by simp only [aV,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dZ h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ac.map ab).map bK = ac:=by simp only [List.map_map,Function.comp_def,cg,List.map_id']
  rw [e,gl nR] at hs
  exact hs
theorem bI {u T k S} (h:Live u T k S) {r s:aS}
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
theorem dd {u T k S} (h:Live u T k S) (ac:List aI) (a:aI)
    (sub : ∀ v ∈ S,v ∈ ac) (r s:aS) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ac,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bI h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cJ {u T k S} (h:Live u T k S) (none:u = false) {r s:aS}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bX] at hp hn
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
def ji (u:Bool) (ac:List aI) (T:aI) (L:Nat):Prop :=
  ∀ p O,Reach u (ac.map ab) p O → A u O (ab T) → L ≤ p
def ae (u:Bool) (T:aI) (cap:Nat) (S:Finset aI):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dg (T:aI) (ac:List aI) (a:aI):Prop :=
  ∃ r s:aS,bit r T ≠ bit s T ∧ ∀ v ∈ ac,v ≠ a → bit r v = bit s v
theorem dl {u ac T L} (hp:aH T) (nT:aV T = true) (nR:ac.all aV = true)
    (essential : ∀ a ∈ ac,dg T ac a)
    (noRun:ae u T L ac.toFinset):ji u ac T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fS hp nT nR h ha
  have he:ac.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dd run ac a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bS {v:aI} (hv:aH v) : ¬ah (ab v):=by
  rintro ⟨b,h⟩
  have hr:cH false [] v:=by
    apply bU
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bn i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aI:=BitVec.ofNat 64 a
def bz:Nat:=18446744073709551615
def eS (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fW (w p:Nat):eS w p = w.testBit p:=by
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
theorem au (r:aS) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aB (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bA (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cA (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem i4 {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cc (w p:Nat):eT w (Nat.pow 2 p) = w.testBit p:=by
  unfold eT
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
    rw [i4 hnz];rfl
theorem gO (o a b:Nat):W (nb o a b) = bx o (W a) (W b):=by
  apply aX;intro r;rw [bX,au,au,au]
  by_cases h0:o = 0
  · subst h0;exact aB a b _
  by_cases h1:o = 1
  · subst h1;exact bA a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cA,aB];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [i4 h0,i4 h1,i4 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cA,aB];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gR (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aJ u e ∧ ∀ a b,bx o a b = bx e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bx,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem kn:W bz = df:=by
  apply aX;intro r;rw [au,bn];revert r;decide +kernel
theorem jj {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bf (R:List Nat):List aI:=R.map fun i=>W (xN i)
def gr (u:Bool) (R:List Nat) (T L:Nat):Prop:=ji u (bf R) (W T) L
def bk (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev k3 (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aV (W T) = true ∧ (bf R).Nodup ∧ (bf R).all aV = true ∧
  (∀ a ∈ bf R,dg (W T) (bf R) a) ∧ aH (W T)
theorem bP {T R E} (h:bk T R E = true):k3 T R:=by
  simp only [bk,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bf R,dg (W T) (bf R) a:=by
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
theorem k7 {u T R E K} (hB:bk T R E = true) (h:ae u (W T) K (bf R).toFinset) :
    gr u R T (K + 1):=by
  have b:=bP hB
  exact dl b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem et : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def ba (ws:List aI) (a b:aI) (d:Nat) (ka kb:Bool):List aI :=
  bx d a b :: aG ka a (aG kb b ((ws.erase a).erase b))
theorem d9 {l:List aI} (h:l.Nodup) (a:aI):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gw {u} {T:aI} {cap:Nat} {ws:List aI} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aJ u d → ∀ ka kb,a ≠ b → bx d a b ∉ ws →
      aH (bx d a b) → (ba ws a b d ka kb).length ≤ cap →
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
    have hz:=dt tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ad:=(ws.erase a).erase b
    have er:ad.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ad = (ws.erase a).erase b by rfl,d9 (hn.erase _) b,d9 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aG ka a (aG kb b ad)).toFinset = U:=by
      rw [cY,cY,er,he,her]
      exact bY a b U
    have rn:ad.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ad:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ad:=(hn.erase a).not_mem_erase
    have nk:=cD kb b ad rn br
    have ax:a ∉ aG kb b ad:=by cases hkb:kb;exact ar;simp only [aG,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(ba ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cD ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(ba ws a b d ka kb).toFinset = insert (bx d a b) U:=by
      change (bx d a b :: aG ka a (aG kb b ad)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gC tail
    have len:(ba ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eO (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bC (ad:List Nat) (a b z:Nat) (ka kb:Bool):List aI:=W z :: aG ka (W a) (aG kb (W b) (ad.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bd (ad:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ad else ad) else bif kb then b :: ad else ad)
theorem dS (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bd ad a b z ka kb).map W).toFinset = (bC ad a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bd,bC,aG,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fG (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bd ad a b z ka kb).length = (bC ad a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bd,bC,aG,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fH {ad:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bd ad a b z ka kb) :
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
    rw [dS,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fG]
def mC:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>mC xs n
theorem eN : ∀ {l:List α} {n:Nat} {x:α},mC l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eN h)
def ko:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && ko (y :: l)
theorem gP {l:List Nat} (h:ko l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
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
theorem gt {l:List Nat} (h:ko l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gP h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>jj (h2 x hx) (h2 y hy) e⟩
def dh (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ae u (W T) k (s.map W).toFinset
theorem fB (u T k):dh u T k []:=fun _ h=>by cases h
private lemma bi {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ df) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bz || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bz || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact kn))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aj {u R T E K W'} (hB:bk T R E = true) (hI:dh u T K W')
    (h:W'.contains (R.map xN) = true):gr u R T (K + 1):=by
  apply k7 hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bf,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:aq R):aq S:=fun r=>a (rows r)
theorem d8 {R S:Type} (rows:S → R) (k:Bool) (a:aq R) (ws) :
    (aG k a ws).map (X rows) = aG k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cN {R S:Type} (rows:S → R) (d) (a b:aq R) :
    X rows (dj d a b) = dj d (X rows a) (X rows b):=by unfold dj;split_ifs <;> rfl
theorem eP {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws) :
    Run u (X rows bu) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d8,cN] at ih ⊢;exact Run.two op hd ka kb ih
theorem dL {R S:Type} {u} (rows:S → R) {bu s ws} (h:Run u bu s ws)
    (nc : ¬ah (X rows bu)) {ac:List (aq S)} {p O L}
    (hp:Reach u ac p O) (hs:d1 u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ac q bs → A u bs (X rows bu) → L ≤ q) :
    L + dK (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dr nc (eP rows h) ac hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ag:=Nat × Nat × List Nat × Bool
def cB (u:Bool) (R:List Nat) (T:Nat) (s:ag):Prop :=
  (∃ (f:aS → aS) (ac:List aI),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bf R,A u (ac.map ab) (X f (ab a))) ∧
    ¬ah (X f (ab (W T))) ∧
    ∀ p O,Reach u (ac.map ab) p O → A u O (X f (ab (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fu (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fu d l)
def fI (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fI u (bif eO u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fa (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aS → aS) (v:Nat):aq aS:=X f (ab (W v))
def PS (u:Bool) (f:aS → aS) (O:List (aq aS)) (P:List Nat):Prop := ∀ v ∈ P,A u O (RF f v)
theorem cw (f:aS → aS) (v:Nat) (r:aS):RF f v r = v.testBit (f r).val:=au _ _
theorem dN {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [au] at h;rw [cw,cw]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eQ {f:aS → aS}:RF f 0 = fun _=>false:=by funext r;rw [cw];exact Nat.zero_testBit _
theorem im {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fV {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eW (RF f m):=by
  funext r;have h:=dom r;rw [au] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cw,cw]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gT {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bL (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ah (RF f v):=by
      rw [← dN dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eQ];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,im dom];exact ⟨true,rfl⟩
    simp only [bL,c,↓reduceIte];exact Nat.le_refl 1
theorem k4 {u} {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):A u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dN dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eQ];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,im dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fV dom] at e
    have e' := bw hu e;rwa [ch] at e'
theorem ij {u} {f:aS → aS} {ac O p P} (o a b:Nat) (ho:eO u o = true) (hr:Reach u ac p O) (hP:PS u f O P)
    (ha:A u O (RF f a)) (hb:A u O (RF f b)) :
    ∃ ap,Reach u ac (p + 1) ap ∧ PS u f ap P ∧ A u ap (RF f (nb o a b)) ∧ ∀ v,A u O v → A u ap v:=by
  obtain ⟨e,he,heq⟩:=gR u o ho
  have hn:RF f (nb o a b) = dj e (RF f a) (RF f b):=by unfold RF;rw [gO,heq,gn,cN]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dQ (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bj _ (hP v hv),?_,fun v hv=>bj _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fY {u} {f:aS → aS} {O P} (hP:PS u f O P) (i:Nat):A u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eQ⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gD {u} {f:aS → aS} {ac} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ac p O)
    (hP:PS u f O P) : ∃ ap,Reach u ac (p + cs.length) ap ∧ PS u f ap (fI u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ap,Reach u ac (p + 1) ap ∧ PS u f ap (bif eO u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eO u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bj _ (hP v hv)⟩
      · obtain ⟨ap,h1,h2,h3,_⟩:=ij c.1 _ _ ho hr hP (fY hP c.2.1) (fY hP c.2.2)
        refine ⟨ap,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ap,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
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
def ds (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eA (u:Bool) (k:Nat) (ad:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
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
theorem cP {u} {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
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
    rw [← dN dom v]
    unfold cC at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fV dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bw hn.1 got
      rwa [ch] at out
    · exact got
theorem cQ {u} {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),cp u d P l acc = some s0 →
      (∀ v ∈ l,A u O (RF f v)) ∧ acc + fu d l = s0
  | [],acc,s0,h=>by
    simp only [cp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fu,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cp at h;dsimp only at h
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fu d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cQ dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cP dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fu d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem jf {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fu d l ≤ dK (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cj];exact Nat.add_le_add (gT dom v) ih
theorem ea {f:aS → aS} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aq aS)) :
    ds d ka a + dK l ≤ dK (aG ka (RF f a) l):=by
  cases ka
  · simp only [ds,aG,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gT dom a) _
theorem f0 (f:aS → aS) (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bC ad a b z ka kb).map ab).map (X f) =
      RF f z :: aG ka (RF f a) (aG kb (RF f b) (ad.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bC,aG,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def ip (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aS → aS) (ac:List aI) (O:List (aq aS)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ah (X f (ab (W T))) ∧ Reach u (ac.map ab) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ac.map ab) p O → A u O (X f (ab (W T))) → c.2.1 ≤ p
theorem gu {u R T c k ad a b o ka kb} (hc:ip u R T c) (ho:eO u o = true)
    (nd:(bC ad a b (nb o a b) ka kb).Nodup)
    (h:eA u k ad a b (nb o a b) ka kb c = true) :
    ae u (W T) k (bC ad a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ac,O,dom,nc,hr,hP,lo⟩:=hc
  unfold eA at h
  cases hr0:cp u c.1 c.2.2.2 ad 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cQ dom hP ad 0 s0 hr0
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
        (fu c.1 ad + cn c.1 (nb o a b)) + (ds c.1 ka a + ds c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = ds c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = ds c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ac.map ab) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u O v → A u bank' v) ∧
        k + q < c.2.1 + ((fu c.1 ad + cn c.1 (nb o a b)) + (ds c.1 ka a + ds c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ap,n1,n2,n3,n4⟩:=ij o a b ho hr hP (cP dom hP ha') (cP dom hP hb')
        refine ⟨_,ap,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cP dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:d1 u bank' (((bC ad a b (nb o a b) ka kb).map ab).map (X f)):=by
      rw [f0]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aG kb (RF f b) (ad.map (RF f)),A u bank' v:=by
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
    have cT:=dL f (fb run _ nd rfl) nc r1 supp lo
    rw [f0,cj] at cT
    have m1:=ea dom ka a (aG kb (RF f b) (ad.map (RF f)))
    have m2:=ea dom kb b (ad.map (RF f))
    have m3:=jf dom ad
    have m4:=gT dom (nb o a b)
    omega
def aW (u:Bool) (Z:List ag) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fI u (fa s.1 s.2.2.1) c.2).map (cC u s.1))
theorem eB {u d} {f:aS → aS} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cC u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cC
  dsimp only
  split
  · rename_i hn
    rw [fV dom]
    simp only [Bool.and_eq_true] at hn
    exact bw hn.1 (hP x hx)
  · exact hP x hx
theorem ao {u R T} {Z:List ag} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cB u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aW u Z),ip u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ac,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ac.map ab) (fa (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dN dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=gD q.2 (Reach.start (u:=u) (ac:=ac.map ab)) ps
  exact ⟨f,ac,O,dom,nc,by simpa only [aW,Nat.zero_add] using b1,
    by simpa only [aW] using eB dom b2,lo⟩
def bt (f:aS → aS) (a:aI):=bK fun r=>bit (f r) a
theorem aY (f:aS → aS) (a:aI) (r:aS):bit r (bt f a) = bit (f r) a:=bh _ _
theorem fT (f:aS → aS) (d:Nat) (a b:aI):bt f (bx d a b) = bx d (bt f a) (bt f b):=by
  apply aX;intro r;simp only [aY,bX]
theorem fU (f:aS → aS) (onto:Function.Surjective f):Function.Injective (bt f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aY,aY,hr] at he
  exact he
theorem dp (f:aS → aS):bt f zero = zero ∧ bt f df = df:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aY f zero ⟨j,hj⟩).trans ((aZ _).trans (aZ ⟨j,hj⟩).symm)
  · exact (aY f df ⟨j,hj⟩).trans ((bn _).trans (bn ⟨j,hj⟩).symm)
theorem fc {u T k S} (h:Live u T k S) (f:aS → aS) (onto:Function.Surjective f) :
    Live u (bt f T) k (S.image (bt f)):=by
  have inj:=fU f onto
  obtain ⟨fz,fo⟩:=dp f
  have pp (v) (p:aH v):aH (bt f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bt f (bx d a b) ∉ (insert a (insert b U)).image (bt f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fT] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def it:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def iu:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def k5:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def de:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cl (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (k5 i)) (Nat.land v (it i) <<< de i)) (Nat.land v (iu i) >>> de i)
def gp (i:Nat) (r:aS):aS :=
  if (it i).testBit r.val then Fin.ofNat 64 (r.val + de i) else
    if (iu i).testBit r.val then Fin.ofNat 64 (r.val - de i) else r
def es (i:Nat) (r:aS):Prop :=
  ((k5 i).testBit r.val = true ∧ (gp i r).val = r.val ∧ (decide (de i ≤ r.val) && (it i).testBit (r.val - de i)) = false ∧ (iu i).testBit (de i + r.val) = false) ∨
  ((k5 i).testBit r.val = false ∧ de i ≤ r.val ∧ (gp i r).val = r.val - de i ∧ (it i).testBit (r.val - de i) = true ∧ (iu i).testBit (de i + r.val) = false) ∨
  ((k5 i).testBit r.val = false ∧ (gp i r).val = de i + r.val ∧ (decide (de i ≤ r.val) && (it i).testBit (r.val - de i)) = false ∧ (iu i).testBit (de i + r.val) = true)
theorem cR : ∀ (i:Fin 5) (r:aS),es i.val r ∧ gp i.val (gp i.val r) = r:=by
  unfold es;decide +kernel
theorem dO (i:Nat) (hi:i < 5) (v:Nat):W (cl i v) = bt (gp i) (W v):=by
  apply aX;intro r;rw [au,aY,au]
  have e:(cl i v).testBit r.val = (((v.testBit r.val && (k5 i).testBit r.val) ||
      (decide (de i ≤ r.val) && (v.testBit (r.val - de i) && (it i).testBit (r.val - de i)))) ||
      (v.testBit (de i + r.val) && (iu i).testBit (de i + r.val))):=by
    have s1:((Nat.land v (it i) <<< de i).testBit r.val) =
        (decide (de i ≤ r.val) && (Nat.land v (it i)).testBit (r.val - de i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (it i))
    have s2:((Nat.land v (iu i) >>> de i).testBit r.val) =
        (Nat.land v (iu i)).testBit (de i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (iu i))
    unfold cl;rw [bA,bA,s1,s2,aB,aB,aB]
  rw [e]
  rcases (cR ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gp i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (de i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gp i r).val = r.val - de i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gp i r).val = de i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (de i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bF (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cl i v) v
theorem el : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bF l a) = W (bF l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cl i a) = W (cl i b):=el l hl' h
    rw [dO i hi a,dO i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (gp i r)) e
    rw [aY,aY,(cR ⟨i,hi⟩ r).2] at e'
    exact e'
def fv (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bF l T) T
theorem fP {u T k} (l:List Nat) (hT:fv T l = true) (s:List Nat)
    (h:ae u (W T) k ((s.map (bF l)).map W).toFinset):ae u (W T) k (s.map W).toFinset:=by
  simp only [fv,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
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
      have onto:Function.Surjective (gp i):=fun r=>⟨gp i r,(cR ⟨i,hi⟩ r).2⟩
      have r2:=fc run (gp i) onto
      rw [← dO i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cl i)).map W).toFinset = (s.map W).toFinset.image (bt (gp i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dO i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev mF:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gN:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bD (q:mF):gN :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def k6 (T:Nat) (q:mF):Bool :=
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
theorem dP (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bZ {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bG (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dP b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dF {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem ex {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aB,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dG {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← ex hv]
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
theorem c7 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aU N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aU,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c7 N m x hx
    change x * (1 + aU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aU N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aU N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aU N m * x * 2 ^ N < 2 ^ N + aU N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aU N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aU N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aU N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c8 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact c8 N m x hx i' j (by omega) hj
def bq (bV bc:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eT w m then bV else 0) (Nat.mul (bq bV bc w ms) bc)
theorem fq (N w:Nat) : ∀ P:List Nat,
    bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bq,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fq N w ps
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
theorem fr (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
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
      have gW:i' * N + N + j - N = i' * N + j:=by omega
      rw [gW]
      exact fr N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def az (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eT w m then 1 else 0) (Nat.mul (az w ms) 2)
theorem cv (w:Nat) : ∀ Q:List Nat,az w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,az,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cv w qs
    simp only [List.map_cons,az,List.length_cons,Nat.pow_succ,cc]
    change ((bif w.testBit q then 1 else 0) ||| (az w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dE (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (az w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,az,bA,cc]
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
      exact dE w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dT {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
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
def dm:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dm fuel mid (xs.take mid)) (dm fuel (Nat.sub n mid) (xs.drop mid))
def bv (l:List α):Index α:=dm 16 l.length l
def cW:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>mC xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cW l i else cW r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cK {eU:Index α} {i:Nat} {x:α} (h:cW eU i = some x) :
    x ∈ Index.flatten eU:=by
  induction eU generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eN h
    | inr mid =>
      simp only [cW] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List mF × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List mF:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eD (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ad:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cW cuts i with
    | some c=>eA u k ad a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match mC perms (Nat.div d nl),cW nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bd ad a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bF l w) s))
    | _,_=>false
def aN:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aN ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cU (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bR) (aM:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aD:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aC) then some hs
  else match hs with
    | h :: hs' => if eD u k n0 n1 nl cuts aM perms nx (H ++ aD) a b z ka kb h then some hs' else none
    | []=>none
def aP (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bR) (aM:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cL dM al kz:Nat) (H aD hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor al kz
  match cU u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z true true (Nat.lor m0 (Nat.lor cL dM)) hs with
  | none=>none
  | some hs1 =>
  match cU u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z true false (Nat.lor m0 cL) hs1 with
  | none=>none
  | some hs2 =>
  match cU u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z false true (Nat.lor m0 dM) hs2 with
  | none=>none
  | some hs3 =>
  cU u aC k rlen n0 n1 nl cuts aM perms nx H aD a b z false false m0 hs3
def bE (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bR) (aM:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL b ub vb dM al:Nat) (H aD hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aP true aC k rlen n0 n1 nl cuts aM perms nx a b z0 cL dM al (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aD hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
      else aP true aC k rlen n0 n1 nl cuts aM perms nx a b z1 cL dM al (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aD hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bz || mem1 z2 s then some hs2
      else aP true aC k rlen n0 n1 nl cuts aM perms nx a b z2 cL dM al (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aD hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bz || mem1 z3 s then some hs3
    else aP true aC k rlen n0 n1 nl cuts aM perms nx a b z3 cL dM al (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aD hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aP false aC k rlen n0 n1 nl cuts aM perms nx a b z0 cL dM al (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aD hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
    else aP false aC k rlen n0 n1 nl cuts aM perms nx a b z1 cL dM al (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aD hs1
def fE (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bR) (aM:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dM) :: bs,_ :: aD,_ :: sfs,aQ,hs =>
    let jd:=match sfs with | x :: _=>x | []=>0
    let al:=Nat.lor aQ jd
    match bE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL b ub vb dM al H aD hs with
    | none=>none
    | some hs' => fE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL (b :: H) bs aD sfs (Nat.lor aQ dM) hs'
  | _,_,_,_,hs=>some hs
def gz (u:Bool) (aC k rlen n0 n1 nl:Nat) (cuts:Index bR) (aM:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cL) :: as,_ :: asWs,_ :: sfs,aQ,hs =>
    match fE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL H as asWs sfs aQ hs with
    | none=>none
    | some hs' => gz u aC k rlen n0 n1 nl cuts aM perms nx s (a :: H) as asWs sfs (Nat.lor aQ cL) hs'
  | _,_,_,_,hs=>some hs
def k8 (u:Bool) (bV bc cq aC:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bq bV bc w PM
  let vw:=Nat.mul (az w QM) cq
  let vw' := bif u then vw else Nat.sub aC vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def je (u:Bool) (T:Nat) (k n0 n1 nl bV bc cq aC:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aM:Index gN)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(ko s && !(mem1 T s)) then none
  else
    let cO:=s.map (k8 u bV bc cq aC PM QM)
    gz u aC k (s.length - 2) n0 n1 nl cuts aM perms nx s [] cO s (aN cO) 0 hs
def ci (u:Bool) (T k n0 n1 nl bV bc cq aC:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aM:Index gN) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match je u T k n0 n1 nl bV bc cq aC PM QM cuts aM perms nx s hs with
    | none=>false
    | some hs' => ci u T k n0 n1 nl bV bc cq aC PM QM cuts aM perms nx ss hs'
abbrev aO (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,ip u R T c) ∧ t.kws.all (k6 T) = true ∧ t.perms.all (fv T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def d2 (T:Nat) (t:Tabs):Bool :=
  t.kws.all (k6 T) && t.perms.all (fv T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eS T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eS T n))
theorem aF {u R T t} (hc : ∀ c ∈ t.cuts,ip u R T c) (h:d2 T t = true):aO u R T t:=by
  simp only [d2,fW,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fF {u R T t k ap o ad a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:aO u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ s ∈ ap,ae u (W T) k (s.map W).toFinset)
    (ho4:eO u o = true) (nk:(bC ad a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bd ad a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eD u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx ad a b (nb o a b) ja jb i = true) :
    ae u (W T) k (bC ad a b (nb o a b) ja jb).toFinset:=by
  unfold eD at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:mC t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cW nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ap.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dI,hall0⟩:=hi
        have hall : ∀ x ∈ bd ad a b (nb o a b) ja jb,mem1 (bF l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eN hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fv,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dS]
        apply fP l hsym
        have gW:(((bd ad a b (nb o a b) ja jb).map (bF l)).map W).toFinset ⊆ (s.map W).toFinset:=by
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
              exact hd.1 ⟨y,hy,el l hlt5 he⟩
          exact hgen _ (gB nk)
        have hcard:(s.map W).toFinset.card ≤ (((bd ad a b (nb o a b) ja jb).map (bF l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dI]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gW hcard]
        exact hn s (hnx ▸ cK hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cW ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gu (ht.1 q (hct ▸ cK hg)) ho4 nk hi
def cS (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem dU (u:Bool) (P Q:List Nat):ak u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aL {u P Q m1 m2 l1 l2} (h1:ak u P Q m1 l1) (h2:ak u P Q m2 l2) :
    ak u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bA,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bo {u P Q x} (hx:cS u P Q x):ak u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem jh (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (az w (Q.map (Nat.pow 2))) (aU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cS u P Q (w,bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bq (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bq (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (az w (Q.map (Nat.pow 2))) (aU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fq N w P
  have hvw:vw < 2 ^ (M * N):=c7 N M (az w (Q.map (Nat.pow 2))) (cv w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dF
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fr N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c8 N M (az w (Q.map (Nat.pow 2))) (cv w Q) i j hi hj,dE w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dG hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aB,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cA,etu,etv']
    simp only [↓reduceIte]
theorem ep (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cS u P Q x) →
    ak u P Q ((aN ws).headD 0) (ws.map Prod.fst)
  | [],_=>dU u P Q
  | x :: xs,hxs=>by
    have ih:=ep u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bo (hxs x (List.mem_cons_self ..))
    unfold aN
    cases hs:aN xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bA,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aL hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aL hx ih
theorem dV {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem eE {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ak u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dF
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aB,dG hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cA,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bg (ad:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ad ++ z :: aG ja a (aG jb b [])).map W).toFinset = (bC ad a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bC,aG,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cV {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aD hs hs' : List Nat} {extra:List Nat}
    (ht:aO u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T0) k (sx.map W).toFinset)
    (ho4:eO u o = true) (nk:(bC (H ++ aD) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bd (H ++ aD) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aD).length) (hfit:(H ++ aD).length + (bl ja + bl jb) ≤ k)
    (hmc:ak u t.mts t.xts m ((H ++ aD) ++ extra))
    (hefin:(((H ++ aD) ++ extra).map W).toFinset = (bC (H ++ aD) a b (nb o a b) ja jb).toFinset)
    (hbr:cU u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      H aD a b (nb o a b) ja jb m hs = some hs') :
    ae u (W T0) k (bC (H ++ aD) a b (nb o a b) ja jb).toFinset:=by
  unfold cU at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eD u k t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx (H ++ aD) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fF ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dT ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ey {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cL dM al kz:Nat} {H aD hs hs' : List Nat}
    (ht:aO u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aJ u o)
    (hperm:(a :: b :: (H ++ aD)).Perm s)
    (hfit:(H ++ aD).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ak u t.mts t.xts al (H ++ aD))
    (hka:ak u t.mts t.xts cL [a]) (hkb:ak u t.mts t.xts dM [b])
    (hkz:ak u t.mts t.xts kz [nb o a b])
    (hchk:aP u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      a b (nb o a b) cL dM al kz H aD hs = some hs') :
    ae u (W T0) k (bC (H ++ aD) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eO u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eO,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aD)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bC (H ++ aD) a b z ja jb).Nodup:=by
    have n1:=cD jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aG jb (W b) ((H ++ aD).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aG,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cD ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aD)).map W:=by
      rcases c6 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c6 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bd (H ++ aD) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fH hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aP at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ aD).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aC:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ap.length
  set cuts:=ct
  set aM:=bv (t.kws.map bD)
  set m0:=Nat.lor al kz
  cases h1:cU u aC k (s.length - 2) n0 n1 nl cuts aM t.perms nx H aD a b z true true (Nat.lor m0 (Nat.lor cL dM)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cU u aC k (s.length - 2) n0 n1 nl cuts aM t.perms nx H aD a b z true false (Nat.lor m0 cL) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cU u aC k (s.length - 2) n0 n1 nl cuts aM t.perms nx H aD a b z false true (Nat.lor m0 dM) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (aL hkR hkz) (bg (H ++ aD) a b z false false) hchk
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aL (aL hkR hkz) hkb;rwa [List.append_assoc] at h) (bg (H ++ aD) a b z false true) h3
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aL (aL hkR hkz) hka;rwa [List.append_assoc] at h) (bg (H ++ aD) a b z true false) h2
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aL (aL hkR hkz) (aL hka hkb);rwa [List.append_assoc] at h) (bg (H ++ aD) a b z true true) h1
theorem fs {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ap:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cL b ub vb dM al o:Nat} {ja jb:Bool}
    {H aD hs hs_out:List Nat}
    (ht:aO u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap) (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aJ u o)
    (hperm:(a :: b :: (H ++ aD)).Perm s) (hfit:(H ++ aD).length + (bl ja + bl jb) ≤ k)
    (ha:cS u t.mts t.xts (a,ua,va,cL)) (hb:cS u t.mts t.xts (b,ub,vb,dM))
    (hkR:ak u t.mts t.xts al (H ++ aD))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ df)
    (hpk:bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
      s a ua va cL b ub vb dM al H aD hs = some hs_out) :
    ae u (W T) k (bC (H ++ aD) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ey ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bo ha) (bo hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else aP false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cL dM al (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aD hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dV (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aB,aB,bA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aB,aB];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dV (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aB,bA,aB,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bA,bA];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s then some hs
        else aP true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cL dM al (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aD hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s then some hs1
          else aP true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
            a b (Nat.lor a b) cL dM al (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aD hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aP true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cL dM al (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aD hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eE (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aB,aB];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eE (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bA,bA];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eE (u:=true) (z:=nb 2 a b) (@bZ ua ub _ ha.1) (@bZ va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bG,bG,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cA,aB,cA,aB]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bz || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eE (u:=true) (z:=nb 3 a b) (@bZ ub ua _ hb.1) (@bZ vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bG,bG,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cA,aB,cA,aB]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fZ {u:Bool} {aC k rlen n0 n1 nl:Nat} {cuts:Index bR} {aM:Index gN}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cL:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aQ:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cS u P Q x) → ak u P Q aQ H →
    fE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL H ws wsWs (aN ws) aQ hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      ak u P Q al (pW ++ bW) ∧
      bE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL w.1 w.2.1 w.2.2.1 w.2.2.2 al pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aQ hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cS u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cS u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=ep u P Q tl htl
      unfold fE at hgo
      cases hst:aN tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aN l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aN;cases aN tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aN (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aN;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ak u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aL hkP hsf_cov
        cases hpk_eq:bE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aQ sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aQ sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ak u P Q (Nat.lor aQ hd.2.2.2) (hd.1 :: H):=by
              have hc:=aL (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aQ = Nat.lor aQ hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fE u aC k rlen n0 n1 nl cuts aM perms nx s a ua va cL (hd.1 :: H) tl tlWs (aN tl) (Nat.lor aQ hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aQ hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,al,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem ir {u:Bool} {aC k rlen n0 n1 nl:Nat} {cuts:Index bR} {aM:Index gN}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aQ:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cS u P Q x) → ak u P Q aQ H →
    gz u aC k rlen n0 n1 nl cuts aM perms nx s H ws wsWs (aN ws) aQ hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ak u P Q al (pW ++ bW) ∧
        bE u aC k rlen n0 n1 nl cuts aM perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 al pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (al:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ak u P Q al (pW ++ bW) ∧
        bE u aC k rlen n0 n1 nl cuts aM perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 al pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aQ hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cS u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cS u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gz at hgo
      cases hst:aN tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aN l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aN;cases aN tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aN (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aN;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fE u aC k rlen n0 n1 nl cuts aM perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aQ hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fE u aC k rlen n0 n1 nl cuts aM perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aN tl) aQ hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=fZ tl tlWs H aQ hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,al,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩:=fZ tl tlWs H aQ hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,al,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ak u P Q (Nat.lor aQ hd.2.2.2) (hd.1 :: H):=by
              have hc:=aL (bo hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aQ = Nat.lor aQ hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gz u aC k rlen n0 n1 nl cuts aM perms nx s (hd.1 :: H) tl tlWs (aN tl) (Nat.lor aQ hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aQ hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,al,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,al,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,al,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem k0 {u R T E t k ap s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aO u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset)
    (h:je u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx s hs = some hs_out) :
    ae u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold je at h
  dsimp only at h
  cases hpre:ko s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gt ha
    have lt:=(gP ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=jj (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cO:=s.map (k8 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cO.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cO,cS u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact jh u t.mts t.xts (lt w hw)
    apply gw ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dI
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
    have hgo' : gz u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
        s [] cO s (aN cO) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=ir cO s [] 0 hs hs_out hfst.symm hwinfo (dU u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW al hs' hs_r o ja jb},
        cS u t.mts t.xts (p1,u1,v1,k1) → cS u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ak u t.mts t.xts al (pW ++ bW) →
        bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ap.length ct (bv (t.kws.map bD)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 al pW bW hs' = some hs_r →
        aJ u o → W (nb o p1 p2) = bx d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ae u (W T) k (bC (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW al hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fs ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,al,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,al,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dI;unfold ba at h
        cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gO d a c) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold ba bC;rw [gO];ext v;cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dI;unfold ba at h
        cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gx hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gO];exact (eX hd _ _).symm) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) c a (nb (dk d) c a) kb ka).toFinset:=by
        unfold ba bC;rw [gO,eX hd];ext v;cases ka <;> cases kb <;> simp only [aG,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cZ {u R T E t k ap} {ct:Index bR} {nx:Index (List Nat)} (hB:bk T R E = true) (ht:aO u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ap)
    (hn : ∀ sx ∈ ap,ae u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ci u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bv (t.kws.map bD)) t.perms nx Ws hs = true →
    dh u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ci at hl
    cases h1:je u T k t.cuts.length (t.cuts.length + t.kws.length) ap.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bv (t.kws.map bD)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact k0 hB ht hct hnx hn h1
      · exact cZ hB ht hct hnx hn ss hs' hl st hst
def gS (t:Tabs) (n0 n1 bV M N bc cq aC:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bc (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cq (aU t.xts.length t.mts.length) &&
  Nat.beq aC (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ew (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N bc cq aC:Nat) (PM QM:List Nat) (cuts:Index bR) (aM:Index gN):Prop :=
  bk T R E = true ∧ aO u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bc = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cq = aU t.xts.length t.mts.length ∧
  aC = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aM = bv (t.kws.map bD)
theorem af {u R T E t n0 n1 bV M N bc cq aC PM QM cuts} (hB:bk T R E = true) (ht:aO u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gS t n0 n1 bV M N bc cq aC PM QM = true) :
    ew u R T E t n0 n1 bV M N bc cq aC PM QM cuts (bv (t.kws.map bD)):=by
  simp only [gS,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dJ {u R T E t k ap Wpart n0 n1 nl bV M N bc cq aC PM QM cuts aM} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ew u R T E t n0 n1 bV M N bc cq aC PM QM cuts aM)
    (hI:dh u T k ap) (hnl:nl = ap.length) (hnx:(Index.flatten nx) = ap)
    (h:ci u T k n0 n1 nl bV bc cq aC PM QM cuts aM t.perms nx Wpart hs = true) :
    dh u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cZ hB ht ecuts hnx hI Wpart hs h
def jk (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def i7 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bz else T
def an:List aI:=bf [0,1,2,3,4,5]
def cf (r:aS) (i:Fin 6):Bool:=bit r (an.getD i.val zero)
theorem jg:List.ofFn (fun i:Fin 6=>an.getD i.val zero) = an:=rfl
theorem jc (r:aS):List.ofFn (cf r) = an.map (bit r):=by rw [← jg,List.map_ofFn];rfl
theorem io : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eo (r:aS) (i:Fin 6):cf r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (au r (xN 0)).trans (et 0 r)
  | ⟨1,_⟩=>exact (au r (xN 1)).trans (et 1 r)
  | ⟨2,_⟩=>exact (au r (xN 2)).trans (et 2 r)
  | ⟨3,_⟩=>exact (au r (xN 3)).trans (et 3 r)
  | ⟨4,_⟩=>exact (au r (xN 4)).trans (et 4 r)
  | ⟨5,_⟩=>exact (au r (xN 5)).trans (et 5 r)
theorem gL (r:aS):PEqualNP.MetaComplexity.tableIndex (cf r) = r.val:=by
  have he:cf r = fun i:Fin 6=>r.val.testBit i.val:=funext (eo r)
  rw [he];exact io r
theorem fx (T:Nat) : ∀ r:aS,bit r (W T) = jk T (cf r):=by
  intro r;rw [au];simp only [jk,gL]
theorem gq (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aS) :
    bit r ((bM C.gates an).getD i zero) = (C.wires (List.ofFn (cf r))).getD i false:=by
  rw [← gQ,eC _ _ _ (fun g hg=>(h g hg).1),jc];rfl
def go (b0 b1 b2 b3 b4 b5:Bool):aS :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eR (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cf (go b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eo]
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
theorem ft (x:Fin 6 → Bool) :
    cf (go (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eR]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fy {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bM C.gates an).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jk T x:=by
  have heq' : (bM C.gates an).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← ft x]
  change (C.wires (List.ofFn (cf (go (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gq C h C.output (go (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fx]
theorem ik {T_raw:Nat} {E} (hB:bk (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aT g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jk T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aT g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw)) k an.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bz else T_raw
  have b:=bP hB
  have goalEq:(bM C.gates an).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aS:=⟨j,hj⟩
    exact (gq C legal C.output r).trans ((computes (cf r)).trans (fx T_raw r).symm)
  have hnorm:cr u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(au 0 T_raw).trans hb0
      rw [ht,fO hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bz:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(au 0 T_raw).trans hb0
      rw [ht];unfold cr;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [co,au,au]
      have hfr:bz.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cX (u:=u) (bM C.gates an) C.output
  unfold cH at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=iq (u:=u) C.gates an legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold an at sub
  rw [gl b.2.2.2.1] at sub
  have eq:S = an.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dd run an a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gU {u:Bool} {T L:Nat} {E} (hB:bk T [0,1,2,3,4,5] E = true) (low:gr u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k an.toFinset:=by
  intro k small run
  have nd:an.Nodup:=(bP hB).2.2.1
  have steps:=fb run an nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dr (bS (bP hB).2.2.2.2.2) steps (an.map ab) Reach.start (fun _ h=>Or.inl h)
  have cT:=low q O built hit
  omega
theorem gy (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bB (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dI:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dI]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dI ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dI,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma dH (gs:List Gate) (h:gs.countP aT = 1) :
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
private lemma dW {wa wb:List Bool} {va vb:Bool} (dI:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dI ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dI,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma ez (gs:List Gate) :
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
theorem dq {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (i7 T) Tp = true)
    (hnm:km T p0 p1 p2 p3 = true)
    (hB:bk Tp [0,1,2,3,4,5] E = true)
    (hf:gr true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jk T) t) (hlt:t < V):False:=by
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
      rw [correct];unfold jk;have:=io ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aT) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aT g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bB C.gates (ck C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aT = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dH C.gates h1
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
          have:=ce g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=ce g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dW l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bB post (ck post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ce g hgop hpre01 hv1
        have hstep01:=dW l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bB post (ck post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ez C.gates
  have lt:C.gates.countP (fun q => !aT q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=ik hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gU hB hf k (by omega) (hTpEq ▸ run)
def dR (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dR base n (Nat.div w base)
def gA (base mD:Nat) (mE:List Nat):List Nat :=
  mE.flatMap (dR base mD)
def eF (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cu (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eS (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eS c 0
def eG (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cu (eF m i) r then Nat.pow 2 i else 0)) 0) 64

def du (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eF m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eS (xN i) (eG m r) == cu c r)) &&
  (List.range 64).all (fun r=>let q:=eG m r;eS d q && ((eS T q ^^ fl) == eS G r))
theorem aw {R T R' E' G d k vs m fl} (b:bk G R' E' = true) (lo:gr true R' G k)
    (h:du R T R' G d vs m fl = true):cB true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [du,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fW] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aS → aS:=fun r=>⟨eG m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aS):bit (f r) (W d) = true:=(au _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bf R,A true ((bf R').map ab) (X f (ab a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eF m i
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
        exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_false,j,fW])
      rw [e]
      cases hp:eS c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bw rfl av
  have e:X f (ab (W T)) = if fl then eW (ab (W G)) else ab (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [au]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (au _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eG m r.val) = !(bit r (W G))
      rw [au,← hr,Bool.not_not]
  refine ⟨⟨f,bf R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bS bp.2.2.2.2.2
    · intro hc
      apply bS bp.2.2.2.2.2
      rw [← ch (ab (W G))]
      exact bN hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change A true O (eW (ab (W G))) at ha
      have hh:=bw rfl ha
      rw [ch] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gA b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bv ((U b n ws).take len)
def fD (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ad:=Nat.div w base
    let gates:=(dR 256 count ad).map fD
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ad (Nat.pow 256 count))
def d3 (dict:Index Nat) (cT:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cT then d3 dict cT xs ((cW dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: d3 dict cT xs ((row.take (Nat.sub x cT)).reverse)
def F (dict:Index Nat) (cT:Nat) (ws:List Nat):List (List Nat) :=
  d3 dict cT ws []
abbrev L:=dh true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fB true
theorem S {T R E t n0 n1 bV M N bc cq aC PM QM cuts aM k kZ nl} {nx:Index (List Nat)}
    (hc:ew true R T E t n0 n1 bV M N bc cq aC PM QM cuts aM)
    (hp:L T k kZ) (hn:nl = kZ.length) (hx:Index.flatten nx = kZ)
    (d:List (List Nat)) (hs:List Nat)
    (h:ci true T k n0 n1 nl bV bc cq aC PM QM cuts aM t.perms nx d hs = true) :
    L T (k + 1) d :=
  dJ hs hc hp hn hx h
abbrev cm:=BinaryTree (Option Nat)
abbrev V (value:Nat):cm := .node (some value) .nil .nil
abbrev J (left right:cm):cm := .node none left right
def di:Nat → Nat → List Nat → List cm → cm
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ad:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>di fuel ad more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>di fuel ad xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cm :=
  di len shape (U b n ws) []
def d0:cm → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then d0 l (Nat.div w 2) else d0 r (Nat.div w 2)
def dn (eU:cm) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ad):=d0 eU w
      if Nat.beq v escape then Nat.mod ad b :: dn eU escape b fuel (Nat.div ad b)
      else v :: dn eU escape b fuel ad
def Y (eU:cm) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dn eU escape b 512)
abbrev D R T (ss:List ag) := ∀ s ∈ ss,cB true R T s
theorem bO {R T}:D R T []:=fun _ h=>by cases h
theorem ay {R T s ss} (h:cB true R T s) (hs:D R T ss) :
    D R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem eV {R T a b} (ha:D R T a) (hb:D R T b) :
    D R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bk T R E = true
abbrev Lo R T k:=gr true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ew true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aU n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ai (z:List ag):Index (Nat × List (Nat × Nat × Nat)) → Index bR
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
def Wd:Index Nat:=WX 95 18446744073709551616 32 [0x550055005500ff00505050505050505044444444444444443c3c3c3c3c3c3c3c3333333333333300333333333333000033330000ffff00003333000033330000330033003300330030303030303030302a2a2a2a2a2a2a2a2222222222222222222222222222000022002200220022000f0f0f0f0f0f0f000f0c0f0c0f0c0f0c0e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a0808080808080808020202020202020200ff00ff00ff000000ff0000ffff000000ff000000ff000000cc00cc00cc00cc00000000ffff000000000000ffccffcc00000000ff00ff0000000000cccccccc000000000000ffcc000000000000ff00000000000000cccc,0xcccccccccccccccccccccccccccccc00cccccccccccc0000cccc0000ffff0000cccc0000cccc0000cc00cc00cc00cc00c8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0aeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaa8888aaaaaaaaaaaa2222aaaaaaaaaaaa00aaaaaaaaaaaaaa0000aaaaaa00aaaaaa00aa88aa88aa88aa88aa22aa22aa22aa22aa00aa00aaaaaaaaaa00aa00aa00aaaaaa00aa00aa00aa00aa00aa00aa000000a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a098989898989898988a8a8a8a8a8a8a8a88888888888888888080808080808080666666666666666655ff55ff55ff0000,0xffffffffffffff00ffffffffffffccccffffffffffff0000ffffffffff000000ffffffffcccc0000ffffffff33330000ffffffff00ff0000ffffffff00000000ffffffccffff0000ffffff00ffffff00ffffccccffffccccffff0000ffff0000ffff000000000000ffccffccffccffccffccffccffcc0000ffcc0000ffcc0000ff00ff00ff00ff00ff00ff00ff000000ff000000ffff0000ff000000ff000000fefefefefefefefefcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fafafafafafafafaf0f0f0f0f0f0fcfcf0f0f0f0f0f0f0f0eeeeeeeeeeeeeeeeeecceecceecccccceaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dd00dd00dd00ff00]
def fJ:=0xacacacacacacacac
def gX:List Nat:=[0,1,2]
def lb:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem fe:Bp fJ gX lb:=by decide +kernel
def kp:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iv:D gX fJ kp :=
  bO
def k9:=(BC [])
def mG:=ai kp k9
def lc:Tabs:=((Index.flatten k9).map (aW true kp),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ld:aO true gX fJ lc :=
  aF (ao iv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:Cf gX fJ lb lc 0 4 4 mG:=af fe ld (I _ _) (by decide +kernel)
def lf:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:Lo gX fJ 3:=by
  have f2:=S kq (nx:=B []) (nl:=0) (Z fJ 1) rfl rfl
  have q2:L fJ 2 lf:=(f2 lf (U 2 512 []) (by decide +kernel))
  exact aj fe q2 (by decide +kernel)
def fj:=0xaaaaccc8aaaaccc8
def gF:List Nat:=[0,1,2,3,4]
def lC:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,1,17)]
theorem kE:Bp fj gF lC:=by decide +kernel
def lG:List ag:=[(0xf000f0,3,[0,1,4],false)]
def kF:List ag:=lG
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iE:D gF fj kF :=
  (show D gF fj lG from ay (aw (m:=0x60142) fe gE (by decide +kernel)) (bO))
def lB:=(BC (JC 16 1 0x0))
def mL:=ai kF lB
def lD:Tabs:=((Index.flatten lB).map (aW true kF),[],[],[3,6,7,10,11,14,15,17,19,21,23,25,27,29,31],[0,1,2,4,5,8,9,12,13,16,18,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lE:aO true gF fj lD :=
  aF (ao iE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf gF fj lC lD 1 15 17 mL:=af kE lE (I _ _) (by decide +kernel)
def lF:=F Wd 95 ((U 128 73 [0x539d15fb5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mK:Lo gF fj 5:=by
  have f4:=S kG (nx:=B []) (nl:=0) (Z fj 3) rfl rfl
  have q4:L fj 4 lF:=(f4 lF (U 2 512 [0x0]) (by decide +kernel))
  exact aj kE q4 (by decide +kernel)
def eJ:=0x1e1e1e1e1e1e1e1e
def h9:List Nat:=[0,1,2]
def lO:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem d6:Bp eJ h9 lO:=by decide +kernel
def kI:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:D h9 eJ kI :=
  bO
def lN:=(BC [])
def mM:=ai kI lN
def lP:Tabs:=((Index.flatten lN).map (aW true kI),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lQ:aO true h9 eJ lP :=
  aF (ao iH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fK:Cf h9 eJ lO lP 0 4 4 mM:=af d6 lQ (I _ _) (by decide +kernel)
def np:cm:=K 13 0x1b18 128 585 [0x117794befdac4]
def iI:=F Wd 95 ((U 128 73 [0x22c4]).take 2)
def mN:=(B iI)
def iJ:=F Wd 95 (Y np 111 128 [0x70e23e5])
def mO:=(B iJ)
def lR:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Lo h9 eJ 4:=by
  have f1:=S fK (nx:=B []) (nl:=0) (Z eJ 0) rfl rfl
  have q1:L eJ 1 iI:=(f1 iI (U 2 512 []) (by decide +kernel))
  have e1:1 = iI.length:=by decide +kernel
  have f2:=S fK (nx:=mN) q1 e1 rfl
  have q2:L eJ 2 iJ:=(f2 iJ (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = iJ.length:=by decide +kernel
  have f3:=S fK (nx:=mO) q2 e2 rfl
  have q3:L eJ 3 lR:=(f3 lR (U 8 170 [0x30a1]) (by decide +kernel))
  exact aj d6 q3 (by decide +kernel)
def fm:=0x356035603560356
def gG:List Nat:=[0,1,2,3]
def lT:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem kJ:Bp fm gG lT:=by decide +kernel
def lX:List ag:=[(0x5555,4,[1,2,3],false)]
def kK:List ag:=lX
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:D gG fm kK :=
  (show D gG fm lX from ay (aw (m:=0x6420) d6 fk (by decide +kernel)) (bO))
def lS:=(BC (JC 16 4 0x2312212110))
def mQ:=ai kK lS
def lU:Tabs:=((Index.flatten lS).map (aW true kK),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lV:aO true gG fm lU :=
  aF (ao iK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf gG fm lT lU 4 6 10 mQ:=af kJ lV (I _ _) (by decide +kernel)
def lW:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mP:Lo gG fm 5:=by
  have f4:=S kL (nx:=B []) (nl:=0) (Z fm 3) rfl rfl
  have q4:L fm 4 lW:=(f4 lW (U 4 256 [0xe5400]) (by decide +kernel))
  exact aj kJ q4 (by decide +kernel)
def eK:=0x2828282828282828
def ia:List Nat:=[0,1,2]
def lZ:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem kM:Bp eK ia lZ:=by decide +kernel
def kN:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:D ia eK kN :=
  bO
def lY:=(BC [])
def mS:=ai kN lY
def l0:Tabs:=((Index.flatten lY).map (aW true kN),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l3:aO true ia eK l0 :=
  aF (ao iL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fL:Cf ia eK lZ l0 0 2 6 mS:=af kM l3 (I _ _) (by decide +kernel)
def nq:cm:=K 17 0x1d264 128 585 [0x354c52fc57e8c6ef]
def iM:=F Wd 95 ((U 128 73 [0x26477ca0d]).take 5)
def mT:=(B iM)
def iN:=F Wd 95 (Y nq 111 128 [0x27abbc])
def mU:=(B iN)
def l4:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mR:Lo ia eK 4:=by
  have f1:=S fL (nx:=B []) (nl:=0) (Z eK 0) rfl rfl
  have q1:L eK 1 iM:=(f1 iM (U 2 512 []) (by decide +kernel))
  have e1:2 = iM.length:=by decide +kernel
  have f2:=S fL (nx:=mT) q1 e1 rfl
  have q2:L eK 2 iN:=(f2 iN (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = iN.length:=by decide +kernel
  have f3:=S fL (nx:=mU) q2 e2 rfl
  have q3:L eK 3 l4:=(f3 l4 (U 4 256 [0x39]) (by decide +kernel))
  exact aj kM q3 (by decide +kernel)
def fn:=0x2a802a802a802a8
def gH:List Nat:=[0,1,2,3]
def l6:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem kO:Bp fn gH l6:=by decide +kernel
def mc:List ag:=[(0xaaaa,4,[1,2,3],false)]
def kP:List ag:=mc
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:D gH fn kP :=
  (show D gH fn mc from ay (aw (m:=0x6421) d6 fk (by decide +kernel)) (bO))
def l5:=(BC (JC 16 4 0x2312210211))
def mW:=ai kP l5
def l7:Tabs:=((Index.flatten l5).map (aW true kP),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l8:aO true gH fn l7 :=
  aF (ao iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:Cf gH fn l6 l7 4 4 12 mW:=af kO l8 (I _ _) (by decide +kernel)
def l9:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mV:Lo gH fn 5:=by
  have f4:=S kQ (nx:=B []) (nl:=0) (Z fn 3) rfl rfl
  have q4:L fn 4 l9:=(f4 l9 (U 4 256 [0x380555]) (by decide +kernel))
  exact aj kO q4 (by decide +kernel)
def eL:=0x1a1a1a1a1a1a1a1a
def ib:List Nat:=[0,1,2]
def me:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem kR:Bp eL ib me:=by decide +kernel
def kS:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:D ib eL kS :=
  bO
def md:=(BC [])
def mY:=ai kS md
def mf:Tabs:=((Index.flatten md).map (aW true kS),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mg:aO true ib eL mf :=
  aF (ao iP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fM:Cf ib eL me mf 0 3 5 mY:=af kR mg (I _ _) (by decide +kernel)
def nr:cm:=K 23 0x7c9868 128 585 [0x84fdc373a5b7c5bf82235]
def iQ:=F Wd 95 ((U 128 73 [0x45857dbb5]).take 5)
def mZ:=(B iQ)
def iR:=F Wd 95 (Y nr 111 128 [0xa54dcc9bc8b])
def m5:=(B iR)
def mh:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mX:Lo ib eL 4:=by
  have f1:=S fM (nx:=B []) (nl:=0) (Z eL 0) rfl rfl
  have q1:L eL 1 iQ:=(f1 iQ (U 2 512 []) (by decide +kernel))
  have e1:2 = iQ.length:=by decide +kernel
  have f2:=S fM (nx:=mZ) q1 e1 rfl
  have q2:L eL 2 iR:=(f2 iR (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = iR.length:=by decide +kernel
  have f3:=S fM (nx:=m5) q2 e2 rfl
  have q3:L eL 3 mh:=(f3 mh (U 4 256 [0x27]) (by decide +kernel))
  exact aj kR q3 (by decide +kernel)
def fp:=0x256025602560256
def gI:List Nat:=[0,1,2,3]
def mj:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem kT:Bp fp gI mj:=by decide +kernel
def mn:List ag:=[(0x3333,4,[0,3,2],false)]
def kU:List ag:=mn
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:D gI fp kU :=
  (show D gI fp mn from ay (aw (m:=0x4602) kR mX (by decide +kernel)) (bO))
def mi:=(BC (JC 16 3 0x2312110))
def m7:=ai kU mi
def mk:Tabs:=((Index.flatten mi).map (aW true kU),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ml:aO true gI fp mk :=
  aF (ao iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kV:Cf gI fp mj mk 3 5 11 m7:=af kT ml (I _ _) (by decide +kernel)
def mm:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m6:Lo gI fp 5:=by
  have f4:=S kV (nx:=B []) (nl:=0) (Z fp 3) rfl rfl
  have q4:L fp 4 mm:=(f4 mm (U 4 256 [0x9]) (by decide +kernel))
  exact aj kT q4 (by decide +kernel)
def dX:=0x6868686868686868
def ic:List Nat:=[0,1,2]
def mq:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem kW:Bp dX ic mq:=by decide +kernel
def kX:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:D ic dX kX :=
  bO
def mo:=(BC [])
def m9:=ai kX mo
def mr:Tabs:=((Index.flatten mo).map (aW true kX),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[3,5,6],[0,1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mt:aO true ic dX mr :=
  aF (ao iT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dY:Cf ic dX mq mr 0 3 5 m9:=af kW mt (I _ _) (by decide +kernel)
def na:cm:=K 63 0x77489f1c991f24c4 128 585 [0x8ae05ef829b03f6a3c6a3951dca5488909ebe70a8e1926136518b0c4]
def iU:=F Wd 95 ((U 128 73 [0x8a96fc1477d08f]).take 8)
def ne:=(B iU)
def iV:=F Wd 95 (Y na 111 128 [0x3e95ea8b81f30fc04567593ecb72b22c767e2a4c1df2ba1d62f2ecdb])
def nf:=(B iV)
def iW:=F Wd 95 (Y na 111 128 [0x7b78e11cca7ee85584f4fd2a2f4e65c0f847a4fd2dcbd2997a5e2e40253f26c4f62f64fd2ce90c74dc797a4e2f4db])
def ng:=(B iW)
def iX:=F Wd 95 (Y na 111 128 [0x1e14af4b97a5e])
def nh:=(B iX)
def mu:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m8:Lo ic dX 6:=by
  have f1:=S dY (nx:=B []) (nl:=0) (Z dX 0) rfl rfl
  have q1:L dX 1 iU:=(f1 iU (U 2 512 []) (by decide +kernel))
  have e1:3 = iU.length:=by decide +kernel
  have f2:=S dY (nx:=ne) q1 e1 rfl
  have q2:L dX 2 iV:=(f2 iV (U 16 128 [0xa1114a90154ba]) (by decide +kernel))
  have e2:17 = iV.length:=by decide +kernel
  have f3:=S dY (nx:=nf) q2 e2 rfl
  have q3:L dX 3 iW:=(f3 iW (U 128 73 [0x2156e1298ea6c4f0d08091d67cdeb237b35e3f880c50c172e489b63842fc43c1d30240f803e41402481000f]) (by decide +kernel))
  have e3:25 = iW.length:=by decide +kernel
  have f4:=S dY (nx:=ng) q3 e3 rfl
  have q4:L dX 4 iX:=(f4 iX (U 256 64 [0x64080a0918777678201f5251522010410f823f690d4f1d10410f6f017a0c514f1f1d02056703070430075c0047012704]) (by decide +kernel))
  have e4:3 = iX.length:=by decide +kernel
  have f5:=S dY (nx:=nh) q4 e4 rfl
  have q5:L dX 5 mu:=(f5 mu (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact aj kW q5 (by decide +kernel)
def eM:=0x606060606060606
def ie:List Nat:=[0,1,2]
def mw:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem iY:Bp eM ie mw:=by decide +kernel
def kY:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:D ie eM kY :=
  bO
def mv:=(BC [])
def ni:=ai kY mv
def my:Tabs:=((Index.flatten mv).map (aW true kY),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mA:aO true ie eM my :=
  aF (ao iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fN:Cf ie eM mw my 0 2 6 ni:=af iY mA (I _ _) (by decide +kernel)
def ns:cm:=K 17 0x1d264 128 585 [0x458e3afc97ed46ef]
def i0:=F Wd 95 ((U 128 73 [0x498f7c70d]).take 5)
def nj:=(B i0)
def i3:=F Wd 95 (Y ns 111 128 [0x27abf4])
def nm:=(B i3)
def mB:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mx:Lo ie eM 4:=by
  have f1:=S fN (nx:=B []) (nl:=0) (Z eM 0) rfl rfl
  have q1:L eM 1 i0:=(f1 i0 (U 2 512 []) (by decide +kernel))
  have e1:2 = i0.length:=by decide +kernel
  have f2:=S fN (nx:=nj) q1 e1 rfl
  have q2:L eM 2 i3:=(f2 i3 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = i3.length:=by decide +kernel
  have f3:=S fN (nx:=nm) q2 e2 rfl
  have q3:L eM 3 mB:=(f3 mB (U 4 256 [0x93]) (by decide +kernel))
  exact aj iY q3 (by decide +kernel)
def dv:=0x1ee01ee01ee01ee0
def ed:List Nat:=[0,1,2,3]
def jm:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem gY:Bp dv ed jm:=by decide +kernel
def jp:List ag:=[(0x5555,6,[1,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def gZ:List ag:=jp
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g0:D ed dv gZ :=
  (show D ed dv jp from ay (aw (m:=0x6420) kW m8 (by decide +kernel)) (ay (aw (m:=0x6142) d6 fk (by decide +kernel)) (ay (aw (m:=0x1642) d6 fk (by decide +kernel)) (bO))))
def jl:=(BC (JC 32 8 0x440a185002461200c100))
def lh:=ai gZ jl
def jn:Tabs:=((Index.flatten jl).map (aW true gZ),[],[],[5,6,7,9,10,11,12],[0,1,2,3,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ks:aO true ed dv jn :=
  aF (ao g0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iw:Cf ed dv jm jn 8 7 9 lh:=af gY ks (I _ _) (by decide +kernel)
def jo:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lg:Lo ed dv 7:=by
  have f6:=S iw (nx:=B []) (nl:=0) (Z dv 5) rfl rfl
  have q6:L dv 6 jo:=(f6 jo (U 8 170 [0x147e4ac258480240000000]) (by decide +kernel))
  exact aj gY q6 (by decide +kernel)
def c9:=0x6a6a6a6a6a6a6a6a
def ff:List Nat:=[0,1,2]
def jr:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem g1:Bp c9 ff jr:=by decide +kernel
def g2:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g3:D ff c9 g2 :=
  bO
def jq:=(BC [])
def lj:=ai g2 jq
def js:Tabs:=((Index.flatten jq).map (aW true g2),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:aO true ff c9 js :=
  aF (ao g3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eH:Cf ff c9 jr js 0 4 4 lj:=af g1 kt (I _ _) (by decide +kernel)
def mH:cm:=K 15 0x7918 128 585 [0xc37e28e6ae37bf]
def ga:=F Wd 95 ((U 64 85 [0xe35]).take 2)
def lk:=(B ga)
def gb:=F Wd 95 (Y mH 111 128 [0x9f9713])
def ll:=(B gb)
def jt:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem li:Lo ff c9 4:=by
  have f1:=S eH (nx:=B []) (nl:=0) (Z c9 0) rfl rfl
  have q1:L c9 1 ga:=(f1 ga (U 2 512 []) (by decide +kernel))
  have e1:1 = ga.length:=by decide +kernel
  have f2:=S eH (nx:=lk) q1 e1 rfl
  have q2:L c9 2 gb:=(f2 gb (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = gb.length:=by decide +kernel
  have f3:=S eH (nx:=ll) q2 e2 rfl
  have q3:L c9 3 jt:=(f3 jt (U 8 170 [0x306a]) (by decide +kernel))
  exact aj g1 q3 (by decide +kernel)
def dw:=0x1ef01ef01ef01ef0
def ee:List Nat:=[0,1,2,3]
def jv:List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
theorem gc:Bp dw ee jv:=by decide +kernel
def jz:List ag:=[(0xff00,4,[0,1,2],false)]
def g4:List ag:=jz
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:D ee dw g4 :=
  (show D ee dw jz from ay (aw (m:=0x1642) d6 fk (by decide +kernel)) (bO))
def ju:=(BC (JC 16 4 0x231221211))
def lm:=ai g4 ju
def jx:Tabs:=((Index.flatten ju).map (aW true g4),[],[],[4,5,6,7,9,10,11,12],[0,1,2,3,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:aO true ee dw jx :=
  aF (ao g5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ix:Cf ee dw jv jx 4 8 8 lm:=af gc ku (I _ _) (by decide +kernel)
def jy:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:Lo ee dw 5:=by
  have f4:=S ix (nx:=B []) (nl:=0) (Z dw 3) rfl rfl
  have q4:L dw 4 jy:=(f4 jy (U 4 256 [0x3fe40]) (by decide +kernel))
  exact aj gc q4 (by decide +kernel)
def dx:=0x2888288828882888
def ef:List Nat:=[0,1,2,3]
def jB:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,5,13)]
theorem fg:Bp dx ef jB:=by decide +kernel
def jE:List ag:=[(0xaaaa,4,[1,2,3],false)]
def g7:List ag:=jE
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g8:D ef dx g7 :=
  (show D ef dx jE from ay (aw (m:=0x6421) g1 li (by decide +kernel)) (bO))
def jA:=(BC (JC 16 4 0x4714610441))
def ln:=ai g7 jA
def jC:Tabs:=((Index.flatten jA).map (aW true g7),[],[],[3,7,11,13],[0,1,2,4,5,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:aO true ef dx jC :=
  aF (ao g8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iy:Cf ef dx jB jC 4 4 12 ln:=af fg kv (I _ _) (by decide +kernel)
def jD:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g6:Lo ef dx 5:=by
  have f4:=S iy (nx:=B []) (nl:=0) (Z dx 3) rfl rfl
  have q4:L dx 4 jD:=(f4 jD (U 4 256 [0x380555]) (by decide +kernel))
  exact aj fg q4 (by decide +kernel)
def dy:=0x2a8aa0002a8aa00
def eg:List Nat:=[0,1,2,3,4]
def jG:List (Nat × Nat × Nat):=[(0,8,9),(1,17,19),(2,17,21),(3,1,9),(4,3,19)]
theorem g9:Bp dy eg jG:=by decide +kernel
def jJ:List ag:=[(0x33333333,5,[0,3,2,4],false)]
def hA:List ag:=jJ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hD:D eg dy hA :=
  (show D eg dy jJ from ay (aw (m:=0x84602) fg g6 (by decide +kernel)) (bO))
def jF:=(BC (JC 16 9 0x6b16816216012212014214010))
def lq:=ai hA jF
def jH:Tabs:=((Index.flatten jF).map (aW true hA),[],[],[9,11,13,15,19,21,23,25],[0,1,2,3,4,5,6,7,8,10,12,14,16,17,18,20,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:aO true eg dy jH :=
  aF (ao hD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:Cf eg dy jG jH 9 8 24 lq:=af g9 kx (I _ _) (by decide +kernel)
def mI:cm:=K 19 0x7c4c8 16 1024 [0x2198765430]
def jI:=F Wd 95 ((U 128 73 [0x539d15fb5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lp:Lo eg dy 6:=by
  have f5:=S iz (nx:=B []) (nl:=0) (Z dy 4) rfl rfl
  have q5:L dy 5 jI:=(f5 jI (Y mI 9 16 [0xd980d591fbc]) (by decide +kernel))
  exact aj g9 q5 (by decide +kernel)
def da:=0x6e6e6e6e6e6e6e6e
def fh:List Nat:=[0,1,2]
def jL:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem gd:Bp da fh jL:=by decide +kernel
def hF:List ag:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:D fh da hF :=
  bO
def jK:=(BC [])
def lr:=ai hF jK
def jN:Tabs:=((Index.flatten jK).map (aW true hF),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:aO true fh da jN :=
  aF (ao hG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eI:Cf fh da jL jN 0 5 3 lr:=af gd ky (I _ _) (by decide +kernel)
def mJ:cm:=K 15 0x7914 128 585 [0x8a9d30d7ed77df]
def ge:=F Wd 95 ((U 64 85 [0xfe7]).take 2)
def ls:=(B ge)
def gf:=F Wd 95 (Y mJ 111 128 [0xb5863])
def lu:=(B gf)
def jO:=F Wd 95 ((U 128 73 [0x115fb5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:Lo fh da 4:=by
  have f1:=S eI (nx:=B []) (nl:=0) (Z da 0) rfl rfl
  have q1:L da 1 ge:=(f1 ge (U 2 512 []) (by decide +kernel))
  have e1:1 = ge.length:=by decide +kernel
  have f2:=S eI (nx:=ls) q1 e1 rfl
  have q2:L da 2 gf:=(f2 gf (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gf.length:=by decide +kernel
  have f3:=S eI (nx:=lu) q2 e2 rfl
  have q3:L da 3 jO:=(f3 jO (U 4 256 [0xb1]) (by decide +kernel))
  exact aj gd q3 (by decide +kernel)
def dz:=0x1aba1aba1aba1aba
def eh:List Nat:=[0,1,2,3]
def jQ:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem gg:Bp dz eh jQ:=by decide +kernel
def jU:List ag:=[(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
def hH:List ag:=jU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hJ:D eh dz hH :=
  (show D eh dz jU from ay (aw (m:=0x6402) gd jM (by decide +kernel)) (ay (aw (m:=0x2146) fe gE (by decide +kernel)) (bO)))
def jP:=(BC (JC 16 4 0x84214010))
def lv:=ai hH jP
def jS:Tabs:=((Index.flatten jP).map (aW true hH),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:aO true eh dz jS :=
  aF (ao hJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iA:Cf eh dz jQ jS 4 8 8 lv:=af gg kA (I _ _) (by decide +kernel)
def jT:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:Lo eh dz 5:=by
  have f4:=S iA (nx:=B []) (nl:=0) (Z dz 3) rfl rfl
  have q4:L dz 4 jT:=(f4 jT (U 4 256 [0xff90]) (by decide +kernel))
  exact aj gg q4 (by decide +kernel)
def dA:=0x1efe1efe1efe1efe
def ei:List Nat:=[0,1,2,3]
def jW:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem hK:Bp dA ei jW:=by decide +kernel
def jZ:List ag:=[(0x5555,4,[1,2,3],false)]
def hL:List ag:=jZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hO:D ei dA hL :=
  (show D ei dA jZ from ay (aw (m:=0x6420) gd jM (by decide +kernel)) (bO))
def jV:=(BC (JC 16 3 0x4614410))
def lx:=ai hL jV
def jX:Tabs:=((Index.flatten jV).map (aW true hL),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:aO true ei dA jX :=
  aF (ao hO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:Cf ei dA jW jX 3 11 5 lx:=af hK kB (I _ _) (by decide +kernel)
def jY:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lw:Lo ei dA 5:=by
  have f4:=S iB (nx:=B []) (nl:=0) (Z dA 3) rfl rfl
  have q4:L dA 4 jY:=(f4 jY (U 4 256 [0x2400]) (by decide +kernel))
  exact aj hK q4 (by decide +kernel)
def dB:=0x1eee1eee1eee1eee
def ej:List Nat:=[0,1,2,3]
def j1:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem fi:Bp dB ej j1:=by decide +kernel
def j4:List ag:=[(0xf0f0,4,[0,1,3],false)]
def hS:List ag:=j4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hU:D ej dB hS :=
  (show D ej dB j4 from ay (aw (m:=0x6142) d6 fk (by decide +kernel)) (bO))
def j0:=(BC (JC 16 4 0x2312210211))
def ly:=ai hS j0
def j2:Tabs:=((Index.flatten j0).map (aW true hS),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:aO true ej dB j2 :=
  aF (ao hU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iC:Cf ej dB j1 j2 4 10 6 ly:=af fi kC (I _ _) (by decide +kernel)
def j3:=F Wd 95 ((U 128 73 [0x9d15fb5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:Lo ej dB 5:=by
  have f4:=S iC (nx:=B []) (nl:=0) (Z dB 3) rfl rfl
  have q4:L dB 4 j3:=(f4 j3 (U 4 256 [0x55780]) (by decide +kernel))
  exact aj fi q4 (by decide +kernel)
def dC:=0x356fcfc0356fcfc
def ek:List Nat:=[0,1,2,3,4]
def j6:List (Nat × Nat × Nat):=[(0,16,17),(1,0,2),(2,0,4),(3,16,24),(4,1,17)]
theorem hV:Bp dC ek j6:=by decide +kernel
def j9:List ag:=[(0x55555555,5,[1,2,3,4],false)]
def hX:List ag:=j9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hY:D ek dC hX :=
  (show D ek dC j9 from ay (aw (m:=0x86420) fi hR (by decide +kernel)) (bO))
def j5:=(BC (JC 16 6 0x6b16812312212110))
def lA:=ai hX j5
def j7:Tabs:=((Index.flatten j5).map (aW true hX),[],[],[2,3,4,5,6,7,10,11,12,13,14,15,17,18,20,22,24,25],[0,1,8,9,16,19,21,23,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kD:aO true ek dC j7 :=
  aF (ao hY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:Cf ek dC j6 j7 6 18 14 lA:=af hV kD (I _ _) (by decide +kernel)
def j8:=F Wd 95 ((U 128 73 [0x539d15fb5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lz:Lo ek dC 6:=by
  have f5:=S iD (nx:=B []) (nl:=0) (Z dC 4) rfl rfl
  have q5:L dC 5 j8:=(f5 j8 (U 8 170 [0x2c689200000]) (by decide +kernel))
  exact aj hV q5 (by decide +kernel)
def bJ:=0x560c560c560cfc00
def db:List Nat:=[0,1,2,3,4,5]
def kf:List (Nat × Nat × Nat):=[(0,24,25),(1,8,10),(2,8,12),(3,2,10),(4,2,18),(5,2,34)]
theorem h6:Bp bJ db kf:=by decide +kernel
def ki:List ag:=[(0x5555555555555555,5,[3,1,4,5,2],false),(0x3333333333333333,6,[3,4,5,2,0],false),(0xff00ff00ff00ff00,6,[4,1,2,5,0],false),(0x2222222222222222,5,[3,4,5,2],false),(0x8888888888888888,5,[3,4,5,2],false),(0xa0a0a0a0a0a0a0a,7,[4,5,1,3],false),(0xaa00aa00aa00aa00,5,[1,4,5,2],false),(0x55550000,3,[3,1,2],false)]
def kj:List ag:=[(0xaaaa0000,4,[1,3,2],false),(0x555500000000,3,[3,1,2],false),(0xaaaa00000000,4,[1,3,2],false),(0xc0c0c0c0c0c0c0c,5,[4,5,3,0],false),(0x3300330033003300,5,[4,5,2,0],false),(0x333300003333,5,[3,2,0,5],false),(0xcccc0000cccc,5,[3,2,5,0],false),(0x33330000,4,[3,0,2],false)]
def kk:List ag:=[(0xcccc0000,3,[0,2,3],true),(0x33333333,5,[3,2,0,4],false),(0xcccccccc,5,[3,2,4,0],false),(0xcccc00000000,3,[0,2,3],true),(0xf000f000f000f00,5,[4,5,1,0],false),(0xff000000ff00,5,[1,2,0,5],false),(0xff000000,4,[1,2,0],false),(0xff00ff00,5,[1,2,0,4],false)]
def kl:List ag:=[(0xff0000000000,4,[1,2,0],false)]
def h7:List ag:=((ki ++ kj) ++ (kk ++ kl))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h8:D db bJ h7 :=
  (eV (eV (show D db bJ ki from ay (aw (m:=0x862a40) kE mK (by decide +kernel)) (ay (aw (m:=0x64280a) g9 lp (by decide +kernel)) (ay (aw (m:=0x82164a) hV lz (by decide +kernel)) (ay (aw (m:=0x642801) kO mV (by decide +kernel)) (ay (aw (m:=0x642811) kT m6 (by decide +kernel)) (ay (aw (m:=0x428061) gY lg (by decide +kernel)) (ay (aw (m:=0x641821) kJ mP (by decide +kernel)) (ay (aw (m:=0x12640) fe gE (by decide +kernel)) (bO))))))))) (show D db bJ kj from ay (aw (m:=0x14621) iY mx (by decide +kernel)) (ay (aw (m:=0x102640) fe gE (by decide +kernel)) (ay (aw (m:=0x104621) iY mx (by decide +kernel)) (ay (aw (m:=0x426018) hK lw (by decide +kernel)) (ay (aw (m:=0x421608) gc jw (by decide +kernel)) (ay (aw (m:=0x802406) fg g6 (by decide +kernel)) (ay (aw (m:=0x602418) gg jR (by decide +kernel)) (ay (aw (m:=0x12604) kM mR (by decide +kernel)) (bO)))))))))) (eV (show D db bJ kk from ay (aw (m:=0x16412) fe gE (by decide +kernel)) (ay (aw (m:=0x82406) fg g6 (by decide +kernel)) (ay (aw (m:=0x62418) gg jR (by decide +kernel)) (ay (aw (m:=0x106412) fe gE (by decide +kernel)) (ay (aw (m:=0x421068) gc jw (by decide +kernel)) (ay (aw (m:=0x801426) fi hR (by decide +kernel)) (ay (aw (m:=0x11426) d6 fk (by decide +kernel)) (ay (aw (m:=0x81426) fi hR (by decide +kernel)) (bO))))))))) (show D db bJ kl from ay (aw (m:=0x101426) d6 fk (by decide +kernel)) (bO))))
def kc:=(IC 48 (IC 16 (BC (JC 256 16 0x30285821298868482010184509380880006901)) (IC 16 (BC (JC 256 16 0xc0b045800a451921685a4521800968596023292229b8a850a040)) (BC (JC 256 16 0x463180450a8f21a28f212a8f2162b361128c21a2b061128c21628c212a21a121616111607140694531)))) (IC 32 (IC 16 (BC (JC 256 16 0x62451a620962199821682a215921b161452245611268212a786145126121451168296211)) (BC (JC 256 16 0x8c215a907080451aa0450a421942098b221aab220a85401aa5400a2019200945621a45620a62450a))) (IC 16 (BC (JC 256 16 0x88212a8e212a68b9688968a9686920212a202921672a67294619460940212a22594029b0450a)) (BC (JC 64 2 0x8f458a2886a)))))
def lI:=ai h7 kc
def kg:Tabs:=((Index.flatten kc).map (aW true h7),[],[[],[4]],[10,11,12,13,14,15,18,19,25,26,28,30,34,35,41,42,44,46,50,51,57,58,60,62],[0,1,2,3,4,5,6,7,8,9,16,17,20,21,22,23,24,27,29,31,32,33,36,37,38,39,40,43,45,47,48,49,52,53,54,55,56,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:aO true db bJ kg :=
  aF (ao h8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dc:Cf db bJ kf kg 98 24 40 lI:=af h6 kH (I _ _) (by decide +kernel)
def iG:cm:=K 129 0x1ead3227cf264e49e4c9c993e4c9c1ba0 128 585 [0x5ca780bd08701e346739fc5c8c19315680f9b324c4850406f55a94a8cb9119f3d76e97ae5ab149a30488901420386080f16faed7080acab1df]
def iF:cm:=K 197 0x1f36b646b8875f264e4c6162eba3134ae8e49afaa425ae8e44 128 585 [0x402e24b39158a74613252bdc33bb72bcd14006d6a52a44688fdebb72ddb2d2d5581d2e1c181a08023c286e0cc6b825da741862724a073e80c48ae58acfdf54251de32630d9b6847a43c2c11c1056a494d1e2c3693c99a]
def gh:=F Wd 95 (Y iG 111 128 [0x5ab74f670f676659e1ec91ec3075eba])
def lJ:=(B gh)
def gi:=F Wd 95 (Y iG 111 128 [0x166d30f66930f66e30f66a30f66db87b367f66bd3fb354861ecd370f66eb87b38ae1ecd50187b35ec71ecd785c3d9aa3d0f772e87bb87419af6d066e538335eb4,0xfbd6e9ed5ba1a128ecd9fd996c1ecd838f6681c7b37dc3d9aee11ccd9d9a2cf0f])
def lK:=(B gi)
def gj:=F Wd 95 (Y iG 111 128 [0xfdd9aa0f66e030266e4b87b373e87b3731c15d9aa3d02bbb8743d9b9b4099b9ce1ecdc5a1ecdc9a1ecdc9c99aa0d0bb3719c3d9b9d43d9b8d43d9b84e1ecdcb4,0x125b2beb457d64afac15727bb13ed8853ca6abdcd295139852af66c6cfecd169c99a879fd9bcd3fb359b0793fe2bb35e05766d302bb349815d9b8c0aecd461e4,0x12bbd6e91df5d2bc9e1c4ff6])
def lL:=(B gj)
def gk:=F Wd 95 (Y iG 111 128 [0x1f27fde5f1077c5ed7215dd8857b66a8aecd8d9caecde69caecd66c05766a80aecdcfa05766e6382bb3716815d9b9340be2bb3706815d9b9d40aecdc6a])
def lM:=(B gk)
def kh:=F Wd 95 ((U 128 73 [0x2bd39d15fb5]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lH:Lo db bJ 10:=by
  have f5:=S dc (nx:=B []) (nl:=0) (Z bJ 4) rfl rfl
  have q5:L bJ 5 gh:=(f5 gh (Y iF 98 128 [0xd1a3468c4711c468f1988fffbfa37f63caa3b2d1c5ee186186188e2388d1e5e23861b0c37f7f51d9687464321861b0c37f65861861a397928d1bffd]) (by decide +kernel))
  have e5:5 = gh.length:=by decide +kernel
  have f6:=S dc (nx:=lJ) q5 e5 rfl
  have q6:L bJ 6 gi:=(f6 gi (Y iF 98 128 [0xc30d5554e2271129e201388aab554e6e9cdde22cb56ad369b2cbfb416d108a21111c4711a3c6623ffefe8d08bfa8eca8d1d851d468d1dcdbe328d1d468e011d,0x648815555556664b334c94d581aab020929b02099b99b0430c30c30c30d1a3472f468c3f861861861fe5ff97fd1fd1861861861cbc30a3861851c30c30c38fe1,0x187b08ec23b9df7df320bde3b46fbefbbddef18ef99ef99ec1df7dd55b552d92a50743b716ff0ed55aaa1d97f6feaaa92d79124a861da92a492a599956640257,0x1950009482580b780de0204b9904516308da36955039907320b7b007dc3022494648648112628d1a325fd911c0881124ee7fba3422d8112f7fee77df78bde5dfb,0x6e03a1d0e8743fc30fe187fff97ffffffe597862872ffffff47f461868e5fe547e5f2a38fffffc30e038bffffffffffffab6a9b69aaaa05b7f6aad55050596ca,0x7b9df7dc3522da290901defb0ef61f61f61f61f61f77bf87df33da4768df60efbec010ed0c38adc9b0c0100438ada0218020087936c0680b0160340620e87401,0x43ec3ee186c362488ac572f97861cbc546da3468c30d1cba4514848a21877fffe5fb48ee8f78f7ee1a916d14848bdfffdf70f7feffdffbff61deffd847691da3,0x37bb17755dd5778ef1dbfb7f756d7edfd5554b64a95020aaf020ef77fdd57755d87d87d87dceeadad7b75eaaa92b52aaaa4924b5d2483bdd8bbaaeeabb0fb0fb,0x654a891cb5e1c83bddff755dd5761f61f61f73bab6a9b69aaaa96c88dc46e528d822360bdd8bbaaeeabb0760ef80f73bab6b5ede66aaa9f6bdef7bdef7ebbdf8,0x64864328d1cbca30fec30d861bfbfbfb2d108a211462388d1c468e0188e23470c4711a380623468e51fd1fd1a21100fc211a39f88d1a39f88eadafdbfaaaa96c,0xdff78c7784bbc778edfdcee186c37ff2fdfdfe5e1872f3f6d19219467ca8fca51c5eeffbfffb862effdffbff73b8618716f0e5e1b0d8618618618623b726f0a3,0x3124b5e258bddff755dd5761f61f61f73bfdbfa6da69a69a623b51c88e2394a304478bddff6007608bb0760ed1f73bfdbffda1090424112d91f1f1efc663f17b,0x1a64a6aaaa492a233291994a32088c80ccc9102aaaaa8cc80cc81199119aab6abf6feaaaa5b23e3e3dfaf1f8b8b726ffc5aab5571715f65ab6bf6feaaaa5b254a,0x718c3def7fff6a5ffdb4a492497e5af91f1f1efc663f1716e6dff8b8c5c2571715f65ab6a9b69aaaa96c8c4462252c4023100b6fed55aabb37766eb11654664a,0x91091109265a6da6d33c97a9ba9b4932f7bdef7bde443def7bca6defc63184ce318220884b18]) (by decide +kernel))
  have e6:31 = gi.length:=by decide +kernel
  have f7:=S dc (nx:=lK) q6 e6 rfl
  have q7:L bJ 7 gj:=(f7 gj (Y iF 98 256 [0x1af1bfff7171c7efefff6a5ffdb4a54a54fdf1f5f23e3e3df8cc7e2e2d62dff8b8c5c2571715f6503ea4f7da7bee34bdefaffbe32f7bebdf1e77c3ebee387d7d,0x39fa6abe7e067eabc7ea8fd4c7eabc7e7be633f633f7eaaaffff2fdfdfebd56bcfda9495129f24be512fdb7f7e1da8a8743a1d96aac5ffd3ffdf97e9af80a08f,0xf212e104bf2111db11d643d5670783c1ee759dfd58f82082a6c91d66cd39fc830397eb3b1b188eb3b1123b52953669abcd9f23e3e3df578fc6d88ec63612d8d8,0x1a5ed2f71b30b75d75d75d6dba4da4cb5ad7a4d0c88644b664510c8db65af2d7ae6f5cde3234d98f7859d0d0d34d34d34db6d66b623648ec46cd559e76e79ae42,0x184212d90f0f0e71787fdb7f610b085fdfd3d9423d85ad54fa9a7dfb4e7d06057efdc5c53dbb5bb586378dc2ed618de3672cafc8397232b9cadb61fa5e97b4bd,0x10eb56c715ab55556bd3af4d5553def7d3def7bdef7bf5defc63188b15555558c630f7bdf13deffbdefa7be97bdfaef7bdef7b9ef87bdefc70f7bdf0b61fb7f0,0xc3db6c297b8dc2d2f697b4bd94f4f7108f6dd75d75d75b6d6d4476235555cedcf35cd72738bf270f6c47556aac1e0f07b9c46b5555355b5eab3f9ac0e5fa477,0x3fd7aaaa4bff4aaaa92492d74920c30c30d9378830eaaaaa830c30c30c30e2aaaaaa6aab5eaa9f5540a7d38ee1d555638aaaabb5bb586378dc2ed66370f0e717,0x6e3249c73cb1cf2c7463c78e1211977b309273cce64e649249173818be0673cce64e56b5ad6be064e0673cce64e57c0ad7c0d125be06819b19ba3f555555aff,0x1d8d8c0d52254c94d3554824894a7bea3df297823c1891a7700315490300c01f23d2809f808f7be900252004aa80062630096b3ef6cf2a09c77963c78ee3b8ee3,0xed64e4e4e62f276da4934985269367653d3dc423db75d75d75d6db0da14ed4d34d34cda47c7ca5e08f06d88e063621b1b19fa6081a00ad4006a400d480180080,0x6161f0c3a1d0e8752922a64a69a69a7ef808f808f8997ca5e08f06244c8018061ab70601803e47bdf1320a94004a40094801000800626300976b76b079b83cdd,0xd525af8a58e2936ee1c41b86eddbe38861e21eb86cfb8695985ab615a16ac3456ebc36bd8ac342aa195ed39432562b0d0aa39657c4e58e5739456d8a8762a1d,0x56bc6b5e3271938e78e78c2a1572dc285b76badd76badcb5ad776badd1717020aaf02b8ee3b8ee35af1ad78d963658d96398ea2a8b1d78b5f5eab5dab74a2492,0xebadd76badcb5ad776badd2f29794b779512f2b8ee3b8ee35af1ad78e8c7463bcb1cc67a7ae7b847b6ed75baed75b96b5aeed75ba739ce739a0673b8ee3b8ee3,0x1fdc7fb8ff71fff8ee5163fe3fe30ce398e1615d77b30b6ed75baed75b96b5aeed75ba2e2e06ce481872b8ee3b8ee35af1ad78d963658d96398e1615d37b30b6e,0xfe91d033033310ce3033ffdfdfdfdfdffedca2bfbfa19b2fefee3ffdb72bae5aa4bea92f77ee23a91d7f74572b945433b066e897b625f40cc0ccc4338c0cfee3,0x38c51629962dfff76dd32d3bc512671c71c71c71c7ed9bfe2fb86edfbff1fe3f68dfe99ffedcae56e57e477efe91d8fefefc8efdfd23a2b95ca2819b43308efd,0x694aaa94cbdef7bdef7be9ef7bdfd36f7a65ef7fdef781efc697bdef80dca6def7bdef7e318c26718c55258c63187bdef7bf0fc3def64de2fbbeff8b1c7f8ff1,0x1baebaebadb6813744dc289ba26ed9165b6d86d023b530a614cda47c7c7bc5e3eaefd08fd51fa98fca578fcf7cc6d88ec63621b1b19fa67ec6c67ea4a92e9ba62,0x33ef8947c7be3df00c781f128f7d47be98f7c031ef7be631891db74ce318c63096318c61f23defc4c47beed6ed6ddbb76eed65912c896ec8a25907a7b8847b6e,0x356bb6dacab2acacb5b42c9f40e723b1185540fa93c47a773b73cd727067f20e5fb939c5f9391db11d00f5436311d8c7c1e0f07b9c9252249403252952952f8f,0x1492aa48113d2044f4b5d21248484a20fe1c5f883aa883c62c0714580dc37892220d203d70d2034aed4f4f7108f6dd75daad6b5eb75dac5c5eb7439c5e1edb56b,0xbcf8fa777b27da6d349a6d34996b5ae6d349a51128896e88a2511b6db6cb5e5af2cde59bd4469aabfffd55557fff488bf17f5f5eab5d222a75e28a9d7892ffd2,0x1fdc5fdc53d842c217f7f4f65a8c7bfea547dde2a95253defa64a5977aa6aa54c6a9aaaaa924a04a8f7d3df297823c1892206358aa951d37a05555555601803e4,0x15af59dace39f2d6b5f3b73b9e772be57c9ce2fc9f6db32d9965af2d799665996e77cf616c2ac0f473dfdbf3da4e1e47a6c21084b602be023ec3c3c39c5e1ff6d,0xcf49cd27272731793db6c4ec4e249c4c31389d3d31f3f63573ed369a4d369a4d6eddbb73699f23f47c7cb6fa23f6db6da8c6c4363633f4c7c7d8d93ecbd9796b,0x1b8afb29f56c489f6ada158f5588ec44f8f11f42aa1cedce3f3c9f735c9f939c5f9391db11db6d00f5430783c1ee71f036211f60b60b4243e0b6a749a14c299b4,0x64a95123ebc3876dfdc6b16ad575de83b556aa8743a1d9415f414f616fe800b54e0a6da6900282d20a69a6904b4f00091f1f297823c16dfdc505c505062e22b8,0x36207edfd200505a414db4d34d34801011f7ef91f1f297823f106282e2bd6e00505b7f418b88ae2e2becb57f6afed55bfaaaafdbfd7aab569aaaaa96c047daaf,0x124926739cebf6aaaaaafea99b7ad7aab571aa6bf6feaaa9af7a047daaf9bd3e4b64a95124b5e258d62d5aaf7bd0743a1daefbfc3b556aa8743a1d95efb4005a,0x9ce73c06e11ce715c215c215ce2b9c208208e739d92e2b8ae1b9ce739ce739ce62bce739ccc0ce64924924924924922b8ae1b249]) (by decide +kernel))
  have e7:45 = gj.length:=by decide +kernel
  have f8:=S dc (nx:=lL) q7 e7 rfl
  have q8:L bJ 8 gk:=(f8 gk (Y iF 98 256 [0xe238f8f993708fb423b05349a6d3498376ecdb0a727a7349a4e4e4e75793c4ec4edb6249c486f1389d3d3513c7d3c7d3d5793cb93d6e4f55e4f4e709d3c4e9e,0x15ad7820b417ac8588e0b7ffacad767923b59e773cee57c85cfcd85f37c85b6db6d65965d9ccb32ccb7396bc7dfd671f041056ec91d66cdbd3e68d4733d671389,0x1d0b0a7d76a7dfbfa7d0842176a7c7a7a7d0f0f0e71787b6d3dfdfd3d842c217f7f4f65c7e7a73d855e5d3eb74fbf6de9da35167bf49a4d3db3ace65dec91d82,0x673824ce7398566010444885c88439011c238b9e0717e41f902e70bff0b91f8419f7e47f91fe41c5c5cf8e2d1bfe0781fe7f9ce739fe7f9c23d68dfe7a7b76a7,0x2b5ad615b0ad9ed9edad6b5ce739ce739ae739ce739ce6819cc9249249249256b5ad6b2492499ce730a7398539ccf39ccf39cd739db9ce6819ce739cddb72673,0x773b9e772be57c9ce2fc9f6db32d9965af2d799665996e7576e12f2f436f657978ebcb5aedad7902b5e9f2bd4733d45bb25e5e824af2f1ce73b4ee11ce75ad6b,0x15c9ce5b9d12739e673273412b586e82682689c930a512af2887944179449ce76e8a25ba288b5ca2826124d10f8f9ab7b27d97b2ceb5ad6bd676b38e7cb5ad7ce,0x67b6db6d41389862713a7a6abdc2a351a1f7abd1a8d39e850bcba28d6e8a35ba28d45128c4e275185e0bc6fdeae2f24e799cc9cce799cc9cdb5aedc924922e73,0xad681b21b2036601b8a01b5ac3681821b830436c880b2b2ca2650830593282c902c9bb7641b3e3e70deae7da6d349a6d349addbb76e6d0f39449e939396e744,0xccf39ce89ce0db9ce738edcc0ce739ce732492492492492495ac364924924ce739ce64cc99ce729bd967de0e9bd06ee7bc505d95d95c170b281203660818a081,0x1d25793d39cdb6c4ec4e249c4c31389d3d34f1389d3c739cef9b84739d612c259d670ad856cf6cf6c36b5db9ce739ce739ce735ce739ccc0ce614e730a7399e73,0x7939c5f93edb6db41965c31388e271f32ccb32dce3e3e7ddc23ed369a121f4da69342dc2dcda4f4e1e724e4e4e62f273db853d3d11b853d3d44f424f2e4f5b93,0x15d0b5ad6b5ac9a09a2724cf8fa037227d97b4178e73ad731b847c7d13b913e3e5af40e7b3b593e3c47d05ae07d6cf11edee76e71f9e4fb95f27a34f9a399e,0x5719b7b2b8b961b84b8b927bc171720f73ae4e799cc9cce739cf3399396ddd76d6b8b90576d6b5ad7249248ba22e4e6b9ce5b9d12739e6732730564ad7171df7,0x1a7a7b0bb847a93611ef20e7b76badcbb03ace7b76badc7b6cfa573dbb0842176badd459ca24ec3c3c39c5e1edb6db49bfa4d3d842c217f7f4f65848484decc24,0x6cb453da29e9e9ec56f573db39dbcf357451574f4736f379e6dba28b45b74736f36eddbb764b4512893a79c939396e7449db69368a4da2db6d04d262a4d26cec,0xd5d0ac2c2c5ef6616ae16ad756b5ad6ba75aed9b3502b5d5db6b3da75ad6bb25a24eaece4b645c5c0d9d030f6db0564d5d5d78dd6cad656b2ab5d5aeb2acab2,0xd23b1fdbbfb6fffa4711dfa477efe91d14211512768b382f4f85f1ed5f056af42d0f0f313e30f07e4dfd26bcefffdfdfdfdfdfdfdfdfdffec22bfbfa7b2aed9,0x9e4773c56e77ddce2e781c5f13e22e7c7fffbd6ffc4f8ff1fe27c7f0839ef8ff1fe27171739cf420acaee17eb46ff3d85dc23d5c3f5762fc291d0dfb677ed9,0x18cddff76fdda7784ddf37c71c71c71c71c717bdf1c71c7174df1c71c71c71c7195dd26ff0fc226adcf25bc22f78406e7c7ffc713e3fc7f89f184311738b9dc37,0x16cdd8f78dde0b7c71c71c71c7172dd8b7]) (by decide +kernel))
  have e8:19 = gk.length:=by decide +kernel
  have f9:=S dc (nx:=lM) q8 e8 rfl
  have q9:L bJ 9 kh:=(f9 kh (U 256 64 [0x8673726f7a6384806776716d0e0e0e0e0e0e0e0e0e0e0e0e7c62837f6975706c68666e6b0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e0e6a0e0e0e0e0e0e0e0e0e,0x7877656474]) (by decide +kernel))
  exact aj h6 q9 (by decide +kernel)

def raw:Nat:=6200425397965618176
def wit:Circuit:=⟨[⟨.or,[5,4]⟩,⟨.and,[3,0]⟩,⟨.and,[7,6]⟩,⟨.or,[2,1]⟩,⟨.not,[2]⟩,⟨.and,[9,8]⟩,⟨.and,[10,6]⟩,⟨.or,[12,3]⟩,⟨.or,[9,8]⟩,⟨.and,[14,13]⟩,⟨.not,[11]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (jk raw) 12 :=
  ⟨wit,legal,by decide,fy legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jk raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dq (T:=raw) (Tp:=bJ) (V:=12) (p0:=18) (p1:=22) (p2:=30) (p3:=31)
    (by decide +kernel) (by decide +kernel) h6 lH h hlt
end PEqualNP.Outside.V_meta_129080__k12

theorem PEqualNP.Outside.V_meta_129080__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6200425397965618176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6200425397965618176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129080__k12.upper, PEqualNP.Outside.V_meta_129080__k12.lower⟩
