import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129100__k12
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dl:aK:=BitVec.allOnes 64
def ga (a:aK):aK := ~~~a
def bA (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dl
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dr (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem ft {u d} (h:aL u d) (a b:aK):bA d a b = bA (dr d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dr,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem hK {u d} (h:aL u d):aL u (dr d) ∧ dr (dr d) = d:=by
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
private lemma dz {u aD k S} (h:Live u aD k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma hU {u aD k S} (h:Live u aD k S):S.card ≤ k + 1:=by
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
private lemma bo (i):bit i dl = true:=by simp only [bit,dl,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cm (i) (a:aK):bit i (ga a) = !(bit i a):=by simp only [bit,ga,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aK):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cu (u:Bool) (a:aK):aK:=if u && bit 0 a then ga a else a
theorem h8 (a:aK):cu false a = a:=rfl
theorem ky (a:aK):bit 0 (cu true a) = false:=by
  cases h:bit 0 a <;> simp only [cu,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cm,Bool.not_true]
theorem gr {u} {a:aK} (h:bit 0 a = false):cu u a = a:=by simp only [cu,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem jL (a:aK):ga (ga a) = a:=by simp only [ga,BitVec.not_not]
theorem g6 (a:aK):cu true (ga a) = cu true a:=by
  cases h:bit 0 a <;> simp only [cu,cm,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,jL]
theorem gu {a:aK} (h:aJ (ga a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gw {u} {a:aK} (h:aJ (cu u a)):aJ a:=by
  unfold cu at h
  split at h
  · exact gu h
  · exact h
def bT (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aK):bit i (bT d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bT,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bT,bit,ite_true,BitVec.getLsbD_or]]
theorem h9 (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cu true (bT d a b) = bA e (cu true a) (cu true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cu,bQ,ha,hb,bX,cm,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bT false) dl
  | .or=>xs.foldr (bT true) zero
  | .not=>ga (xs.headD zero)
  | _=>zero
def bN:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cJ (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cu u v)
private lemma fu (a:aK) :
    bA 0 a dl = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dl = dl ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dl a = a ∧ bA 1 dl a = dl:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bX,ba,bo,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jK:ga zero = dl ∧ ga dl = zero:=by decide
private lemma cP {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dl ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dl
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cI (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bA d a b
private lemma gC {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dl ∧ b ≠ dl) :
    aS w (bA d a b) ∨ cI u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dl:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fu a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fu b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cP ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cP hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dM (a:aK):cu true a ≠ dl:=by
  intro h
  have:=ky a
  rw [h,bo] at this
  exact Bool.noConfusion this
theorem eM {u w a b} (d:Bool) (ha:cJ u w a) (hb:cJ u w b) :
    cJ u w (bT d a b) ∨ cI u w (cu u (bT d a b)):=by
  cases u
  · have e:bT d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gC (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cJ
    simp only [h8] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=h9 d a b
    unfold cJ
    rw [eq]
    exact gC e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dM a,dM b⟩)
theorem bU {u w} {v:aK} (h:v = zero ∨ v = dl):cJ u w v:=by
  refine Or.inr fun hp => ?_
  have:=gw hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c6 {u} (w:List aK) (i:Nat):cJ u (w.map (cu u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bU (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jO {w a} (h:cJ true w a):cJ true w (ga a):=by
  unfold cJ
  rwa [g6]
def aU (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma io (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aU g = false) :
    cJ u (w.map (cu u)) (gv w g) ∨ (aU g = false ∧ cI u (w.map (cu u)) (cu u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cJ u (w.map (cu u)) ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dl)) ∨
      cI u (w.map (cu u)) (cu u ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dl))):=by
    have unit (v:aK):bT d v (if d then zero else dl) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bo,Bool.and_true];simp only [ite_true,bQ,ba,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bU (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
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
          exact eM d (c6 w i) (c6 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bU (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jK]))
    | cons i l=>exact jO (c6 w i)
private lemma eN {u aD} {w:List aK} {z:aK} {k S c} (h:Live u aD k S)
    (hz:aS w z ∨ (c = 1 ∧ cI u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aD k' S' ∧ ∀ a ∈ S',a ∈ w:=by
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
private lemma jS {u aD} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aU g = false)
    (hp:aJ aD) (hout:aD ∈ (bN gs w).map (cu u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aU g) ∧ Live u aD k S ∧ ∀ a ∈ S,a ∈ w.map (cu u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aD},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=io u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cu u)) (cu u (gv w g)) ∨
        ((if aU g then 0 else 1) = 1 ∧ cI u (w.map (cu u)) (cu u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eN ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aU g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma ii (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma kD (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,ii]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bo _
    | cons a l ih =>
      change bit i (bT false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact ba _
    | cons a l ih =>
      change bit i (bT true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (ga zero) = !false
      rw [cm,ba]
    | cons a l=>exact cm _ _
private lemma eY (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,kD i g w (hg g (List.mem_cons_self ..))]
abbrev az (R:Type):=R → Bool
def fs {R} (a:az R):az R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:az R):az R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dq {R} (d:Nat) (a b:az R):az R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fs b) else aH false (fs a) b
def ao {R} (a:az R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:az R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def dT {R} (xs:List (az R)):Nat:=(xs.map bM).sum
def H {R} (u:Bool) (kC:List (az R)) (v:az R):Prop :=
  v ∈ kC ∨ ao v ∨ (u = true ∧ fs v ∈ kC)
def eh {R} (u:Bool) (kC xs:List (az R)) := ∀ a ∈ xs,H u kC a
def Reach {R} (u:Bool) (ai:List (az R)):Nat → List (az R) → Prop
  | 0,b=>b = ai
  | p + 1,c => ∃ (op:Bool) (ac:List (az R)) (a b:az R),Reach u ai p ac ∧ H u ac a ∧
      H u ac b ∧ c = aH op a b :: ac
theorem Reach.start {R u} {ai:List (az R)}:Reach u ai 0 ai:=rfl
theorem Reach.two {R u} {ai:List (az R)} {p ac a b} (op:Bool) (h:Reach u ai p ac)
    (ha:H u ac a) (hb:H u ac b):Reach u ai (p + 1) (aH op a b :: ac) :=
  ⟨op,ac,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ai:List (az R)} {bf : ∀ p ac,Reach u ai p ac → Prop}
    (start:bf 0 ai Reach.start)
    (two : ∀ {p ac a b} (op:Bool) (h:Reach u ai p ac) (ha:H u ac a)
      (hb:H u ac b),bf p ac h →
      bf (p + 1) (aH op a b :: ac) (Reach.two op h ha hb))
    {p ac} (h:Reach u ai p ac):bf p ac h:=by
  induction p generalizing ac with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ac,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (qU:Bool) (x:α) (xs:List α):=if qU then x :: xs else xs
def Run {R} (u:Bool) (bw:az R):Nat → List (az R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:az R) (ak:List (az R)),aL u op ∧ (a :: b :: ak).Perm zs ∧
      Run u bw s (dq op a b :: aI ka a (aI kb b ak))
theorem Run.stop {R u} {bw:az R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:az R} {s:Nat} {xs zs:List (az R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ak,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ak,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:az R} {s:Nat} {a b:az R} {ak:List (az R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bw s (dq op a b :: aI ka a (aI kb b ak))):Run u bw (s + 1) (a :: b :: ak) :=
  ⟨op,ka,kb,a,b,ak,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:az R} {bf : ∀ s ws,Run u bw s ws → Prop}
    (stop:bf 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bf s xs h → bf s zs (Run.perm p h))
    (two : ∀ {s a b ak} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bw s (dq op a b :: aI ka a (aI kb b ak))),
      bf s _ h → bf (s + 1) (a :: b :: ak) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bf s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ak,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cj {R} (a:az R) (xs):dT (a :: xs) = bM a + dT xs:=by simp only [dT,List.map_cons,List.sum_cons]
theorem et {R} (a:az R) (xs) (k:Bool):dT xs ≤ dT (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:az R} (h:ao a):ao (fs a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ch {R} (a:az R):fs (fs a) = a:=by funext r;simp only [fs,Bool.not_not]
theorem fv {R} (a:az R):bM (fs a) = bM a:=by
  have:ao (fs a) ↔ ao a:=⟨fun h=>ch a ▸ bO h,bO⟩
  by_cases h:ao a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ao (fs a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {ac:List (az R)} {a} (hu:u = true) (h:H u ac a):H u ac (fs a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ch a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem ek {R} {a b:az R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem el {R u} (op) {a b:az R} {ac}
    (h:ao a ∨ ao b) (ha:H u ac a) (hb:H u ac b):H u ac (aH op a b):=by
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
theorem bk {R u} {ac v} (w:az R) (h:H u ac v):H u (w :: ac) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gc {R u} (ai:List (az R)) {p ac a b} (op) (hp:Reach u ai p ac)
    (ha:H u ac a) (hb:H u ac b) :
    ∃ q ay,Reach u ai q ay ∧ H u ay (aH op a b) ∧
      (∀ v,H u ac v → H u ay v) ∧ q + bM a + bM b ≤ p + 1 + bM (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ac,hp,el op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bM,ca,cb,ek op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bk _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem d1 {R u} {ac:List (az R)} {d a b} (hd:aL u d) (ha:H u ac a) (hb:H u ac b) :
    ∃ op x y,dq d a b = aH op x y ∧ H u ac x ∧ H u ac y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fs b,rfl,ha,bz hu hb,rfl,fv b⟩
  · exact ⟨false,fs a,b,rfl,bz hu ha,hb,fv a,rfl⟩
theorem fw {R u} (ai:List (az R)) {p ac a b} (d) (hd:aL u d) (hp:Reach u ai p ac)
    (ha:H u ac a) (hb:H u ac b) :
    ∃ q ay,Reach u ai q ay ∧ H u ay (dq d a b) ∧
      (∀ v,H u ac v → H u ay v) ∧ q + bM a + bM b ≤ p + 1 + bM (dq d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d1 hd ha hb
  rw [e,← cx,← cy]
  exact gc ai op hp hx hy
theorem c9 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dx {R u} {bw:az R} (nc : ¬ao bw) {s ws}
    (h:Run u bw s ws) (ai:List (az R)) {p ac}
    (hp:Reach u ai p ac) (hs:eh u ac ws) :
    ∃ q ay,Reach u ai q ay ∧ H u ay bw ∧ q + dT ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ac with
  | stop=>exact ⟨p,ac,hp,hs _ (List.mem_cons_self ..),by simp only [dT,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have ip:eh u ac _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp ip
    exact ⟨q,W,hW,hv,by simpa only [dT,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b ak op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fw ai op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:eh u T (dq op a b :: aI ka a (aI kb b ak)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c9 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c9 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dR:=et a (aI kb b ak) ka
    have hlen' := et b ak kb
    rw [cj] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cj,cj]
    omega
def af (a:aK):az aT:=fun r=>bit r a
def bL (f:az aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bi (f:az aT) (r:aT):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cg (v:aK):bL (af v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bi (af v) ⟨j,hj⟩
theorem en (f:az aT):af (bL f) = f:=by funext r;exact bi f r
theorem kA (a:aK):af (ga a) = fs (af a):=by funext r;exact cm _ _
theorem g7 (d:Nat) (a b:aK):af (bA d a b) = dq d (af a) (af b):=by
  funext r;simp only [af,bX,dq];split_ifs <;> rfl
theorem fB {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cF {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aI k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c7 (k:Bool) (a:aK) (l:List aK) :
    (aI k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bY (a b:aK) (U:Finset aK) :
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
theorem fy {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (af T) k (v.map af):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ak:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aI kb b ak
    let tail:=aI ka a mid
    have er:ak.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ak:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ak:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ak.Nodup:=Finset.nodup_toList _
    have bm:=cF kb b ak hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cF ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b ak)).toFinset = U
      rw [c7,c7,er]
      exact bY a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aI ka a (aI kb b ak)).map af) at progress
    rw [List.map_cons,fB,fB,g7] at progress
    have perm:(a :: b :: ak).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem ib (f:az aT):bL (fs f) = ga (bL f):=by
  rw [← cg (ga (bL f)),kA,en]
theorem fY (d:Bool) (f g:az aT):bL (aH d f g) = bT d (bL f) (bL g):=by
  apply aX;intro r;rw [bi,bQ,bi,bi];cases d <;> rfl
theorem cd {u} {ac:List (az aT)} {a} (h:H u ac a) :
    cJ u ((ac.map bL).map (cu u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bU
    cases b
    · exact Or.inl (aX fun i=>(bi _ i).trans (ba i).symm)
    · exact Or.inr (aX fun i=>(bi _ i).trans (bo i).symm)
  · have:=ib a
    refine Or.inl ?_
    rw [← g6,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ef {u} {ai:List (az aT)} {p ac}
    (h:Reach u ai p ac) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ac.map bL).map (cu u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ai.map bL).map (cu u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ac a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fY] at sub
    have rep:=eM d (cd ha) (cd hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eN (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aK):Bool := !(bit 0 a)
theorem g5 {u} {w:List aK} (h:w.all aW = true):w.map (cu u) = w:=by
  have e:w.map (cu u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gr (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gx {u} {ai:List aK} {p ac T} (hp:aJ T) (nT:aW T = true) (nR:ai.all aW = true)
    (h:Reach u (ai.map af) p ac) (hit:H u ac (af T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ai:=by
  have hm:=cd hit
  rw [cg] at hm
  unfold cJ at hm
  rw [gr (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ef h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ai.map af).map bL = ai:=by simp only [List.map_map,Function.comp_def,cg,List.map_id']
  rw [e,g5 nR] at hs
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
        exact hd (by rw [bX,bX,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem dj {u T k S} (h:Live u T k S) (ai:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ai) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ai,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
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
    · rw [bX] at hp hn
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
def kK (u:Bool) (ai:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ac,Reach u (ai.map af) p ac → H u ac (af T) → L ≤ p
def al (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dm (T:aK) (ai:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ai,v ≠ a → bit r v = bit s v
theorem ds {u ai T L} (hp:aJ T) (nT:aW T = true) (nR:ai.all aW = true)
    (essential : ∀ a ∈ ai,dm T ai a)
    (noRun:al u T L ai.toFinset):kK u ai T (L + 1):=by
  intro p ac h ha
  obtain ⟨k,S,hk,run,hs⟩:=gx hp nT nR h ha
  have he:ai.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dj run ai a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bS {v:aK} (hv:aJ v) : ¬ao (af v):=by
  rintro ⟨b,h⟩
  have hr:cJ false [] v:=by
    apply bU
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bo i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def fp (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gB (w p:Nat):fp w p = w.testBit p:=by
  unfold fp
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fq (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem aE (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cC (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem kx {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cc (w p:Nat):fq w (Nat.pow 2 p) = w.testBit p:=by
  unfold fq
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
    rw [kx hnz];rfl
theorem ie (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aX;intro r;rw [bX,aA,aA,aA]
  by_cases h0:o = 0
  · subst h0;exact aE a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [kx h0,kx h1,kx h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem ij (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem mT:W bB = dl:=by
  apply aX;intro r;rw [aA,bo];revert r;decide +kernel
theorem kL {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bg (R:List Nat):List aK:=R.map fun i=>W (xN i)
def hF (u:Bool) (R:List Nat) (T L:Nat):Prop:=kK u (bg R) (W T) L
def bn (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bg R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev nX (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bg R).Nodup ∧ (bg R).all aW = true ∧
  (∀ a ∈ bg R,dm (W T) (bg R) a) ∧ aJ (W T)
theorem bP {T R E} (h:bn T R E = true):nX T R:=by
  simp only [bn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bg R,dm (W T) (bg R) a:=by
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
      · intro hh;rw [hh,ba,ba] at hd;exact hd rfl
      · intro hh;rw [hh,bo,bo] at hd;exact hd rfl
theorem n6 {u T R E K} (hB:bn T R E = true) (h:al u (W T) K (bg R).toFinset) :
    hF u R T (K + 1):=by
  have b:=bP hB
  exact ds b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eR : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bA d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem ep {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem hJ {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aJ (bA d a b) → (bc ws a b d ka kb).length ≤ cap →
      al u T (cap - 1) (bc ws a b d ka kb).toFinset) :
    al u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bA d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dz tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ak:=(ws.erase a).erase b
    have er:ak.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ak = (ws.erase a).erase b by rfl,ep (hn.erase _) b,ep hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aI ka a (aI kb b ak)).toFinset = U:=by
      rw [c7,c7,er,he,her]
      exact bY a b U
    have rn:ak.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ak:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ak:=(hn.erase a).not_mem_erase
    have nk:=cF kb b ak rn br
    have ax:a ∉ aI kb b ak:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cF ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aI ka a (aI kb b ak)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=hU tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fj (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (ak:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (ak.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def be (ak:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ak else ak) else bif kb then b :: ak else ak)
theorem d3 (ak:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((be ak a b z ka kb).map W).toFinset = (bE ak a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gg (ak:List Nat) (a b z:Nat) (ka kb:Bool) :
    (be ak a b z ka kb).length = (bE ak a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gh {ak:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ be ak a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ak:=by
  cases ka <;> cases kb <;> simp only [be,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem hS {ak:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE ak a b z ka kb).Nodup) :
    ((be ak a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((be ak a b z ka kb).map W).toFinset.card = (bE ak a b z ka kb).length:=by
    rw [d3,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gg]
def qm:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>qm xs n
theorem fi : ∀ {l:List α} {n:Nat} {x:α},qm l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fi h)
def mU:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && mU (y :: l)
theorem ig {l:List Nat} (h:mU l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [mU,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [mU,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hG {l:List Nat} (h:mU l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=ig h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>kL (h2 x hx) (h2 y hy) e⟩
def dn (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,al u (W T) k (s.map W).toFinset
theorem gb (u T k):dn u T k []:=fun _ h=>by cases h
private lemma bj {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dl) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact mT))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ab {u R T E K W'} (hB:bn T R E = true) (hI:dn u T K W')
    (h:W'.contains (R.map xN) = true):hF u R T (K + 1):=by
  apply n6 hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bg,List.map_map,Function.comp_def] using this
def ad {R S:Type} (rows:S → R) (a:az R):az S:=fun r=>a (rows r)
theorem eo {R S:Type} (rows:S → R) (k:Bool) (a:az R) (ws) :
    (aI k a ws).map (ad rows) = aI k (ad rows a) (ws.map (ad rows)):=by cases k <;> rfl
theorem cQ {R S:Type} (rows:S → R) (d) (a b:az R) :
    ad rows (dq d a b) = dq d (ad rows a) (ad rows b):=by unfold dq;split_ifs <;> rfl
theorem fk {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (ad rows bw) s (ws.map (ad rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,eo,cQ] at ih ⊢;exact Run.two op hd ka kb ih
theorem dV {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ao (ad rows bw)) {ai:List (az S)} {p ac L}
    (hp:Reach u ai p ac) (hs:eh u ac (ws.map (ad rows)))
    (hl : ∀ q bs,Reach u ai q bs → H u bs (ad rows bw) → L ≤ q) :
    L + dT (ws.map (ad rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dx nc (fk rows h) ai hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev X:=Nat × Nat × List Nat × Bool
def cD (u:Bool) (R:List Nat) (T:Nat) (s:X):Prop :=
  (∃ (f:aT → aT) (ai:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bg R,H u (ai.map af) (ad f (af a))) ∧
    ¬ao (ad f (af (W T))) ∧
    ∀ p ac,Reach u (ai.map af) p ac → H u ac (ad f (af (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fW (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fW d l)
def gi (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gi u (bif fj u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fx (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):az aT:=ad f (af (W v))
def PS (u:Bool) (f:aT → aT) (ac:List (az aT)) (P:List Nat):Prop := ∀ v ∈ P,H u ac (RF f v)
theorem cB (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aA _ _
theorem dY {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aA] at h;rw [cB,cB]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fm {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cB];exact Nat.zero_testBit _
theorem jP {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gA {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fs (RF f m):=by
  funext r;have h:=dom r;rw [aA] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cB,cB]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem il {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← dY dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fm];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,jP dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem nY {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ac P v} (hP:PS u f ac P)
    (h:av u d P v = true):H u ac (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dY dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fm];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,jP dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gA dom] at e
    have e' := bz hu e;rwa [ch] at e'
theorem jM {u} {f:aT → aT} {ai ac p P} (o a b:Nat) (ho:fj u o = true) (hr:Reach u ai p ac) (hP:PS u f ac P)
    (ha:H u ac (RF f a)) (hb:H u ac (RF f b)) :
    ∃ ay,Reach u ai (p + 1) ay ∧ PS u f ay P ∧ H u ay (RF f (nb o a b)) ∧ ∀ v,H u ac v → H u ay v:=by
  obtain ⟨e,he,heq⟩:=ij u o ho
  have hn:RF f (nb o a b) = dq e (RF f a) (RF f b):=by unfold RF;rw [ie,heq,g7,cQ]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d1 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bk _ (hP v hv),?_,fun v hv=>bk _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gD {u} {f:aT → aT} {ac P} (hP:PS u f ac P) (i:Nat):H u ac (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fm⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem hV {u} {f:aT → aT} {ai} (cs:List (Nat × Nat × Nat)) {ac p P} (hr:Reach u ai p ac)
    (hP:PS u f ac P) : ∃ ay,Reach u ai (p + cs.length) ay ∧ PS u f ay (gi u P cs):=by
  induction cs generalizing ac p P with
  | nil=>exact ⟨ac,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ay,Reach u ai (p + 1) ay ∧ PS u f ay (bif fj u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fj u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bk _ (hP v hv)⟩
      · obtain ⟨ay,h1,h2,h3,_⟩:=jM c.1 _ _ ho hr hP (gD hP c.2.1) (gD hP c.2.2)
        refine ⟨ay,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ay,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cE (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cE u d m)
def co (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then co u d P vs (Nat.add acc 1)
    else if avD u d P m then co u d P vs acc
    else none
def dy (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eW (u:Bool) (k:Nat) (ak:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match co u c.1 c.2.2.2 ak 0 with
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
theorem cS {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ac P} (hP:PS u f ac P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ac (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact nY dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cE u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dY dom v]
    unfold cE at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gA dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ch] at out
    · exact got
theorem cT {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ac P} (hP:PS u f ac P) :
    ∀ (l:List Nat) (acc s0:Nat),co u d P l acc = some s0 →
      (∀ v ∈ l,H u ac (RF f v)) ∧ acc + fW d l = s0
  | [],acc,s0,h=>by
    simp only [co,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fW,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold co at h;dsimp only at h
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fW d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cT dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cS dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fW d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem kH {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fW d l ≤ dT (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cj];exact Nat.add_le_add (il dom v) ih
theorem es {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (az aT)) :
    dy d ka a + dT l ≤ dT (aI ka (RF f a) l):=by
  cases ka
  · simp only [dy,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (il dom a) _
theorem gF (f:aT → aT) (ak:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE ak a b z ka kb).map af).map (ad f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (ak.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def jR (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aT → aT) (ai:List aK) (ac:List (az aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (ad f (af (W T))) ∧ Reach u (ai.map af) c.2.2.1 ac ∧ PS u f ac c.2.2.2 ∧
    ∀ p ac,Reach u (ai.map af) p ac → H u ac (ad f (af (W T))) → c.2.1 ≤ p
theorem hH {u R T c k ak a b o ka kb} (hc:jR u R T c) (ho:fj u o = true)
    (nd:(bE ak a b (nb o a b) ka kb).Nodup)
    (h:eW u k ak a b (nb o a b) ka kb c = true) :
    al u (W T) k (bE ak a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ai,ac,dom,nc,hr,hP,lo⟩:=hc
  unfold eW at h
  cases hr0:co u c.1 c.2.2.2 ak 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cT dom hP ak 0 s0 hr0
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
        (fW c.1 ak + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dy c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dy c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ai.map af) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ac v → H u bank' v) ∧
        k + q < c.2.1 + ((fW c.1 ak + cn c.1 (nb o a b)) + (dy c.1 ka a + dy c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ay,n1,n2,n3,n4⟩:=jM o a b ho hr hP (cS dom hP ha') (cS dom hP hb')
        refine ⟨_,ay,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ac,hr,hP,cS dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:eh u bank' (((bE ak a b (nb o a b) ka kb).map af).map (ad f)):=by
      rw [gF]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (ak.map (RF f)),H u bank' v:=by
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
    have cW:=dV f (fy run _ nd rfl) nc r1 supp lo
    rw [gF,cj] at cW
    have m1:=es dom ka a (aI kb (RF f b) (ak.map (RF f)))
    have m2:=es dom kb b (ak.map (RF f))
    have m3:=kH dom ak
    have m4:=il dom (nb o a b)
    omega
def aB (u:Bool) (Z:List X) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gi u (fx s.1 s.2.2.1) c.2).map (cE u s.1))
theorem eX {u d} {f:aT → aT} {ac P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ac P):PS u f ac (P.map (cE u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cE
  dsimp only
  split
  · rename_i hn
    rw [gA dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem aj {u R T} {Z:List X} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cD u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aB u Z),jR u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ai,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ai.map af) (fx (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dY dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ac,b1,b2⟩:=hV q.2 (Reach.start (u:=u) (ai:=ai.map af)) ps
  exact ⟨f,ai,ac,dom,nc,by simpa only [aB,Nat.zero_add] using b1,
    by simpa only [aB] using eX dom b2,lo⟩
def bu (f:aT → aT) (a:aK):=bL fun r=>bit (f r) a
theorem aZ (f:aT → aT) (a:aK) (r:aT):bit r (bu f a) = bit (f r) a:=bi _ _
theorem gy (f:aT → aT) (d:Nat) (a b:aK):bu f (bA d a b) = bA d (bu f a) (bu f b):=by
  apply aX;intro r;simp only [aZ,bX]
theorem gz (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bu f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem dv (f:aT → aT):bu f zero = zero ∧ bu f dl = dl:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dl ⟨j,hj⟩).trans ((bo _).trans (bo ⟨j,hj⟩).symm)
theorem fA {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bu f T) k (S.image (bu f)):=by
  have inj:=gz f onto
  obtain ⟨fz,fo⟩:=dv f
  have pp (v) (p:aJ v):aJ (bu f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bu f (bA d a b) ∉ (insert a (insert b U)).image (bu f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gy] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def jU:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def jV:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def nZ:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dk:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cl (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (nZ i)) (Nat.land v (jU i) <<< dk i)) (Nat.land v (jV i) >>> dk i)
def g9 (i:Nat) (r:aT):aT :=
  if (jU i).testBit r.val then Fin.ofNat 64 (r.val + dk i) else
    if (jV i).testBit r.val then Fin.ofNat 64 (r.val - dk i) else r
def eQ (i:Nat) (r:aT):Prop :=
  ((nZ i).testBit r.val = true ∧ (g9 i r).val = r.val ∧ (decide (dk i ≤ r.val) && (jU i).testBit (r.val - dk i)) = false ∧ (jV i).testBit (dk i + r.val) = false) ∨
  ((nZ i).testBit r.val = false ∧ dk i ≤ r.val ∧ (g9 i r).val = r.val - dk i ∧ (jU i).testBit (r.val - dk i) = true ∧ (jV i).testBit (dk i + r.val) = false) ∨
  ((nZ i).testBit r.val = false ∧ (g9 i r).val = dk i + r.val ∧ (decide (dk i ≤ r.val) && (jU i).testBit (r.val - dk i)) = false ∧ (jV i).testBit (dk i + r.val) = true)
theorem cU : ∀ (i:Fin 5) (r:aT),eQ i.val r ∧ g9 i.val (g9 i.val r) = r:=by
  unfold eQ;decide +kernel
theorem dZ (i:Nat) (hi:i < 5) (v:Nat):W (cl i v) = bu (g9 i) (W v):=by
  apply aX;intro r;rw [aA,aZ,aA]
  have e:(cl i v).testBit r.val = (((v.testBit r.val && (nZ i).testBit r.val) ||
      (decide (dk i ≤ r.val) && (v.testBit (r.val - dk i) && (jU i).testBit (r.val - dk i)))) ||
      (v.testBit (dk i + r.val) && (jV i).testBit (dk i + r.val))):=by
    have s1:((Nat.land v (jU i) <<< dk i).testBit r.val) =
        (decide (dk i ≤ r.val) && (Nat.land v (jU i)).testBit (r.val - dk i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (jU i))
    have s2:((Nat.land v (jV i) >>> dk i).testBit r.val) =
        (Nat.land v (jV i)).testBit (dk i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (jV i))
    unfold cl;rw [bC,bC,s1,s2,aE,aE,aE]
  rw [e]
  rcases (cU ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (g9 i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dk i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (g9 i r).val = r.val - dk i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (g9 i r).val = dk i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dk i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cl i v) v
theorem eL : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cl i a) = W (cl i b):=eL l hl' h
    rw [dZ i hi a,dZ i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (g9 i r)) e
    rw [aZ,aZ,(cU ⟨i,hi⟩ r).2] at e'
    exact e'
def fX (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem gt {u T k} (l:List Nat) (hT:fX T l = true) (s:List Nat)
    (h:al u (W T) k ((s.map (bH l)).map W).toFinset):al u (W T) k (s.map W).toFinset:=by
  simp only [fX,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:al u (W (bH l T)) k ((s.map (bH l)).map W).toFinset),
      al u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bH [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : al u (W (cl i T)) k ((s.map (cl i)).map W).toFinset:=by
        apply ih hl' (cl i T) (s.map (cl i))
        have e1:(s.map (cl i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (cl i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (g9 i):=fun r=>⟨g9 i r,(cU ⟨i,hi⟩ r).2⟩
      have r2:=fA run (g9 i) onto
      rw [← dZ i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cl i)).map W).toFinset = (s.map W).toFinset.image (bu (g9 i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dZ i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev qp:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev ic:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:qp):ic :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def n5 (T:Nat) (q:qp):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fp T q.1 && fp T q.2.2.2.1 && fp T q.2.2.2.2.2 &&
  !(fp T q.2.1) && !(fp T q.2.2.1) && !(fp T q.2.2.2.2.1)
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
theorem d0 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bZ {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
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
  rw [aE,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dP {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eT hv]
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
def bt (bV bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fq w m then bV else 0) (Nat.mul (bt bV bd w ms) bd)
theorem fS (N w:Nat) : ∀ P:List Nat,
    bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bt,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fS N w ps
    simp only [List.map_cons,bt,List.length_cons,Nat.succ_mul,cc]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fT (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bt,bC,cc]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have ip:i' * N + N + j - N = i' * N + j:=by omega
      rw [ip]
      exact fT N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aC (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fq w m then 1 else 0) (Nat.mul (aC w ms) 2)
theorem cA (w:Nat) : ∀ Q:List Nat,aC w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aC,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cA w qs
    simp only [List.map_cons,aC,List.length_cons,Nat.pow_succ,cc]
    change ((bif w.testBit q then 1 else 0) ||| (aC w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dN (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aC w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aC,bC,cc]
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
      exact dN w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d4 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    al uB (W T) k (l.map W).toFinset:=by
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cL run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aA];exact hpi.2) (by rw [aA];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aA] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aA,aA,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aA,aA];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dt:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dt fuel mid (xs.take mid)) (dt fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dt 16 l.length l
def cZ:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>qm xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cZ l i else cZ r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cM {fr:Index α} {i:Nat} {x:α} (h:cZ fr i = some x) :
    x ∈ Index.flatten fr:=by
  induction fr generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fi h
    | inr mid =>
      simp only [cZ] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List qp × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List qp:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eZ (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ak:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cZ cuts i with
    | some c=>eW u k ak a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match qm perms (Nat.div d nl),cZ nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=be ak a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cX (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aG:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aF) then some hs
  else match hs with
    | h :: hs' => if eZ u k n0 n1 nl cuts aO perms nx (I ++ aG) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cN dW aq kz:Nat) (I aG hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aq kz
  match cX u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cN dW)) hs with
  | none=>none
  | some hs1 =>
  match cX u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true false (Nat.lor m0 cN) hs1 with
  | none=>none
  | some hs2 =>
  match cX u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false true (Nat.lor m0 dW) hs2 with
  | none=>none
  | some hs3 =>
  cX u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false false m0 hs3
def bG (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cN b ub vb dW aq:Nat) (I aG hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z0 cN dW aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z1 cN dW aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z2 cN dW aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z3 cN dW aq (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aG hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z0 cN dW aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z1 cN dW aq (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aG hs1
def ge (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cN:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dW) :: bs,_ :: aG,_ :: sfs,aR,hs =>
    let kF:=match sfs with | x :: _=>x | []=>0
    let aq:=Nat.lor aR kF
    match bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN b ub vb dW aq I aG hs with
    | none=>none
    | some hs' => ge u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN (b :: I) bs aG sfs (Nat.lor aR dW) hs'
  | _,_,_,_,hs=>some hs
def hO (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cN) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match ge u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN I as asWs sfs aR hs with
    | none=>none
    | some hs' => hO u aF k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cN) hs'
  | _,_,_,_,hs=>some hs
def n7 (u:Bool) (bV bd cp aF:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bt bV bd w PM
  let vw:=Nat.mul (aC w QM) cp
  let vw' := bif u then vw else Nat.sub aF vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def kG (u:Bool) (T:Nat) (k n0 n1 nl bV bd cp aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index ic)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(mU s && !(mem1 T s)) then none
  else
    let cR:=s.map (n7 u bV bd cp aF PM QM)
    hO u aF k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cR s (aP cR) 0 hs
def ci (u:Bool) (T k n0 n1 nl bV bd cp aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index ic) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match kG u T k n0 n1 nl bV bd cp aF PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => ci u T k n0 n1 nl bV bd cp aF PM QM cuts aO perms nx ss hs'
abbrev aw (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,jR u R T c) ∧ t.kws.all (n5 T) = true ∧ t.perms.all (fX T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def ei (T:Nat) (t:Tabs):Bool :=
  t.kws.all (n5 T) && t.perms.all (fX T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fp T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fp T n))
theorem an {u R T t} (hc : ∀ c ∈ t.cuts,jR u R T c) (h:ei T t = true):aw u R T t:=by
  simp only [ei,gB,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gf {u R T t k ay o ak a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:aw u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay)
    (hn : ∀ s ∈ ay,al u (W T) k (s.map W).toFinset)
    (ho4:fj u o = true) (nk:(bE ak a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ be ak a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eZ u k t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx ak a b (nb o a b) ja jb i = true) :
    al u (W T) k (bE ak a b (nb o a b) ja jb).toFinset:=by
  unfold eZ at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:qm t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ay.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cZ nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ay.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dR,hall0⟩:=hi
        have hall : ∀ x ∈ be ak a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fi hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fX,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d3]
        apply gt l hsym
        have ip:(((be ak a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((be ak a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bH l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eL l hlt5 he⟩
          exact hgen _ (hS nk)
        have hcard:(s.map W).toFinset.card ≤ (((be ak a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dR]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le ip hcard]
        exact hn s (hnx ▸ cM hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cZ ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact hH (ht.1 q (hct ▸ cM hg)) ho4 nk hi
def cV (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem d5 (u:Bool) (P Q:List Nat):ap u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:ap u P Q m1 l1) (h2:ap u P Q m2 l2) :
    ap u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bq {u P Q x} (hx:cV u P Q x):ap u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem kJ (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cV u P Q (w,bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fS N w P
  have hvw:vw < 2 ^ (M * N):=da N M (aC w (Q.map (Nat.pow 2))) (cA w Q)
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
  have etu:=fT N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [db N M (aC w (Q.map (Nat.pow 2))) (cA w Q) i j hi hj,dN w Q j hj]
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
    rw [Bool.cond_false,aE,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cC,etu,etv']
    simp only [↓reduceIte]
theorem eP (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cV u P Q x) →
    ap u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d5 u P Q
  | x :: xs,hxs=>by
    have ih:=eP u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bq (hxs x (List.mem_cons_self ..))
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
theorem d6 {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem e6 {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ap u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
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
  · rw [aE,dP hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cC,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bh (ak:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ak ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bE ak a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cY {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ay:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aG hs hs' : List Nat} {extra:List Nat}
    (ht:aw u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay) (hn : ∀ sx ∈ ay,al u (W T0) k (sx.map W).toFinset)
    (ho4:fj u o = true) (nk:(bE (I ++ aG) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ be (I ++ aG) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aG).length) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (hmc:ap u t.mts t.xts m ((I ++ aG) ++ extra))
    (hefin:(((I ++ aG) ++ extra).map W).toFinset = (bE (I ++ aG) a b (nb o a b) ja jb).toFinset)
    (hbr:cX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
      I aG a b (nb o a b) ja jb m hs = some hs') :
    al u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  unfold cX at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eZ u k t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx (I ++ aG) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gf ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d4 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eU {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ay:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cN dW aq kz:Nat} {I aG hs hs' : List Nat}
    (ht:aw u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay) (hn : ∀ sx ∈ ay,al u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s)
    (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ap u t.mts t.xts aq (I ++ aG))
    (hka:ap u t.mts t.xts cN [a]) (hkb:ap u t.mts t.xts dW [b])
    (hkz:ap u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cN dW aq kz I aG hs = some hs') :
    al u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fj u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fj,Bool.false_or,Nat.blt_eq] using h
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
      rcases c9 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c9 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ be (I ++ aG) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gh hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
  set nl:=ay.length
  set cuts:=ct
  set aO:=bx (t.kws.map bF)
  set m0:=Nat.lor aq kz
  cases h1:cX u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cN dW)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cX u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true false (Nat.lor m0 cN) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cX u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z false true (Nat.lor m0 dW) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bh (I ++ aG) a b z false false) hchk
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z false true) h3
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true false) h2
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true true) h1
theorem fU {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ay:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cN b ub vb dW aq o:Nat} {ja jb:Bool}
    {I aG hs hs_out:List Nat}
    (ht:aw u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay) (hn : ∀ sx ∈ ay,al u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha:cV u t.mts t.xts (a,ua,va,cN)) (hb:cV u t.mts t.xts (b,ub,vb,dW))
    (hkR:ap u t.mts t.xts aq (I ++ aG))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dl)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cN b ub vb dW aq I aG hs = some hs_out) :
    al u (W T) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eU ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bq ha) (bq hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cN dW aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d6 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aE,aE,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aE,aE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=d6 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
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
          t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cN dW aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cN dW aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cN dW aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=e6 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aE,aE];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=e6 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=e6 (u:=true) (z:=nb 2 a b) (@bZ ua ub _ ha.1) (@bZ va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=e6 (u:=true) (z:=nb 3 a b) (@bZ ub ua _ hb.1) (@bZ vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gE {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index ic}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cN:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ap u P Q aR I →
    ge u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      ap u P Q aq (pW ++ bW) ∧
      bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN w.1 w.2.1 w.2.2.1 w.2.2.2 aq pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cV u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eP u P Q tl htl
      unfold ge at hgo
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
        cases hpk_eq:bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) I tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨I,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : ge u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aq,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem jT {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index ic}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ap u P Q aR I →
    hO u aF k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        ap u P Q aq (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aq pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        ap u P Q aq (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aq pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cV u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold hO at hgo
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
        cases hbk0:ge u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:ge u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gE tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gE tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : hO u aF k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem nW {u R T E t k ay s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:aw u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay)
    (hn : ∀ sx ∈ ay,al u (W T) k (sx.map W).toFinset)
    (h:kG u T k t.cuts.length (t.cuts.length + t.kws.length) ay.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    al u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold kG at h
  dsimp only at h
  cases hpre:mU s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hG ha
    have lt:=(ig ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=kL (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cR:=s.map (n7 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cR.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cR,cV u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact kJ u t.mts t.xts (lt w hw)
    apply hJ ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dR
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
    have hgo' : hO u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cR s (aP cR) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=jT cR s [] 0 hs hs_out hfst.symm hwinfo (d5 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb},
        cV u t.mts t.xts (p1,u1,v1,k1) → cV u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ap u t.mts t.xts aq (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aq pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        al u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fU ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dR;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ie d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bE;rw [ie];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dR;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=hK hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ie];exact (ft hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dr d) c a) kb ka).toFinset:=by
        unfold bc bE;rw [ie,ft hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c8 {u R T E t k ay} {ct:Index bR} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:aw u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay)
    (hn : ∀ sx ∈ ay,al u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ci u T k t.cuts.length (t.cuts.length + t.kws.length) ay.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    dn u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ci at hl
    cases h1:kG u T k t.cuts.length (t.cuts.length + t.kws.length) ay.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact nW hB ht hct hnx hn h1
      · exact c8 hB ht hct hnx hn ss hs' hl st hst
def ik (t:Tabs) (n0 n1 bV M N bd cp aF:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cp (aV t.xts.length t.mts.length) &&
  Nat.beq aF (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eS (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N bd cp aF:Nat) (PM QM:List Nat) (cuts:Index bR) (aO:Index ic):Prop :=
  bn T R E = true ∧ aw u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cp = aV t.xts.length t.mts.length ∧
  aF = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bx (t.kws.map bF)
theorem O {u R T E t n0 n1 bV M N bd cp aF PM QM cuts} (hB:bn T R E = true) (ht:aw u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:ik t n0 n1 bV M N bd cp aF PM QM = true) :
    eS u R T E t n0 n1 bV M N bd cp aF PM QM cuts (bx (t.kws.map bF)):=by
  simp only [ik,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dS {u R T E t k ay Wpart n0 n1 nl bV M N bd cp aF PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eS u R T E t n0 n1 bV M N bd cp aF PM QM cuts aO)
    (hI:dn u T k ay) (hnl:nl = ay.length) (hnx:(Index.flatten nx) = ay)
    (h:ci u T k n0 n1 nl bV bd cp aF PM QM cuts aO t.perms nx Wpart hs = true) :
    dn u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c8 hB ht ecuts hnx hI Wpart hs h
def kM (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def kB (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def au:List aK:=bg [0,1,2,3,4,5]
def cf (r:aT) (i:Fin 6):Bool:=bit r (au.getD i.val zero)
theorem kI:List.ofFn (fun i:Fin 6=>au.getD i.val zero) = au:=rfl
theorem kE (r:aT):List.ofFn (cf r) = au.map (bit r):=by rw [← kI,List.map_ofFn];rfl
theorem jQ : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eO (r:aT) (i:Fin 6):cf r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aA r (xN 0)).trans (eR 0 r)
  | ⟨1,_⟩=>exact (aA r (xN 1)).trans (eR 1 r)
  | ⟨2,_⟩=>exact (aA r (xN 2)).trans (eR 2 r)
  | ⟨3,_⟩=>exact (aA r (xN 3)).trans (eR 3 r)
  | ⟨4,_⟩=>exact (aA r (xN 4)).trans (eR 4 r)
  | ⟨5,_⟩=>exact (aA r (xN 5)).trans (eR 5 r)
theorem ia (r:aT):PEqualNP.MetaComplexity.tableIndex (cf r) = r.val:=by
  have he:cf r = fun i:Fin 6=>r.val.testBit i.val:=funext (eO r)
  rw [he];exact jQ r
theorem fZ (T:Nat) : ∀ r:aT,bit r (W T) = kM T (cf r):=by
  intro r;rw [aA];simp only [kM,ia]
theorem hA (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bN C.gates au).getD i zero) = (C.wires (List.ofFn (cf r))).getD i false:=by
  rw [← ii,eY _ _ _ (fun g hg=>(h g hg).1),kE];rfl
def g8 (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fn (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cf (g8 b0 b1 b2 b3 b4 b5) i =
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
theorem fV (x:Fin 6 → Bool) :
    cf (g8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fn]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem f0 {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates au).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kM T x:=by
  have heq' : (bN C.gates au).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fV x]
  change (C.wires (List.ofFn (cf (g8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← hA C h C.output (g8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fZ]
theorem jN {T_raw:Nat} {E} (hB:bn (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aU g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kM T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aU g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k au.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates au).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (hA C legal C.output r).trans ((computes (cf r)).trans (fZ T_raw r).symm)
  have hnorm:cu u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aA 0 T_raw).trans hb0
      rw [ht,gr hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aA 0 T_raw).trans hb0
      rw [ht];unfold cu;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [cm,aA,aA]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c6 (u:=u) (bN C.gates au) C.output
  unfold cJ at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jS (u:=u) C.gates au legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold au at sub
  rw [g5 b.2.2.2.1] at sub
  have eq:S = au.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dj run au a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem im {u:Bool} {T L:Nat} {E} (hB:bn T [0,1,2,3,4,5] E = true) (low:hF u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k au.toFinset:=by
  intro k small run
  have nd:au.Nodup:=(bP hB).2.2.1
  have steps:=fy run au nd rfl
  obtain ⟨q,ac,built,hit,_⟩:=dx (bS (bP hB).2.2.2.2.2) steps (au.map af) Reach.start (fun _ h=>Or.inl h)
  have cW:=low q ac built hit
  omega
theorem hL (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact hL g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ck (gs:List Gate)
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
private lemma dQ (gs:List Gate) (h:gs.countP aU = 1) :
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
private lemma eV (gs:List Gate) :
    gs.countP aU + gs.countP (fun q => !aU q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aU g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def mS (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dw {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (kB T) Tp = true)
    (hnm:mS T p0 p1 p2 p3 = true)
    (hB:bn Tp [0,1,2,3,4,5] E = true)
    (hf:hF true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kM T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bn (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [mS,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold kM;have:=jQ ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aU) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aU g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (ck C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cG p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aU = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dQ C.gates h1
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
        bD pre (ck pre lgpre hpre) (x p0) (x p1) rfl (cG p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (ck pre lgpre hpre) (x p1) (x p2) rfl (cG p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (ck pre lgpre hpre) (x p2) (x p3) rfl (cG p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cH,cH];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cH,cH];simp only [x,List.length_ofFn]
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
        have hstep23:=d7 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (ck post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ce g hgop hpre01 hv1
        have hstep01:=d7 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (ck post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eV C.gates
  have lt:C.gates.countP (fun q => !aU q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=jN hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact im hB hf k (by omega) (hTpEq ▸ run)
def d2 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d2 base n (Nat.div w base)
def hR (base qn:Nat) (qo:List Nat):List Nat :=
  qo.flatMap (d2 base qn)
def e7 (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cv (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fp (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fp c 0
def e9 (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cv (e7 m i) r then Nat.pow 2 i else 0)) 0) 64

def dA (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=e7 m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fp (xN i) (e9 m r) == cv c r)) &&
  (List.range 64).all (fun r=>let q:=e9 m r;fp d q && ((fp T q ^^ fl) == fp G r))
theorem ag {R T R' E' G d k vs m fl} (b:bn G R' E' = true) (lo:hF true R' G k)
    (h:dA R T R' G d vs m fl = true):cD true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dA,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gB] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨e9 m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aA _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bg R,H true ((bg R').map af) (ad f (af a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=e7 m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cv c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aA]
      exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bg R').map af) (af (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ad f (af (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fp c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fp c 0)
        rw [aA,aA]
        exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_false,j,gB])
      rw [e]
      cases hp:fp c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:ad f (af (W T)) = if fl then fs (af (W G)) else af (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aA]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aA _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (e9 m r.val) = !(bit r (W G))
      rw [aA,← hr,Bool.not_not]
  refine ⟨⟨f,bg R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bS bp.2.2.2.2.2
    · intro hc
      apply bS bp.2.2.2.2.2
      rw [← ch (af (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ac hp ha
      change H true ac (fs (af (W G))) at ha
      have hh:=bz rfl ha
      rw [ch] at hh
      exact lo p ac hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=hR b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def gd (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ak:=Nat.div w base
    let gates:=(d2 256 count ak).map gd
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ak (Nat.pow 256 count))
def ej (dict:Index Nat) (cW:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cW then ej dict cW xs ((cZ dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: ej dict cW xs ((row.take (Nat.sub x cW)).reverse)
def F (dict:Index Nat) (cW:Nat) (ws:List Nat):List (List Nat) :=
  ej dict cW ws []
abbrev L:=dn true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gb true
theorem S {T R E t n0 n1 bV M N bd cp aF PM QM cuts aO k nV nl} {nx:Index (List Nat)}
    (hc:eS true R T E t n0 n1 bV M N bd cp aF PM QM cuts aO)
    (hp:L T k nV) (hn:nl = nV.length) (hx:Index.flatten nx = nV)
    (d:List (List Nat)) (hs:List Nat)
    (h:ci true T k n0 n1 nl bV bd cp aF PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dS hs hc hp hn hx h
abbrev bv:=BinaryTree (Option Nat)
abbrev V (value:Nat):bv := .node (some value) .nil .nil
abbrev J (left right:bv):bv := .node none left right
def dp:Nat → Nat → List Nat → List bv → bv
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ak:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dp fuel ak more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dp fuel ak xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bv :=
  dp len shape (U b n ws) []
def eg:bv → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then eg l (Nat.div w 2) else eg r (Nat.div w 2)
def du (fr:bv) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ak):=eg fr w
      if Nat.beq v escape then Nat.mod ak b :: du fr escape b fuel (Nat.div ak b)
      else v :: du fr escape b fuel ak
def Y (fr:bv) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (du fr escape b 512)
abbrev A R T (ss:List X) := ∀ s ∈ ss,cD true R T s
theorem aY {R T}:A R T []:=fun _ h=>by cases h
theorem ah {R T s ss} (h:cD true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem hD {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bn T R E = true
abbrev Lo R T k:=hF true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eS true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ae (z:List X):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aB true z))
  | .node (.inr k) l r=>Index.branch k (ae z l) (ae z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem D (z b):Index.flatten (ae z b) = (Index.flatten b).map (aB true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ae,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 63 18446744073709551616 32 [0xbbaabbaabbaabbaab0b0b0b0b0b0b0b0aaaaaaaaaaaaaaaaaa88aa88aa88aa88aa22aa22aa22aa22aa0aaa0aaa0aaa0aa2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a88888888888888885f4c5f4c5f4c5f4c50505050505050504c4c4c4c4c4c4c4c4444444444444444330033003300330030303030303030302a2a2a2a2a2a2a2a22a222a222a222a2222222222222222211001100110011000f0c0f0c0f0c0f0c0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a2a0a2a0a2a0a2a0a0a0a0a0a0a0a0a00f000f000f000f000ec00ec00ec00ec00cc00cc00cc00cc00aa00aa00aa00aa00880088008800880022002200220022,0xffffffff00000000ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffc0ffc0ffc0ffc0ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff30ff30ff30ff30ff22ff22ff22ff22ff00ff00ff00ff00fcfcfcfcfcfcfcfcfcccfcccfcccfcccfafafafafafafafaf5c4f5c4f5c4f5c4f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f000f000f000f000eeeeeeeeeeeeeeeeee00ee00ee00ee00ececececececececeaeaeaeaeaeaeaeae0eee0eee0eee0eee0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdcccfcccfcccfcccfccceecceecceecceecccccccccccccccccc44cc44cc44cc44cc0ccc0ccc0ccc0cc0c0c0c0c0c0c0c0]
def fa:=0x6e6e6e6e6e6e6e6e
def iq:List Nat:=[0,1,2]
def n9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem dU:Bp fa iq n9:=by decide +kernel
def mV:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:A iq fa mV :=
  aY
def n8:=(BC [])
def qq:=ae mV n8
def oa:Tabs:=((Index.flatten n8).map (aB true mV),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ob:aw true iq fa oa :=
  an (aj jW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gj:Cf iq fa n9 oa 0 5 3 qq:=O dU ob (D _ _) (by decide +kernel)
def qV:bv:=K 15 0x7914 128 585 [0x5e64c0646767bf]
def jX:=F Wd 63 ((U 64 85 [0x8d9]).take 2)
def qr:=(B jX)
def jY:=F Wd 63 (Y qV 79 64 [0xb5863])
def qt:=(B jY)
def oc:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem em:Lo iq fa 4:=by
  have f1:=S gj (nx:=B []) (nl:=0) (Z fa 0) rfl rfl
  have q1:L fa 1 jX:=(f1 jX (U 2 512 []) (by decide +kernel))
  have e1:1 = jX.length:=by decide +kernel
  have f2:=S gj (nx:=qr) q1 e1 rfl
  have q2:L fa 2 jY:=(f2 jY (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = jY.length:=by decide +kernel
  have f3:=S gj (nx:=qt) q2 e2 rfl
  have q3:L fa 3 oc:=(f3 oc (U 4 256 [0xb1]) (by decide +kernel))
  exact ab dU q3 (by decide +kernel)
def fe:=0x1e1e1e1e1e1e1e1e
def iV:List Nat:=[0,1,2]
def oH:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem gk:Bp fe iV oH:=by decide +kernel
def ne:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:A iV fe ne :=
  aY
def oG:=(BC [])
def qz:=ae ne oG
def oI:Tabs:=((Index.flatten oG).map (aB true ne),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oJ:aw true iV fe oI :=
  an (aj j5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gl:Cf iV fe oH oI 0 4 4 qz:=O gk oJ (D _ _) (by decide +kernel)
def qW:bv:=K 13 0x1b18 128 585 [0xbe78d7e8ceac]
def j6:=F Wd 63 ((U 64 85 [0xbec]).take 2)
def qA:=(B j6)
def j7:=F Wd 63 (Y qW 79 64 [0x70e23e5])
def qB:=(B j7)
def oK:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:Lo iV fe 4:=by
  have f1:=S gl (nx:=B []) (nl:=0) (Z fe 0) rfl rfl
  have q1:L fe 1 j6:=(f1 j6 (U 2 512 []) (by decide +kernel))
  have e1:1 = j6.length:=by decide +kernel
  have f2:=S gl (nx:=qA) q1 e1 rfl
  have q2:L fe 2 j7:=(f2 j7 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = j7.length:=by decide +kernel
  have f3:=S gl (nx:=qB) q2 e2 rfl
  have q3:L fe 3 oK:=(f3 oK (U 8 170 [0x30a1]) (by decide +kernel))
  exact ab gk q3 (by decide +kernel)
def fO:=0x1efe1efe1efe1efe
def hX:List Nat:=[0,1,2,3]
def pg:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem fh:Bp fO hX pg:=by decide +kernel
def pk:List X:=[(0x5555,4,[1,2,3],false)]
def nt:List X:=pk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ki:A hX fO nt :=
  (show A hX fO pk from ah (ag (m:=0x6420) dU em (by decide +kernel)) (aY))
def pf:=(BC (JC 16 3 0x4614410))
def qH:=ae nt pf
def ph:Tabs:=((Index.flatten pf).map (aB true nt),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pi:aw true hX fO ph :=
  an (aj ki (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nu:Cf hX fO pg ph 3 11 5 qH:=O fh pi (D _ _) (by decide +kernel)
def pj:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gm:Lo hX fO 5:=by
  have f4:=S nu (nx:=B []) (nl:=0) (Z fO 3) rfl rfl
  have q4:L fO 4 pj:=(f4 pj (U 4 256 [0x2400]) (by decide +kernel))
  exact ab fh q4 (by decide +kernel)
def fP:=0x6aea6aea6aea6aea
def hY:List Nat:=[0,1,2,3]
def pD:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
theorem nB:Bp fP hY pD:=by decide +kernel
def pH:List X:=[(0xcccc,4,[0,2,3],false)]
def nC:List X:=pH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:A hY fP nC :=
  (show A hY fP pH from ah (ag (m:=0x6412) dU em (by decide +kernel)) (aY))
def pC:=(BC (JC 16 5 0x4614414214010))
def qM:=ae nC pC
def pE:Tabs:=((Index.flatten pC).map (aB true nC),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pF:aw true hY fP pE :=
  an (aj kl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nD:Cf hY fP pD pE 5 9 7 qM:=O nB pF (D _ _) (by decide +kernel)
def pG:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qL:Lo hY fP 5:=by
  have f4:=S nD (nx:=B []) (nl:=0) (Z fP 3) rfl rfl
  have q4:L fP 4 pG:=(f4 pG (U 8 170 [0x118000011]) (by decide +kernel))
  exact ab nB q4 (by decide +kernel)
def fQ:=0x7f807f807f807f8
def h6:List Nat:=[0,1,2,3]
def pJ:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem km:Bp fQ h6 pJ:=by decide +kernel
def pO:List X:=[(0xaaaa,4,[1,2,3],false)]
def nE:List X:=pO
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:A h6 fQ nE :=
  (show A h6 fQ pO from ah (ag (m:=0x6421) gk iU (by decide +kernel)) (aY))
def pI:=(BC (JC 16 3 0x2212110))
def qN:=ae nE pI
def pL:Tabs:=((Index.flatten pI).map (aB true nE),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pM:aw true h6 fQ pL :=
  an (aj kn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nF:Cf h6 fQ pJ pL 3 8 8 qN:=O km pM (D _ _) (by decide +kernel)
def pN:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pK:Lo h6 fQ 5:=by
  have f4:=S nF (nx:=B []) (nl:=0) (Z fQ 3) rfl rfl
  have q4:L fQ 4 pN:=(f4 pN (U 4 256 [0x24000]) (by decide +kernel))
  exact ab km q4 (by decide +kernel)
def fR:=0x7f8fff807f8fff8
def h7:List Nat:=[0,1,2,3,4]
def pQ:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,11,27)]
theorem nG:Bp fR h7 pQ:=by decide +kernel
def pU:List X:=[(0xaaaaaaaa,5,[1,2,3,4],false)]
def nH:List X:=pU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:A h7 fR nH :=
  (show A h7 fR pU from ah (ag (m:=0x86421) fh gm (by decide +kernel)) (aY))
def pP:=(BC (JC 16 5 0x6a16812212110))
def qP:=ae nH pP
def pR:Tabs:=((Index.flatten pP).map (aB true nH),[],[],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,16,17,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pS:aw true h7 fR pR :=
  an (aj ko (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nI:Cf h7 fR pQ pR 5 21 11 qP:=O nG pS (D _ _) (by decide +kernel)
def pT:=F Wd 63 ((U 64 85 [0x3dd6f8dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qO:Lo h7 fR 6:=by
  have f5:=S nI (nx:=B []) (nl:=0) (Z fR 4) rfl rfl
  have q5:L fR 5 pT:=(f5 pT (U 8 170 [0x11a200000]) (by decide +kernel))
  exact ab nG q5 (by decide +kernel)
def gn:=0xacacacacacacacac
def jF:List Nat:=[0,1,2]
def pX:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem jE:Bp gn jF pX:=by decide +kernel
def nK:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:A jF gn nK :=
  aY
def pV:=(BC [])
def qQ:=ae nK pV
def pY:Tabs:=((Index.flatten pV).map (aB true nK),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pZ:aw true jF gn pY :=
  an (aj kp (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nL:Cf jF gn pX pY 0 4 4 qQ:=O jE pZ (D _ _) (by decide +kernel)
def p4:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nJ:Lo jF gn 3:=by
  have f2:=S nL (nx:=B []) (nl:=0) (Z gn 1) rfl rfl
  have q2:L gn 2 p4:=(f2 p4 (U 2 512 []) (by decide +kernel))
  exact ab jE q2 (by decide +kernel)
def go:=0xa8aca8aca8aca8ac
def jG:List Nat:=[0,1,2,3]
def p6:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem kq:Bp go jG p6:=by decide +kernel
def nM:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ks:A jG go nM :=
  aY
def p5:=(BC [])
def qR:=ae nM p5
def p8:Tabs:=((Index.flatten p5).map (aB true nM),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p9:aw true jG go p8 :=
  an (aj ks (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nN:Cf jG go p6 p8 0 7 9 qR:=O kq p9 (D _ _) (by decide +kernel)
def qa:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p7:Lo jG go 4:=by
  have f3:=S nN (nx:=B []) (nl:=0) (Z go 2) rfl rfl
  have q3:L go 3 qa:=(f3 qa (U 2 512 []) (by decide +kernel))
  exact ab kq q3 (by decide +kernel)
def gp:=0xeacaeacaeacaeaca
def jH:List Nat:=[0,1,2,3]
def qc:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem kt:Bp gp jH qc:=by decide +kernel
def nO:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:A jH gp nO :=
  aY
def qb:=(BC [])
def qS:=ae nO qb
def qe:Tabs:=((Index.flatten qb).map (aB true nO),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qf:aw true jH gp qe :=
  an (aj ku (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nP:Cf jH gp qc qe 0 9 7 qS:=O kt qf (D _ _) (by decide +kernel)
def qg:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qd:Lo jH gp 4:=by
  have f3:=S nP (nx:=B []) (nl:=0) (Z gp 2) rfl rfl
  have q3:L gp 3 qg:=(f3 qg (U 2 512 []) (by decide +kernel))
  exact ab kt q3 (by decide +kernel)
def gq:=0xeac8eac8eac8eac8
def jJ:List Nat:=[0,1,2,3]
def qi:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem jI:Bp gq jJ qi:=by decide +kernel
def nS:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:A jJ gq nS :=
  aY
def qh:=(BC [])
def qT:=ae nS qh
def qj:Tabs:=((Index.flatten qh).map (aB true nS),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qk:aw true jJ gq qj :=
  an (aj kv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nU:Cf jJ gq qi qj 0 8 8 qT:=O jI qk (D _ _) (by decide +kernel)
def ql:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nQ:Lo jJ gq 4:=by
  have f3:=S nU (nx:=B []) (nl:=0) (Z gq 2) rfl rfl
  have q3:L gq 3 ql:=(f3 ql (U 2 512 []) (by decide +kernel))
  exact ab jI q3 (by decide +kernel)
def dc:=0xeac8eacaeac8eaca
def ew:List Nat:=[0,1,2,3,4]
def kO:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,1,17)]
theorem ir:Bp dc ew kO:=by decide +kernel
def kR:List X:=[(0xff00ff,4,[1,0,2,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
def it:List X:=kR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:A ew dc it :=
  (show A ew dc kR from ah (ag (m:=0x80624) kq p7 (by decide +kernel)) (ah (ag (m:=0x8642) kt qd (by decide +kernel)) (ah (ag (m:=0x18642) jI nQ (by decide +kernel)) (aY))))
def kN:=(BC (JC 32 3 0x4100))
def oe:=ae it kN
def kP:Tabs:=((Index.flatten kN).map (aB true it),[],[[]],[1,3,6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mW:aw true ew dc kP :=
  an (aj iu (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gG:Cf ew dc kO kP 3 17 15 oe:=O ir mW (D _ _) (by decide +kernel)
def qu:bv:=K 17 0x1ca70 128 585 [0x2f4675fbb6a0a7bd]
def gH:=F Wd 63 (Y qu 79 64 [0x41eec9dd6])
def og:=(B gH)
def kQ:=F Wd 63 ((U 64 85 [0x3dd6f8dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem od:Lo ew dc 6:=by
  have f4:=S gG (nx:=B []) (nl:=0) (Z dc 3) rfl rfl
  have q4:L dc 4 gH:=(f4 gH (U 2 512 []) (by decide +kernel))
  have e4:2 = gH.length:=by decide +kernel
  have f5:=S gG (nx:=og) q4 e4 rfl
  have q5:L dc 5 kQ:=(f5 kQ (U 8 170 [0x8a284458]) (by decide +kernel))
  exact ab ir q5 (by decide +kernel)
def dd:=0x1a1a1a1a1a1a1a1a
def fC:List Nat:=[0,1,2]
def kT:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem iv:Bp dd fC kT:=by decide +kernel
def iw:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ix:A fC dd iw :=
  aY
def kS:=(BC [])
def oi:=ae iw kS
def kU:Tabs:=((Index.flatten kS).map (aB true iw),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mX:aw true fC dd kU :=
  an (aj ix (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fb:Cf fC dd kT kU 0 3 5 oi:=O iv mX (D _ _) (by decide +kernel)
def qv:bv:=K 23 0x7c9868 128 585 [0x528d01e24427af7f0161d]
def gI:=F Wd 63 ((U 64 85 [0x2fa7f79d]).take 5)
def oj:=(B gI)
def gJ:=F Wd 63 (Y qv 79 128 [0xa54dcc9bc8b])
def ok:=(B gJ)
def kV:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oh:Lo fC dd 4:=by
  have f1:=S fb (nx:=B []) (nl:=0) (Z dd 0) rfl rfl
  have q1:L dd 1 gI:=(f1 gI (U 2 512 []) (by decide +kernel))
  have e1:2 = gI.length:=by decide +kernel
  have f2:=S fb (nx:=oj) q1 e1 rfl
  have q2:L dd 2 gJ:=(f2 gJ (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = gJ.length:=by decide +kernel
  have f3:=S fb (nx:=ok) q2 e2 rfl
  have q3:L dd 3 kV:=(f3 kV (U 4 256 [0x27]) (by decide +kernel))
  exact ab iv q3 (by decide +kernel)
def dB:=0x1aba1aba1aba1aba
def ex:List Nat:=[0,1,2,3]
def kX:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem iy:Bp dB ex kX:=by decide +kernel
def k0:List X:=[(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
def iz:List X:=k0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iA:A ex dB iz :=
  (show A ex dB k0 from ah (ag (m:=0x6402) dU em (by decide +kernel)) (ah (ag (m:=0x2146) jE nJ (by decide +kernel)) (aY)))
def kW:=(BC (JC 16 4 0x84214010))
def om:=ae iz kW
def kY:Tabs:=((Index.flatten kW).map (aB true iz),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mY:aw true ex dB kY :=
  an (aj iA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jZ:Cf ex dB kX kY 4 8 8 om:=O iy mY (D _ _) (by decide +kernel)
def kZ:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ol:Lo ex dB 5:=by
  have f4:=S jZ (nx:=B []) (nl:=0) (Z dB 3) rfl rfl
  have q4:L dB 4 kZ:=(f4 kZ (U 4 256 [0xff90]) (by decide +kernel))
  exact ab iy q4 (by decide +kernel)
def de:=0x2c2c2c2c2c2c2c2c
def fD:List Nat:=[0,1,2]
def k4:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem iB:Bp de fD k4:=by decide +kernel
def iC:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:A fD de iC :=
  aY
def k3:=(BC [])
def oq:=ae iC k3
def k5:Tabs:=((Index.flatten k3).map (aB true iC),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mZ:aw true fD de k5 :=
  an (aj iD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fc:Cf fD de k4 k5 0 3 5 oq:=O iB mZ (D _ _) (by decide +kernel)
def qw:bv:=K 21 0x1f2164 128 585 [0x74c141afd7a39eb13a6]
def gK:=F Wd 63 ((U 64 85 [0x2f9bf9e3]).take 5)
def os:=(B gK)
def gL:=F Wd 63 (Y qw 79 64 [0x1526cf6d76c7])
def ot:=(B gL)
def k6:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oo:Lo fD de 4:=by
  have f1:=S fc (nx:=B []) (nl:=0) (Z de 0) rfl rfl
  have q1:L de 1 gK:=(f1 gK (U 2 512 []) (by decide +kernel))
  have e1:2 = gK.length:=by decide +kernel
  have f2:=S fc (nx:=os) q1 e1 rfl
  have q2:L de 2 gL:=(f2 gL (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = gL.length:=by decide +kernel
  have f3:=S fc (nx:=ot) q2 e2 rfl
  have q3:L de 3 k6:=(f3 k6 (U 4 256 [0x63]) (by decide +kernel))
  exact ab iB q3 (by decide +kernel)
def dC:=0x2acc2acc2acc2acc
def ey:List Nat:=[0,1,2,3]
def k8:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem iE:Bp dC ey k8:=by decide +kernel
def lc:List X:=[(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
def iF:List X:=lc
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iG:A ey dC iF :=
  (show A ey dC lc from ah (ag (m:=0x4621) dU em (by decide +kernel)) (ah (ag (m:=0x6042) jE nJ (by decide +kernel)) (aY)))
def k7:=(BC (JC 16 4 0x46142108))
def ov:=ae iF k7
def k9:Tabs:=((Index.flatten k7).map (aB true iF),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m5:aw true ey dC k9 :=
  an (aj iG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:Cf ey dC k8 k9 4 7 9 ov:=O iE m5 (D _ _) (by decide +kernel)
def lb:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ou:Lo ey dC 5:=by
  have f4:=S j0 (nx:=B []) (nl:=0) (Z dC 3) rfl rfl
  have q4:L dC 4 lb:=(f4 lb (U 4 256 [0xc854]) (by decide +kernel))
  exact ab iE q4 (by decide +kernel)
def d8:=0xeefaeefaeefaeefa
def fE:List Nat:=[0,1,2,3]
def lf:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem iH:Bp d8 fE lf:=by decide +kernel
def iI:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:A fE d8 iI :=
  aY
def ld:=(BC [])
def ox:=ae iI ld
def lg:Tabs:=((Index.flatten ld).map (aB true iI),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m6:aw true fE d8 lg :=
  an (aj iJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:Cf fE d8 lf lg 0 12 4 ox:=O iH m6 (D _ _) (by decide +kernel)
def lh:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ow:Lo fE d8 4:=by
  have f3:=S j1 (nx:=B []) (nl:=0) (Z d8 2) rfl rfl
  have q3:L d8 3 lh:=(f3 lh (U 2 512 []) (by decide +kernel))
  exact ab iH q3 (by decide +kernel)
def cO:=0x3ec03ec03ec03ec
def ez:List Nat:=[0,1,2,3]
def lj:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem gM:Bp cO ez lj:=by decide +kernel
def ln:List X:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
def iK:List X:=ln
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:A ez cO iK :=
  (show A ez cO ln from ah (ag (m:=0x6420) iv oh (by decide +kernel)) (ah (ag (m:=0x6421) gk iU (by decide +kernel)) (ah (ag (m:=0x4602) iB oo (by decide +kernel)) (aY))))
def li:=(BC (JC 32 6 0x11c2c2882440c100))
def oy:=ae iK li
def ll:Tabs:=((Index.flatten li).map (aB true iK),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m7:aw true ez cO ll :=
  an (aj iL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fd:Cf ez cO lj ll 6 7 9 oy:=O gM m7 (D _ _) (by decide +kernel)
def qy:bv:=K 23 0x7c8e44 128 585 [0x7f3e0bc3acd68a0a8daaf]
def qx:bv:=K 13 0x1ec0 8 1365 [0x1a3a50]
def gN:=F Wd 63 ((U 64 85 [0xd73bdd]).take 4)
def oz:=(B gN)
def gO:=F Wd 63 (Y qy 79 128 [0x278bc34bfc175fc165])
def oA:=(B gO)
def lm:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lk:Lo ez cO 6:=by
  have f3:=S fd (nx:=B []) (nl:=0) (Z cO 2) rfl rfl
  have q3:L cO 3 gN:=(f3 gN (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = gN.length:=by decide +kernel
  have f4:=S fd (nx:=oz) q3 e3 rfl
  have q4:L cO 4 gO:=(f4 gO (U 8 170 [0x21660d048]) (by decide +kernel))
  have e4:4 = gO.length:=by decide +kernel
  have f5:=S fd (nx:=oA) q4 e4 rfl
  have q5:L cO 5 lm:=(f5 lm (Y qx 6 16 [0x17f6f9f8f555550c600c]) (by decide +kernel))
  exact ab gM q5 (by decide +kernel)
def dD:=0x3ecefec03ecefec
def eA:List Nat:=[0,1,2,3,4]
def lq:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
theorem iM:Bp dD eA lq:=by decide +kernel
def lu:List X:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0x5050505,4,[1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff,4,[1,0,3,2],false),(0xffff0000,6,[0,1,2,3],false)]
def iN:List X:=lu
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:A eA dD iN :=
  (show A eA dD lu from ah (ag (m:=0x86420) iy ol (by decide +kernel)) (ah (ag (m:=0x86421) fh gm (by decide +kernel)) (ah (ag (m:=0x64802) iE ou (by decide +kernel)) (ah (ag (m:=0x64020) dU em (by decide +kernel)) (ah (ag (m:=0x21468) kq p7 (by decide +kernel)) (ah (ag (m:=0x6824) iH ow (by decide +kernel)) (ah (ag (m:=0x18642) gM lk (by decide +kernel)) (aY))))))))
def lp:=(BC (JC 64 7 0x30620010a08))
def oC:=ae iN lp
def lr:Tabs:=((Index.flatten lp).map (aB true iN),[],[],[2,3,5,6,7,8,9,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,12,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m8:aw true eA dD lr :=
  an (aj iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j2:Cf eA dD lq lr 7 19 13 oC:=O iM m8 (D _ _) (by decide +kernel)
def ls:=F Wd 63 ((U 64 85 [0x3dd6f8dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oB:Lo eA dD 7:=by
  have f6:=S j2 (nx:=B []) (nl:=0) (Z dD 5) rfl rfl
  have q6:L dD 6 ls:=(f6 ls (U 8 170 [0x3b4c4da6c94a454892492201000000602000]) (by decide +kernel))
  exact ab iM q6 (by decide +kernel)
def d9:=0xeac8eac0eac8eac0
def fF:List Nat:=[0,1,2,3,4]
def lw:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem iP:Bp d9 fF lw:=by decide +kernel
def iQ:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:A fF d9 iQ :=
  aY
def lv:=(BC [])
def oE:=ae iQ lv
def lx:Tabs:=((Index.flatten lv).map (aB true iQ),[],[],[6,7,9,11,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m9:aw true fF d9 lx :=
  an (aj iR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:Cf fF d9 lw lx 0 15 17 oE:=O iP m9 (D _ _) (by decide +kernel)
def ly:=F Wd 63 ((U 64 85 [0x3dd6f8dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:Lo fF d9 5:=by
  have f4:=S j3 (nx:=B []) (nl:=0) (Z d9 3) rfl rfl
  have q4:L d9 4 ly:=(f4 ly (U 2 512 []) (by decide +kernel))
  exact ab iP q4 (by decide +kernel)
def ec:=0xe8e8e8e8e8e8e8e8
def fH:List Nat:=[0,1,2]
def lA:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem ea:Bp ec fH lA:=by decide +kernel
def iS:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:A fH ec iS :=
  aY
def lz:=(BC [])
def oF:=ae iS lz
def lB:Tabs:=((Index.flatten lz).map (aB true iS),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem na:aw true fH ec lB :=
  an (aj iT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j4:Cf fH ec lA lB 0 4 4 oF:=O ea na (D _ _) (by decide +kernel)
def lC:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fG:Lo fH ec 4:=by
  have f3:=S j4 (nx:=B []) (nl:=0) (Z ec 2) rfl rfl
  have q3:L ec 3 lC:=(f3 lC (U 2 512 []) (by decide +kernel))
  exact ab ea q3 (by decide +kernel)
def ee:=0x2e2e2e2e2e2e2e2e
def fJ:List Nat:=[0,1,2]
def lE:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem ed:Bp ee fJ lE:=by decide +kernel
def iW:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:A fJ ee iW :=
  aY
def lD:=(BC [])
def oL:=ae iW lD
def lF:Tabs:=((Index.flatten lD).map (aB true iW),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nf:aw true fJ ee lF :=
  an (aj iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j8:Cf fJ ee lE lF 0 4 4 oL:=O ed nf (D _ _) (by decide +kernel)
def lG:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fI:Lo fJ ee 3:=by
  have f2:=S j8 (nx:=B []) (nl:=0) (Z ee 1) rfl rfl
  have q2:L ee 2 lG:=(f2 lG (U 2 512 []) (by decide +kernel))
  exact ab ed q2 (by decide +kernel)
def df:=0x606060606060606
def fK:List Nat:=[0,1,2]
def lI:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem gP:Bp df fK lI:=by decide +kernel
def iY:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:A fK df iY :=
  aY
def lH:=(BC [])
def oM:=ae iY lH
def lK:Tabs:=((Index.flatten lH).map (aB true iY),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ng:aw true fK df lK :=
  an (aj iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ff:Cf fK df lI lK 0 2 6 oM:=O gP ng (D _ _) (by decide +kernel)
def gQ:=F Wd 63 ((U 64 85 [0x34cbf206]).take 5)
def oN:=(B gQ)
def gR:=F Wd 63 ((U 64 85 [0x34bddfef8c6]).take 7)
def oO:=(B gR)
def lL:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lJ:Lo fK df 4:=by
  have f1:=S ff (nx:=B []) (nl:=0) (Z df 0) rfl rfl
  have q1:L df 1 gQ:=(f1 gQ (U 2 512 []) (by decide +kernel))
  have e1:2 = gQ.length:=by decide +kernel
  have f2:=S ff (nx:=oN) q1 e1 rfl
  have q2:L df 2 gR:=(f2 gR (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = gR.length:=by decide +kernel
  have f3:=S ff (nx:=oO) q2 e2 rfl
  have q3:L df 3 lL:=(f3 lL (U 4 256 [0x93]) (by decide +kernel))
  exact ab gP q3 (by decide +kernel)
def cq:=0x26e026e026e026e
def eB:List Nat:=[0,1,2,3]
def lN:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem i0:Bp cq eB lN:=by decide +kernel
def lQ:List X:=[(0xaaaa,4,[1,2,3],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,1,2],false)]
def i3:List X:=lQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i4:A eB cq i3 :=
  (show A eB cq lQ from ah (ag (m:=0x6421) ea fG (by decide +kernel)) (ah (ag (m:=0x6042) ed fI (by decide +kernel)) (ah (ag (m:=0x6142) gP lJ (by decide +kernel)) (ah (ag (m:=0x642) dU em (by decide +kernel)) (aY)))))
def lM:=(BC (JC 32 12 0x468a365162899428a165032831c4008))
def oQ:=ae i3 lM
def lO:Tabs:=((Index.flatten lM).map (aB true i3),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nh:aw true eB cq lO :=
  an (aj i4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dg:Cf eB cq lN lO 12 6 10 oQ:=O i0 nh (D _ _) (by decide +kernel)
def ni:bv:=K 89 0x1df0e2626ec8b9327e4c990 128 585 [0x352614b41093e12a050c31846bce8374e1bb676358a548890a03868b901e385870201cae365603f]
def qC:bv:=K 25 0x1ef2304 16 1024 [0x3874a6b952c01]
def gS:=F Wd 63 ((U 64 85 [0x3554dfd8344]).take 7)
def oR:=(B gS)
def gT:=F Wd 63 (Y ni 79 128 [0xfe2b87b3063dc30734f02bb7e58d396f8fee43dcb80dc970fac2cb938e5d0326ea7d0b])
def oS:=(B gT)
def gU:=F Wd 63 (Y ni 79 128 [0x2159eceafcbb8639bbf02b9cec73727b87f639baf02b9c9d5f3469cd7720af76e057b930a3727b869ce769ce927b934373df439b24f53437742c7374e0e6e1c,0xed67b335ace6b31ae5b567d637ccb6f9626f9a2a9cd224e6e161cdd0439ba60e6e02])
def oT:=(B gU)
def gV:=F Wd 63 (Y ni 79 128 [0x2ae6a7350b0eaf9b8639b9d8e6e7c1cdd21ee4c7373d8e6ee87370b])
def oU:=(B gV)
def lP:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oP:Lo eB cq 7:=by
  have f2:=S dg (nx:=B []) (nl:=0) (Z cq 1) rfl rfl
  have q2:L cq 2 gS:=(f2 gS (U 2 512 []) (by decide +kernel))
  have e2:2 = gS.length:=by decide +kernel
  have f3:=S dg (nx:=oR) q2 e2 rfl
  have q3:L cq 3 gT:=(f3 gT (U 16 128 [0xddcc]) (by decide +kernel))
  have e3:15 = gT.length:=by decide +kernel
  have f4:=S dg (nx:=oS) q3 e3 rfl
  have q4:L cq 4 gU:=(f4 gU (U 32 102 [0x8203d4f40012044600082010c1708819006d800090288350003400a620803608dd69d42110a821001a13c0ec84216b98b1346c318e1080cc68402]) (by decide +kernel))
  have e4:40 = gU.length:=by decide +kernel
  have f5:=S dg (nx:=oT) q4 e4 rfl
  have q5:L cq 5 gV:=(f5 gV (Y qC 12 64 [0xa080dad200cbe637bf3700caba4aeae1e80002edaedb633ea45f9bbeaa1ab6958917ffd67f3e739f49554d51f599bbfe640d4e7c0f3d77010409ba94c6a4d4f,0x1b9bffd67fd3a70c49d5d917181f7aa7f66d4e74ea43aac88e0036800f46cf344c3079d374e21a4fb26a7dac62518101943cd717e6e019673a77d8353a1624d71,0xacfb6173b5]) (by decide +kernel))
  have e5:11 = gV.length:=by decide +kernel
  have f6:=S dg (nx:=oU) q5 e5 rfl
  have q6:L cq 6 lP:=(f6 lP (U 32 102 [0x6e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact ab i0 q6 (by decide +kernel)
def dE:=0x1e001e001e001e
def eC:List Nat:=[0,1,2,3]
def lS:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem fL:Bp dE eC lS:=by decide +kernel
def lV:List X:=[(0x5555,4,[1,2,3],false)]
def i6:List X:=lV
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:A eC dE i6 :=
  (show A eC dE lV from ah (ag (m:=0x6420) gP lJ (by decide +kernel)) (aY))
def lR:=(BC (JC 16 5 0x4614514214110))
def oV:=ae i6 lR
def lT:Tabs:=((Index.flatten lR).map (aB true i6),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:aw true eC dE lT :=
  an (aj i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j9:Cf eC dE lS lT 5 4 12 oV:=O fL nj (D _ _) (by decide +kernel)
def lU:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:Lo eC dE 5:=by
  have f4:=S j9 (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 lU:=(f4 lU (U 8 170 [0x11a200000]) (by decide +kernel))
  exact ab fL q4 (by decide +kernel)
def dF:=0xe1efe000e1efe
def eD:List Nat:=[0,1,2,3,4]
def lX:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13),(4,4,20)]
theorem i8:Bp dF eD lX:=by decide +kernel
def l0:List X:=[(0x55555555,7,[1,2,3,4],false),(0x22222222,4,[2,3,4],true),(0x44444444,4,[2,3,4],true),(0xff00ff00,5,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false)]
def i9:List X:=l0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:A eD dF i9 :=
  (show A eD dF l0 from ah (ag (m:=0x86420) i0 oP (by decide +kernel)) (ah (ag (m:=0x64201) ea fG (by decide +kernel)) (ah (ag (m:=0x64210) ea fG (by decide +kernel)) (ah (ag (m:=0x81642) fL i5 (by decide +kernel)) (ah (ag (m:=0x8642) fh gm (by decide +kernel)) (aY))))))
def lW:=(BC (JC 64 10 0x6a0598165051c144050818008))
def oX:=ae i9 lW
def lY:Tabs:=((Index.flatten lW).map (aB true i9),[],[],[1,2,3,4,5,6,7,9,10,11,12,17,18,19],[0,8,13,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nm:aw true eD dF lY :=
  an (aj jc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kc:Cf eD dF lX lY 10 14 18 oX:=O i8 nm (D _ _) (by decide +kernel)
def qD:bv:=K 21 0x1c7c90 16 1024 [0x2308765a914]
def lZ:=F Wd 63 ((U 64 85 [0x3dd6f8dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oW:Lo eD dF 8:=by
  have f7:=S kc (nx:=B []) (nl:=0) (Z dF 6) rfl rfl
  have q7:L dF 7 lZ:=(f7 lZ (Y qD 10 16 [0x3cddbf9e777e73467e88b16fe22252925]) (by decide +kernel))
  exact ab i8 q7 (by decide +kernel)
def dh:=0x7e7e7e7e7e7e7e7e
def fN:List Nat:=[0,1,2]
def l4:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem fM:Bp dh fN l4:=by decide +kernel
def je:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:A fN dh je :=
  aY
def l3:=(BC [])
def oY:=ae je l3
def l5:Tabs:=((Index.flatten l3).map (aB true je),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nn:aw true fN dh l5 :=
  an (aj jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fg:Cf fN dh l4 l5 0 6 2 oY:=O fM nn (D _ _) (by decide +kernel)
def oZ:bv:=K 19 0x764c4 128 585 [0xecf605c32c2cfd7a3]
def gW:=F Wd 63 (Y oZ 79 64 [0xace6266d5])
def o0:=(B gW)
def gX:=F Wd 63 (Y oZ 79 64 [0x1b4e63a98e3])
def o3:=(B gX)
def l6:=F Wd 63 ((U 64 85 [0x2f8dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:Lo fN dh 5:=by
  have f2:=S fg (nx:=B []) (nl:=0) (Z dh 1) rfl rfl
  have q2:L dh 2 gW:=(f2 gW (U 2 512 []) (by decide +kernel))
  have e2:3 = gW.length:=by decide +kernel
  have f3:=S fg (nx:=o0) q2 e2 rfl
  have q3:L dh 3 gX:=(f3 gX (U 16 128 [0xa5]) (by decide +kernel))
  have e3:3 = gX.length:=by decide +kernel
  have f4:=S fg (nx:=o3) q3 e3 rfl
  have q4:L dh 4 l6:=(f4 l6 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact ab fM q4 (by decide +kernel)
def dG:=0x2efc2efc2efc2efc
def eE:List Nat:=[0,1,2,3]
def l8:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem jg:Bp dG eE l8:=by decide +kernel
def md:List X:=[(0x5555,3,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff00,3,[0,1,2],false)]
def jh:List X:=md
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:A eE dG jh :=
  (show A eE dG md from ah (ag (m:=0x6420) ed fI (by decide +kernel)) (ah (ag (m:=0x6421) fM jd (by decide +kernel)) (ah (ag (m:=0x6402) jE nJ (by decide +kernel)) (ah (ag (m:=0x1642) ed fI (by decide +kernel)) (aY)))))
def l7:=(BC (JC 32 9 0x8e9444a1a48d242946010))
def o5:=ae jh l7
def l9:Tabs:=((Index.flatten l7).map (aB true jh),[],[],[2,3,4,5,6,7,9,10,11,13],[0,1,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem np:aw true eE dG l9 :=
  an (aj ji (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kf:Cf eE dG l8 l9 9 10 6 o5:=O jg np (D _ _) (by decide +kernel)
def qE:bv:=K 19 0x76468 16 1024 [0x765432981]
def mc:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o4:Lo eE dG 6:=by
  have f5:=S kf (nx:=B []) (nl:=0) (Z dG 4) rfl rfl
  have q5:L dG 5 mc:=(f5 mc (Y qE 9 16 [0x96db5fde7c7d4c889d14]) (by decide +kernel))
  exact ab jg q5 (by decide +kernel)
def di:=0x2efe2efe2efe2efe
def eF:List Nat:=[0,1,2,3]
def mf:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem jj:Bp di eF mf:=by decide +kernel
def mi:List X:=[(0x5555,3,[1,2,3],false),(0xff00,3,[0,1,2],false)]
def jk:List X:=mi
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jl:A eF di jk :=
  (show A eF di mi from ah (ag (m:=0x6420) ed fI (by decide +kernel)) (ah (ag (m:=0x1642) ed fI (by decide +kernel)) (aY)))
def me:=(BC (JC 16 2 0x80))
def o7:=ae jk me
def mg:Tabs:=((Index.flatten me).map (aB true jk),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nq:aw true eF di mg :=
  an (aj jl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gY:Cf eF di mf mg 2 11 5 o7:=O jj nq (D _ _) (by decide +kernel)
def qF:bv:=K 15 0x7924 128 585 [0x9efd6ac6a757a3]
def gZ:=F Wd 63 (Y qF 79 64 [0x6c63d61])
def o8:=(B gZ)
def mh:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o6:Lo eF di 5:=by
  have f3:=S gY (nx:=B []) (nl:=0) (Z di 2) rfl rfl
  have q3:L di 3 gZ:=(f3 gZ (U 2 512 []) (by decide +kernel))
  have e3:2 = gZ.length:=by decide +kernel
  have f4:=S gY (nx:=o8) q3 e3 rfl
  have q4:L di 4 mh:=(f4 mh (U 4 256 [0x63]) (by decide +kernel))
  exact ab jj q4 (by decide +kernel)
def dH:=0x3ffe3ffe3ffe3ffe
def eG:List Nat:=[0,1,2,3]
def mk:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem jm:Bp dH eG mk:=by decide +kernel
def mn:List X:=[(0x5555,5,[1,2,3],false)]
def jn:List X:=mn
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:A eG dH jn :=
  (show A eG dH mn from ah (ag (m:=0x6420) fM jd (by decide +kernel)) (aY))
def mj:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def pc:=ae jn mj
def ml:Tabs:=((Index.flatten mj).map (aB true jn),[],[],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nr:aw true eG dH ml :=
  an (aj jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kg:Cf eG dH mk ml 13 13 3 pc:=O jm nr (D _ _) (by decide +kernel)
def qG:bv:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def mm:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o9:Lo eG dH 6:=by
  have f5:=S kg (nx:=B []) (nl:=0) (Z dH 4) rfl rfl
  have q5:L dH 5 mm:=(f5 mm (Y qG 13 16 [0x180f3ac6d2a42e33ffff]) (by decide +kernel))
  exact ab jm q5 (by decide +kernel)
def dI:=0x356035603560356
def eH:List Nat:=[0,1,2,3]
def mq:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem jp:Bp dI eH mq:=by decide +kernel
def mu:List X:=[(0x5555,4,[1,2,3],false)]
def jq:List X:=mu
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:A eH dI jq :=
  (show A eH dI mu from ah (ag (m:=0x6420) gk iU (by decide +kernel)) (aY))
def mo:=(BC (JC 16 4 0x2312212110))
def pe:=ae jq mo
def mr:Tabs:=((Index.flatten mo).map (aB true jq),[],[],[1,2,4,6,8,9],[0,3,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ns:aw true eH dI mr :=
  an (aj jr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kh:Cf eH dI mq mr 4 6 10 pe:=O jp ns (D _ _) (by decide +kernel)
def mt:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pd:Lo eH dI 5:=by
  have f4:=S kh (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 mt:=(f4 mt (U 4 256 [0xe5400]) (by decide +kernel))
  exact ab jp q4 (by decide +kernel)
def dJ:=0xf336c000f336c
def eI:List Nat:=[0,1,2,3,4]
def mw:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
theorem js:Bp dJ eI mw:=by decide +kernel
def mA:List X:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,3,2,4],false),(0x5050505,4,[1,4,3],false),(0xf0f0f0f0,5,[0,3,1,4],false),(0xffff,5,[0,2,3,1],false)]
def jt:List X:=mA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:A eI dJ jt :=
  (show A eI dJ mA from ah (ag (m:=0x86421) jp pd (by decide +kernel)) (ah (ag (m:=0x84602) gM lk (by decide +kernel)) (ah (ag (m:=0x46020) gk iU (by decide +kernel)) (ah (ag (m:=0x84162) fL i5 (by decide +kernel)) (ah (ag (m:=0x6482) km pK (by decide +kernel)) (aY))))))
def mv:=(BC (JC 64 5 0x8810600))
def pm:=ae jt mv
def mx:Tabs:=((Index.flatten mv).map (aB true jt),[],[],[2,3,5,6,8,9,12,13,16,17,18,19],[0,1,4,7,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nw:aw true eI dJ mx :=
  an (aj ju (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kj:Cf eI dJ mw mx 5 12 20 pm:=O js nw (D _ _) (by decide +kernel)
def qI:bv:=K 11 0x750 8 1365 [0x1c548]
def my:=F Wd 63 ((U 64 85 [0x3dd6f8dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pl:Lo eI dJ 7:=by
  have f6:=S kj (nx:=B []) (nl:=0) (Z dJ 5) rfl rfl
  have q6:L dJ 6 my:=(f6 my (Y qI 5 8 [0x7ffd559aafffff7776aae098020]) (by decide +kernel))
  exact ab js q6 (by decide +kernel)
def cw:=0x17ee17ee17ee17ee
def eJ:List Nat:=[0,1,2,3]
def mC:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,0,8)]
theorem jv:Bp cw eJ mC:=by decide +kernel
def mF:List X:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,3,2],false),(0xf0f,5,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],true)]
def jw:List X:=mF
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:A eJ cw jw :=
  (show A eJ cw mF from ah (ag (m:=0x4620) dU em (by decide +kernel)) (ah (ag (m:=0x4602) dU em (by decide +kernel)) (ah (ag (m:=0x6042) fM jd (by decide +kernel)) (ah (ag (m:=0x6142) gk iU (by decide +kernel)) (ah (ag (m:=0x1642) ea fG (by decide +kernel)) (aY))))))
def mB:=(BC (JC 64 12 0x46251d1460589182610814005021448020))
def po:=ae jw mB
def mD:Tabs:=((Index.flatten mB).map (aB true jw),[],[[],[0]],[1,2,3,5,6,7,8,9,10,12],[0,4,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ny:aw true eJ cw mD :=
  an (aj jx (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dX:Cf eJ cw mC mD 12 10 6 po:=O jv ny (D _ _) (by decide +kernel)
def pt:bv:=K 29 0x1cf26298 128 585 [0x8cec056a0f8c124560a9ebdfb5]
def pq:bv:=K 25 0x1da25a8 16 1024 [0x19a87c403b652]
def g0:=F Wd 63 ((U 64 85 [0xd688dd]).take 4)
def pu:=(B g0)
def g1:=F Wd 63 (Y pt 79 128 [0x4ceff4dcd68d2ca8ddea89ee289ed5])
def pv:=(B g1)
def g2:=F Wd 63 (Y pt 79 64 [0x4d3da37654771])
def pw:=(B g2)
def mE:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pn:Lo eJ cw 7:=by
  have f3:=S dX (nx:=B []) (nl:=0) (Z cw 2) rfl rfl
  have q3:L cw 3 g0:=(f3 g0 (U 16 128 [0x8]) (by decide +kernel))
  have e3:1 = g0.length:=by decide +kernel
  have f4:=S dX (nx:=pu) q3 e3 rfl
  have q4:L cw 4 g1:=(f4 g1 (U 16 128 [0x7401479c765]) (by decide +kernel))
  have e4:6 = g1.length:=by decide +kernel
  have f5:=S dX (nx:=pv) q4 e4 rfl
  have q5:L cw 5 g2:=(f5 g2 (Y pq 12 32 [0xb6e3ad4693c65c271f40cfeb7fc1c7ffd5403ec0d759aeeb0beaaaa9b6ddc6a19d3667b]) (by decide +kernel))
  have e5:3 = g2.length:=by decide +kernel
  have f6:=S dX (nx:=pw) q5 e5 rfl
  have q6:L cw 6 mE:=(f6 mE (Y pq 12 32 [0x165344b6d020885ae79e3baf]) (by decide +kernel))
  exact ab jv q6 (by decide +kernel)
def dK:=0xe8a8e8a8e8a8e8a8
def eK:List Nat:=[0,1,2,3]
def mH:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
theorem jy:Bp dK eK mH:=by decide +kernel
def mK:List X:=[(0xff00,4,[0,1,2],false)]
def jz:List X:=mK
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:A eK dK jz :=
  (show A eK dK mK from ah (ag (m:=0x1642) ea fG (by decide +kernel)) (aY))
def mG:=(BC (JC 16 1 0x0))
def py:=ae jz mG
def mI:Tabs:=((Index.flatten mG).map (aB true jz),[],[],[3,5,7,11,13,14,15],[0,1,2,4,6,8,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nz:aw true eK dK mI :=
  an (aj jA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kk:Cf eK dK mH mI 1 7 9 py:=O jy nz (D _ _) (by decide +kernel)
def mJ:=F Wd 63 ((U 64 85 [0xd6f8dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem px:Lo eK dK 5:=by
  have f4:=S kk (nx:=B []) (nl:=0) (Z dK 3) rfl rfl
  have q4:L dK 4 mJ:=(f4 mJ (U 2 512 [0x0]) (by decide +kernel))
  exact ab jy q4 (by decide +kernel)
def cr:=0x117f1e7e117f4e4e
def dL:List Nat:=[0,1,2,3,4,5]
def mM:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,17,25),(4,0,16),(5,4,36)]
theorem jB:Bp cr dL mM:=by decide +kernel
def mP:List X:=[(0x5555555555555555,6,[2,5,4,1,3],false),(0xaaaaaaaaaaaaaaaa,6,[2,3,4,1,5],true),(0x3333333333333333,7,[5,4,2,0,3],false),(0xcccccccccccccccc,5,[2,3,4,0,5],true),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0f0f0f0f0,8,[4,5,1,3,0],false),(0xff00ff00ff00ff00,7,[5,1,2,4,0],false),(0xffff0000,5,[3,0,1,2],true)]
def mQ:List X:=[(0x5050505,4,[1,4,3],false),(0x5050505050505050,5,[4,5,1,3],false),(0x5500550055005500,5,[2,5,4,1],false),(0x555500005555,5,[1,2,5,3],false),(0xaaaaaaaa,4,[2,3,4,1],true),(0x5555555500000000,5,[2,4,1,3],false),(0xaaaaaaaa00000000,4,[2,3,4,1],true),(0x3030303,4,[0,4,3],false)]
def mR:List X:=[(0x3333333300000000,5,[2,4,0,3],false),(0xcccccccc00000000,4,[2,3,4,0],true),(0xf000f000f000f000,5,[4,5,1,0],false),(0xff000000ff,6,[5,1,0,2],false),(0xff00ff,5,[4,1,0,2],false),(0xff00ff00000000,6,[4,0,1,2],false),(0xffff00000000,7,[0,1,3,2],false)]
def jC:List X:=(mP ++ (mQ ++ mR))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:A dL cr jC :=
  (hD (show A dL cr mP from ah (ag (m:=0x46a280) nG qO (by decide +kernel)) (ah (ag (m:=0xa64281) ir od (by decide +kernel)) (ah (ag (m:=0x24a608) iM oB (by decide +kernel)) (ah (ag (m:=0xa64218) iP oD (by decide +kernel)) (ah (ag (m:=0x68042) fh gm (by decide +kernel)) (ah (ag (m:=0x42816a) i8 oW (by decide +kernel)) (ah (ag (m:=0x28164a) js pl (by decide +kernel)) (ah (ag (m:=0x12864) jy px (by decide +kernel)) (aY))))))))) (hD (show A dL cr mQ from ah (ag (m:=0x46020) dU em (by decide +kernel)) (ah (ag (m:=0x428160) fh gm (by decide +kernel)) (ah (ag (m:=0x461280) km pK (by decide +kernel)) (ah (ag (m:=0x608420) nB qL (by decide +kernel)) (ah (ag (m:=0x64281) kt qd (by decide +kernel)) (ah (ag (m:=0x148260) fh gm (by decide +kernel)) (ah (ag (m:=0x164281) jI nQ (by decide +kernel)) (ah (ag (m:=0x46002) dU em (by decide +kernel)) (aY))))))))) (show A dL cr mR from ah (ag (m:=0x148206) fh gm (by decide +kernel)) (ah (ag (m:=0x164218) jI nQ (by decide +kernel)) (ah (ag (m:=0x421168) fL i5 (by decide +kernel)) (ah (ag (m:=0x200846) jg o4 (by decide +kernel)) (ah (ag (m:=0x20846) jj o6 (by decide +kernel)) (ah (ag (m:=0x120864) jm o9 (by decide +kernel)) (ah (ag (m:=0x106842) jv pn (by decide +kernel)) (aY))))))))))
def mL:=(IC 16 (BC (JC 256 16 0x781098286858a090488089293820001870)) (BC (JC 256 10 0xa8b06021b130084599885040)))
def pA:=ae jC mL
def mN:Tabs:=((Index.flatten mL).map (aB true jC),[],[[]],[1,2,3,6,9,10,11,14,16,17,18,19,20,21,22,24,28,33,34,35,36,37,38,41,42,43,44,48,49,50,51,52,53,54,56,60],[0,4,5,7,8,12,13,15,23,25,26,27,29,30,31,32,39,40,45,46,47,55,57,58,59,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nA:aw true dL cr mN :=
  an (aj jD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g3:Cf dL cr mM mN 26 36 28 pA:=O jB nA (D _ _) (by decide +kernel)
def qK:bv:=K 19 0x72664 128 585 [0x1f3d6abd19d9efd60d]
def qJ:bv:=K 53 0x1dd14c9bc929b0 32 819 [0x864d60d95b40a606937baf1ad93241607]
def g4:=F Wd 63 (Y qK 79 64 [0x1ee98c93ba720])
def pB:=(B g4)
def mO:=F Wd 63 ((U 64 85 [0xfbdd6f8dd]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pz:Lo dL cr 10:=by
  have f8:=S g3 (nx:=B []) (nl:=0) (Z cr 7) rfl rfl
  have q8:L cr 8 g4:=(f8 g4 (Y qJ 26 32 [0x1c49ff955557af5ebed2f5b5e7359afd3fe6727243cc0e66640cc0000000366cd3a74f4f0c3e67ffffff1fffe7ffdff79f079f4ffadff82ff69feeffc3fca7dff,0x3154b12cd4ab54ba2a428aaa5408241013bc1a87bb59d6e2b7a642d2d3d15a6d0bd3aef003764cbb34f4e2a6569930]) (by decide +kernel))
  have e8:2 = g4.length:=by decide +kernel
  have f9:=S g3 (nx:=pB) q8 e8 rfl
  have q9:L cr 9 mO:=(f9 mO (U 32 102 [0xc61b8cb6adab5ad6b58c6318c6b18d6b18dc67386e30d6d6ad6318cc67386e30d6d6ad6318c76b6e]) (by decide +kernel))
  exact ab jB q9 (by decide +kernel)

def raw:Nat:=17185984126214255025
def wit:Circuit:=⟨[⟨.and,[5,2]⟩,⟨.or,[6,4]⟩,⟨.not,[7]⟩,⟨.or,[1,0]⟩,⟨.and,[9,3]⟩,⟨.not,[9]⟩,⟨.and,[10,7]⟩,⟨.and,[2,0]⟩,⟨.or,[13,11]⟩,⟨.or,[8,1]⟩,⟨.and,[15,14]⟩,⟨.or,[16,12]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (kM raw) 12 :=
  ⟨wit,legal,by decide,f0 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kM raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dw (T:=raw) (Tp:=cr) (V:=12) (p0:=0) (p1:=1) (p2:=5) (p3:=21)
    (by decide +kernel) (by decide +kernel) jB pz h hlt
end PEqualNP.Outside.V_meta_129100__k12

theorem PEqualNP.Outside.V_meta_129100__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17185984126214255025 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17185984126214255025 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129100__k12.upper, PEqualNP.Outside.V_meta_129100__k12.lower⟩
