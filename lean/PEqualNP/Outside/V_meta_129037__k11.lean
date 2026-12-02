import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129037__k11
open PEqualNP.CircuitLowerBounds
abbrev aE:=BitVec 64
abbrev aO:=Fin 64
def zero:aE:=0
def dd:aE:=BitVec.allOnes 64
def e7 (a:aE):aE := ~~~a
def bx (d:Nat) (a b:aE):aE :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aB (a:aE):Prop:=a ≠ zero ∧ a ≠ dd
def aF (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def di (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aG {u d} (h:aF u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eG {u d} (h:aF u d) (a b:aE):bx d a b = bx (di d) b a:=by
  rcases aG h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bx,di,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fT {u d} (h:aF u d):aF u (di d) ∧ di (di d) = d:=by
  rcases aG h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (ap:aE):Nat → Finset aE → Prop
  | 0,S=>S = {ap} ∧ aB ap
  | k + 1,S => ∃ (U:Finset aE) (a b:aE) (d:Nat),aF u d ∧ S = insert a (insert b U) ∧
      aB a ∧ aB b ∧ a ≠ b ∧
      bx d a b ∉ insert a (insert b U) ∧ Live u ap k (insert (bx d a b) U)
theorem Live.stop {u} {ap:aE} (hp:aB ap):Live u ap 0 {ap}:=⟨rfl,hp⟩
theorem Live.binary {u} {ap:aE} {k:Nat} {U:Finset aE} {a b:aE} {d:Nat} (hd:aF u d)
    (ha:aB a) (hb:aB b) (hab:a ≠ b)
    (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u ap k (insert (bx d a b) U)) :
    Live u ap (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {ap:aE} {ba : ∀ (k:Nat) (S:Finset aE),Live u ap k S → Prop}
    (stop : ∀ (hp:aB ap),ba 0 {ap} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aE} {a b:aE} {d:Nat} (hd:aF u d)
      (ha:aB a) (hb:aB b) (hab:a ≠ b)
      (hfresh:bx d a b ∉ insert a (insert b U)) (tail:Live u ap k (insert (bx d a b) U)),
      ba k (insert (bx d a b) U) tail →
      ba (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aE} (h:Live u ap k S):ba k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dr {u ap k S} (h:Live u ap k S) : ∀ a ∈ S,aB a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fY {u ap k S} (h:Live u ap k S):S.card ≤ k + 1:=by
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
private lemma bi (i):bit i dd = true:=by simp only [bit,dd,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cl (i) (a:aE):bit i (e7 a) = !(bit i a):=by simp only [bit,e7,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bU (i d) (a b:aE):bit i (bx d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bx
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aS {a b:aE} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cp (u:Bool) (a:aE):aE:=if u && bit 0 a then e7 a else a
theorem gb (a:aE):cp false a = a:=rfl
theorem hV (a:aE):bit 0 (cp true a) = false:=by
  cases h:bit 0 a <;> simp only [cp,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cl,Bool.not_true]
theorem fq {u} {a:aE} (h:bit 0 a = false):cp u a = a:=by simp only [cp,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gN (a:aE):e7 (e7 a) = a:=by simp only [e7,BitVec.not_not]
theorem fK (a:aE):cp true (e7 a) = cp true a:=by
  cases h:bit 0 a <;> simp only [cp,cl,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gN]
theorem fs {a:aE} (h:aB (e7 a)):aB a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem ft {u} {a:aE} (h:aB (cp u a)):aB a:=by
  unfold cp at h
  split at h
  · exact fs h
  · exact h
def bR (d:Bool) (a b:aE):=if d then a ||| b else a &&& b
theorem bO (i) (d:Bool) (a b:aE):bit i (bR d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bR,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bR,bit,ite_true,BitVec.getLsbD_or]]
theorem gc (d:Bool) (a b:aE) :
    ∃ e,e < 4 ∧ cp true (bR d a b) = bx e (cp true a) (cp true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aS
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cp,bO,ha,hb,bU,cl,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aE) (g:Gate):aE :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bR false) dd
  | .or=>xs.foldr (bR true) zero
  | .not=>e7 (xs.headD zero)
  | _=>zero
def bL:List Gate → List aE → List aE
  | [],w=>w
  | g :: gs,w=>bL gs (w ++ [gv w g])
def aN (w:List aE) (v:aE):Prop:=v ∈ w ∨ ¬aB v
def cG (u:Bool) (w:List aE) (v:aE):Prop:=aN w (cp u v)
private lemma eH (a:aE) :
    bx 0 a dd = a ∧ bx 1 a zero = a ∧
    bx 0 a zero = zero ∧ bx 1 a dd = dd ∧
    bx 0 a a = a ∧ bx 1 a a = a ∧ bx 2 a a = zero ∧ bx 3 a a = zero ∧ bx 2 a zero = a ∧
    bx 3 zero a = a ∧ bx 2 zero a = zero ∧ bx 3 a zero = zero ∧ bx 0 zero a = zero ∧ bx 1 zero a = a ∧
    bx 0 dd a = a ∧ bx 1 dd a = dd:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aS <;> intro i <;>
    simp only [bU,aW,bi,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gM:e7 zero = dd ∧ e7 dd = zero:=by decide
private lemma cM {w:List aE} {a:aE} (h:aN w a) :
    a = zero ∨ a = dd ∨ a ∈ w ∧ aB a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dd
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cF (u:Bool) (w:List aE) (z:aE):Prop :=
  ∃ d a b,aF u d ∧ a ∈ w ∧ b ∈ w ∧ aB a ∧ aB b ∧ a ≠ b ∧ z = bx d a b
private lemma fA {u w a b} (d:Nat) (hd:aF u d) (ha:aN w a) (hb:aN w b)
    (no:u = true → a ≠ dd ∧ b ≠ dd) :
    aN w (bx d a b) ∨ cF u w (bx d a b):=by
  have rz:aN w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aN w dd:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eH a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eH b
  by_cases he:a = b
  · subst b
    left
    rcases aG hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cM ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aG hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aG hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cM hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aG hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aG hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dt (a:aE):cp true a ≠ dd:=by
  intro h
  have:=hV a
  rw [h,bi] at this
  exact Bool.noConfusion this
theorem d6 {u w a b} (d:Bool) (ha:cG u w a) (hb:cG u w b) :
    cG u w (bR d a b) ∨ cF u w (cp u (bR d a b)):=by
  cases u
  · have e:bR d a b = bx (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fA (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cG
    simp only [gb] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gc d a b
    unfold cG
    rw [eq]
    exact fA e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dt a,dt b⟩)
theorem bS {u w} {v:aE} (h:v = zero ∨ v = dd):cG u w v:=by
  refine Or.inr fun hp => ?_
  have:=ft hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cX {u} (w:List aE) (i:Nat):cG u (w.map (cp u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bS (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gQ {w a} (h:cG true w a):cG true w (e7 a):=by
  unfold cG
  rwa [fK]
def aP (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gn (u:Bool) (w:List aE) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aP g = false) :
    cG u (w.map (cp u)) (gv w g) ∨ (aP g = false ∧ cF u (w.map (cp u)) (cp u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cG u (w.map (cp u)) ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dd)) ∨
      cF u (w.map (cp u)) (cp u ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dd))):=by
    have unit (v:aE):bR d v (if d then zero else dd) = v:=by
      apply aS
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bO,bi,Bool.and_true];simp only [ite_true,bO,aW,Bool.or_false]]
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
          exact d6 d (cX w i) (cX w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bS (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gM]))
    | cons i l=>exact gQ (cX w i)
private lemma d7 {u ap} {w:List aE} {z:aE} {k S c} (h:Live u ap k S)
    (hz:aN w z ∨ (c = 1 ∧ cF u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u ap k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dr h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bx d a b)
        have ht:Live u ap k (insert (bx d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma gU {u ap} (gs:List Gate) (w:List aE)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aP g = false)
    (hp:aB ap) (hout:ap ∈ (bL gs w).map (cp u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aP g) ∧ Live u ap k S ∧ ∀ a ∈ S,a ∈ w.map (cp u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{ap},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gn u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aN (w.map (cp u)) (cp u (gv w g)) ∨
        ((if aP g then 0 else 1) = 1 ∧ cF u (w.map (cp u)) (cp u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=d7 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aP g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gi (i) (w:List aE) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aW _).symm
  | some a=>rfl
private lemma h7 (i) (g:Gate) (w:List aE)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gi]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bi _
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
      change bit i (e7 zero) = !false
      rw [cl,aW]
    | cons a l=>exact cl _ _
private lemma ej (gs:List Gate) (i) (w:List aE)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bL gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bL gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,h7 i g w (hg g (List.mem_cons_self ..))]
abbrev ak (R:Type):=R → Bool
def eF {R} (a:ak R):ak R:=fun r => !(a r)
def az {R} (isOr:Bool) (a b:ak R):ak R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dh {R} (d:Nat) (a b:ak R):ak R :=
  if d = 0 then az false a b else if d = 1 then az true a b else
    if d = 2 then az false a (eF b) else az false (eF a) b
def af {R} (a:ak R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bK {R} (a:ak R):Nat:=by
  classical exact if af a then 1 else 0
noncomputable def dA {R} (xs:List (ak R)):Nat:=(xs.map bK).sum
def A {R} (u:Bool) (h6:List (ak R)) (v:ak R):Prop :=
  v ∈ h6 ∨ af v ∨ (u = true ∧ eF v ∈ h6)
def dR {R} (u:Bool) (h6 xs:List (ak R)) := ∀ a ∈ xs,A u h6 a
def Reach {R} (u:Bool) (X:List (ak R)):Nat → List (ak R) → Prop
  | 0,b=>b = X
  | p + 1,c => ∃ (op:Bool) (H:List (ak R)) (a b:ak R),Reach u X p H ∧ A u H a ∧
      A u H b ∧ c = az op a b :: H
theorem Reach.start {R u} {X:List (ak R)}:Reach u X 0 X:=rfl
theorem Reach.two {R u} {X:List (ak R)} {p H a b} (op:Bool) (h:Reach u X p H)
    (ha:A u H a) (hb:A u H b):Reach u X (p + 1) (az op a b :: H) :=
  ⟨op,H,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {X:List (ak R)} {ba : ∀ p H,Reach u X p H → Prop}
    (start:ba 0 X Reach.start)
    (two : ∀ {p H a b} (op:Bool) (h:Reach u X p H) (ha:A u H a)
      (hb:A u H b),ba p H h →
      ba (p + 1) (az op a b :: H) (Reach.two op h ha hb))
    {p H} (h:Reach u X p H):ba p H h:=by
  induction p generalizing H with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,H,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aA {α:Type} (lb:Bool) (x:α) (xs:List α):=if lb then x :: xs else xs
def Run {R} (u:Bool) (bq:ak R):Nat → List (ak R) → Prop
  | 0,zs=>List.Perm [bq] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ak R) (ab:List (ak R)),aF u op ∧ (a :: b :: ab).Perm zs ∧
      Run u bq s (dh op a b :: aA ka a (aA kb b ab))
theorem Run.stop {R u} {bq:ak R}:Run u bq 0 [bq]:=List.Perm.refl _
theorem Run.perm {R u} {bq:ak R} {s:Nat} {xs zs:List (ak R)} (p:xs.Perm zs)
    (h:Run u bq s xs):Run u bq s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ab,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ab,hd,q.trans p,h⟩
theorem Run.two {R u} {bq:ak R} {s:Nat} {a b:ak R} {ab:List (ak R)} (op:Nat) (hd:aF u op) (ka kb:Bool)
    (h:Run u bq s (dh op a b :: aA ka a (aA kb b ab))):Run u bq (s + 1) (a :: b :: ab) :=
  ⟨op,ka,kb,a,b,ab,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bq:ak R} {ba : ∀ s ws,Run u bq s ws → Prop}
    (stop:ba 0 [bq] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bq s xs),ba s xs h → ba s zs (Run.perm p h))
    (two : ∀ {s a b ab} (op:Nat) (hd:aF u op) (ka kb:Bool) (h:Run u bq s (dh op a b :: aA ka a (aA kb b ab))),
      ba s _ h → ba (s + 1) (a :: b :: ab) (Run.two op hd ka kb h))
    {s ws} (h:Run u bq s ws):ba s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ab,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ci {R} (a:ak R) (xs):dA (a :: xs) = bK a + dA xs:=by simp only [dA,List.map_cons,List.sum_cons]
theorem d1 {R} (a:ak R) (xs) (k:Bool):dA xs ≤ dA (aA k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bM {R} {a:ak R} (h:af a):af (eF a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cg {R} (a:ak R):eF (eF a) = a:=by funext r;simp only [eF,Bool.not_not]
theorem eI {R} (a:ak R):bK (eF a) = bK a:=by
  have:af (eF a) ↔ af a:=⟨fun h=>cg a ▸ bM h,bM⟩
  by_cases h:af a
  · simp only [bK,h,this.mpr h,ite_true]
  · simp only [bK,h,show ¬af (eF a) from fun x=>h (this.mp x),ite_false]
theorem bw {R u} {H:List (ak R)} {a} (hu:u = true) (h:A u H a):A u H (eF a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cg a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bM h))
  · exact Or.inl h
theorem dU {R} {a b:ak R} (op) (h:af a) (g:af b):af (az op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dV {R u} (op) {a b:ak R} {H}
    (h:af a ∨ af b) (ha:A u H a) (hb:A u H b):A u H (az op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [az,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [az,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [az,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [az,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [az,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [az,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [az,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [az,ite_true,Bool.or_true]⟩)
theorem bg {R u} {H v} (w:ak R) (h:A u H v):A u (w :: H) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem e9 {R u} (X:List (ak R)) {p H a b} (op) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q aj,Reach u X q aj ∧ A u aj (az op a b) ∧
      (∀ v,A u H v → A u aj v) ∧ q + bK a + bK b ≤ p + 1 + bK (az op a b):=by
  classical
  by_cases c:af a ∨ af b
  · refine ⟨p,H,hp,dV op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:af a <;> by_cases cb:af b
    · simp only [bK,ca,cb,dU op ca cb,ite_true];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬af a:=fun h=>c (Or.inl h)
    have cb : ¬af b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bg _ h,?_⟩
    simp only [bK,ca,cb,ite_false];omega
theorem dH {R u} {H:List (ak R)} {d a b} (hd:aF u d) (ha:A u H a) (hb:A u H b) :
    ∃ op x y,dh d a b = az op x y ∧ A u H x ∧ A u H y ∧ bK x = bK a ∧ bK y = bK b:=by
  rcases aG hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eF b,rfl,ha,bw hu hb,rfl,eI b⟩
  · exact ⟨false,eF a,b,rfl,bw hu ha,hb,eI a,rfl⟩
theorem eJ {R u} (X:List (ak R)) {p H a b} (d) (hd:aF u d) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q aj,Reach u X q aj ∧ A u aj (dh d a b) ∧
      (∀ v,A u H v → A u aj v) ∧ q + bK a + bK b ≤ p + 1 + bK (dh d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dH hd ha hb
  rw [e,← cx,← cy]
  exact e9 X op hp hx hy
theorem c6 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aA k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dp {R u} {bq:ak R} (nc : ¬af bq) {s ws}
    (h:Run u bq s ws) (X:List (ak R)) {p H}
    (hp:Reach u X p H) (hs:dR u H ws) :
    ∃ q aj,Reach u X q aj ∧ A u aj bq ∧ q + dA ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p H with
  | stop=>exact ⟨p,H,hp,hs _ (List.mem_cons_self ..),by simp only [dA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bK,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have go:dR u H _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp go
    exact ⟨q,W,hW,hv,by simpa only [dA,← (eq.map bK).sum_eq] using hl⟩
  | @two s a b ab op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eJ X op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dR u T (dh op a b :: aA ka a (aA kb b ab)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c6 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c6 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dy:=d1 a (aA kb b ab) ka
    have hlen' := d1 b ab kb
    rw [ci] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ci,ci]
    omega
def O (a:aE):ak aO:=fun r=>bit r a
def bJ (f:ak aO):aE:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem be (f:ak aO) (r:aO):bit r (bJ f) = f r:=by
  simp only [bit,bJ,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ce (v:aE):bJ (O v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact be (O v) ⟨j,hj⟩
theorem dX (f:ak aO):O (bJ f) = f:=by funext r;exact be f r
theorem hX (a:aE):O (e7 a) = eF (O a):=by funext r;exact cl _ _
theorem fL (d:Nat) (a b:aE):O (bx d a b) = dh d (O a) (O b):=by
  funext r;simp only [O,bU,dh];split_ifs <;> rfl
theorem eN {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aA d a l).map f = aA d (f a) (l.map f):=by cases d <;> rfl
theorem cC {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aA k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cY (k:Bool) (a:aE) (l:List aE) :
    (aA k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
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
theorem eL {u} {T:aE} {k S} (h:Live u T k S) (v:List aE)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (O T) k (v.map O):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ab:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aA kb b ab
    let tail:=aA ka a mid
    have er:ab.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ab:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ab:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ab.Nodup:=Finset.nodup_toList _
    have bm:=cC kb b ab hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aA];rw [h];exact ar
      · dsimp only [mid,aA];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cC ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aA ka a (aA kb b ab)).toFinset = U
      rw [cY,cY,er]
      exact bV a b U
    have hf:bx d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bx d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bx d a b :: aA ka a (aA kb b ab)).map O) at progress
    rw [List.map_cons,eN,eN,fL] at progress
    have perm:(a :: b :: ab).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem ge (f:ak aO):bJ (eF f) = e7 (bJ f):=by
  rw [← ce (e7 (bJ f)),hX,dX]
theorem eX (d:Bool) (f g:ak aO):bJ (az d f g) = bR d (bJ f) (bJ g):=by
  apply aS;intro r;rw [be,bO,be,be];cases d <;> rfl
theorem bZ {u} {H:List (ak aO)} {a} (h:A u H a) :
    cG u ((H.map bJ).map (cp u)) (bJ a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bS
    cases b
    · exact Or.inl (aS fun i=>(be _ i).trans (aW i).symm)
    · exact Or.inr (aS fun i=>(be _ i).trans (bi i).symm)
  · have:=ge a
    refine Or.inl ?_
    rw [← fK,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dP {u} {X:List (ak aO)} {p H}
    (h:Reach u X p H) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (H.map bJ).map (cp u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (X.map bJ).map (cp u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p H a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eX] at sub
    have rep:=d6 d (bZ ha) (bZ hb)
    obtain ⟨k',S',hk,run',sub'⟩:=d7 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aR (a:aE):Bool := !(bit 0 a)
theorem fJ {u} {w:List aE} (h:w.all aR = true):w.map (cp u) = w:=by
  have e:w.map (cp u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fq (by have hw:=List.all_eq_true.mp h a ha;simp only [aR,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fu {u} {X:List aE} {p H T} (hp:aB T) (nT:aR T = true) (nR:X.all aR = true)
    (h:Reach u (X.map O) p H) (hit:A u H (O T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ X:=by
  have hm:=bZ hit
  rw [ce] at hm
  unfold cG at hm
  rw [fq (by simp only [aR,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dP h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(X.map O).map bJ = X:=by simp only [List.map_map,Function.comp_def,ce,List.map_id']
  rw [e,fJ nR] at hs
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
theorem da {u T k S} (h:Live u T k S) (X:List aE) (a:aE)
    (sub : ∀ v ∈ S,v ∈ X) (r s:aO) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ X,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bI h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cI {u T k S} (h:Live u T k S) (none:u = false) {r s:aO}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bU] at hp hn
      subst none
      rcases aG hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def ig (u:Bool) (X:List aE) (T:aE) (L:Nat):Prop :=
  ∀ p H,Reach u (X.map O) p H → A u H (O T) → L ≤ p
def ac (u:Bool) (T:aE) (cap:Nat) (S:Finset aE):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def de (T:aE) (X:List aE) (a:aE):Prop :=
  ∃ r s:aO,bit r T ≠ bit s T ∧ ∀ v ∈ X,v ≠ a → bit r v = bit s v
theorem dj {u X T L} (hp:aB T) (nT:aR T = true) (nR:X.all aR = true)
    (essential : ∀ a ∈ X,de T X a)
    (noRun:ac u T L X.toFinset):ig u X T (L + 1):=by
  intro p H h ha
  obtain ⟨k,S,hk,run,hs⟩:=fu hp nT nR h ha
  have he:X.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact da run X a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bQ {v:aE} (hv:aB v) : ¬af (O v):=by
  rintro ⟨b,h⟩
  have hr:cG false [] v:=by
    apply bS
    cases b
    · exact Or.inl (aS fun i=>(congrFun h i).trans (aW i).symm)
    · exact Or.inr (aS fun i=>(congrFun h i).trans (bi i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aE:=BitVec.ofNat 64 a
def bz:Nat:=18446744073709551615
def eC (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fy (w p:Nat):eC w p = w.testBit p:=by
  unfold eC
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eD (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem al (r:aO) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aq (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bA (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cw (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem hU {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bY (w p:Nat):eD w (Nat.pow 2 p) = w.testBit p:=by
  unfold eD
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aq,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aq,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [hU hnz];rfl
theorem gg (o a b:Nat):W (nb o a b) = bx o (W a) (W b):=by
  apply aS;intro r;rw [bU,al,al,al]
  by_cases h0:o = 0
  · subst h0;exact aq a b _
  by_cases h1:o = 1
  · subst h1;exact bA a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cw,aq];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [hU h0,hU h1,hU h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cw,aq];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gj (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aF u e ∧ ∀ a b,bx o a b = bx e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bx,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem iG:W bz = dd:=by
  apply aS;intro r;rw [al,bi];revert r;decide +kernel
theorem ii {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bc (R:List Nat):List aE:=R.map fun i=>W (xN i)
def fP (u:Bool) (R:List Nat) (T L:Nat):Prop:=ig u (bc R) (W T) L
def bh (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bc R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev jh (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aR (W T) = true ∧ (bc R).Nodup ∧ (bc R).all aR = true ∧
  (∀ a ∈ bc R,de (W T) (bc R) a) ∧ aB (W T)
theorem bN {T R E} (h:bh T R E = true):jh T R:=by
  simp only [bh,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bc R,de (W T) (bc R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [al,al];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [al,al]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(al 0 T).trans h0;simp only [aR,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(al 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aR,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aW,aW] at hd;exact hd rfl
      · intro hh;rw [hh,bi,bi] at hd;exact hd rfl
theorem jl {u T R E K} (hB:bh T R E = true) (h:ac u (W T) K (bc R).toFinset) :
    fP u R T (K + 1):=by
  have b:=bN hB
  exact dj b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem ec : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aX (ws:List aE) (a b:aE) (d:Nat) (ka kb:Bool):List aE :=
  bx d a b :: aA ka a (aA kb b ((ws.erase a).erase b))
theorem dZ {l:List aE} (h:l.Nodup) (a:aE):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fS {u} {T:aE} {cap:Nat} {ws:List aE} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aF u d → ∀ ka kb,a ≠ b → bx d a b ∉ ws →
      aB (bx d a b) → (aX ws a b d ka kb).length ≤ cap →
      ac u T (cap - 1) (aX ws a b d ka kb).toFinset) :
    ac u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bx d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dr tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ab:=(ws.erase a).erase b
    have er:ab.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ab = (ws.erase a).erase b by rfl,dZ (hn.erase _) b,dZ hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aA ka a (aA kb b ab)).toFinset = U:=by
      rw [cY,cY,er,he,her]
      exact bV a b U
    have rn:ab.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ab:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ab:=(hn.erase a).not_mem_erase
    have nk:=cC kb b ab rn br
    have ax:a ∉ aA kb b ab:=by cases hkb:kb;exact ar;simp only [aA,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aX ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cC ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aX ws a b d ka kb).toFinset = insert (bx d a b) U:=by
      change (bx d a b :: aA ka a (aA kb b ab)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fY tail
    have len:(aX ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ey (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bC (ab:List Nat) (a b z:Nat) (ka kb:Bool):List aE:=W z :: aA ka (W a) (aA kb (W b) (ab.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aZ (ab:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ab else ab) else bif kb then b :: ab else ab)
theorem dJ (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aZ ab a b z ka kb).map W).toFinset = (bC ab a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aZ,bC,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fd (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aZ ab a b z ka kb).length = (bC ab a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aZ,bC,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fe {ab:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aZ ab a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ab:=by
  cases ka <;> cases kb <;> simp only [aZ,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fX {ab:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bC ab a b z ka kb).Nodup) :
    ((aZ ab a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aZ ab a b z ka kb).map W).toFinset.card = (bC ab a b z ka kb).length:=by
    rw [dJ,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fd]
def kA:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>kA xs n
theorem ex : ∀ {l:List α} {n:Nat} {x:α},kA l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (ex h)
def iH:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && iH (y :: l)
theorem gh {l:List Nat} (h:iH l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [iH,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [iH,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fQ {l:List Nat} (h:iH l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gh h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ii (h2 x hx) (h2 y hy) e⟩
def df (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ac u (W T) k (s.map W).toFinset
theorem e8 (u T k):df u T k []:=fun _ h=>by cases h
private lemma bf {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dd) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bz || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bz || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact iG))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aC {u R T E K W'} (hB:bh T R E = true) (hI:df u T K W')
    (h:W'.contains (R.map xN) = true):fP u R T (K + 1):=by
  apply jl hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bc,List.map_map,Function.comp_def] using this
def I {R S:Type} (rows:S → R) (a:ak R):ak S:=fun r=>a (rows r)
theorem dY {R S:Type} (rows:S → R) (k:Bool) (a:ak R) (ws) :
    (aA k a ws).map (I rows) = aA k (I rows a) (ws.map (I rows)):=by cases k <;> rfl
theorem cN {R S:Type} (rows:S → R) (d) (a b:ak R) :
    I rows (dh d a b) = dh d (I rows a) (I rows b):=by unfold dh;split_ifs <;> rfl
theorem ez {R S:Type} {u} (rows:S → R) {bq s ws} (h:Run u bq s ws) :
    Run u (I rows bq) s (ws.map (I rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dY,cN] at ih ⊢;exact Run.two op hd ka kb ih
theorem dB {R S:Type} {u} (rows:S → R) {bq s ws} (h:Run u bq s ws)
    (nc : ¬af (I rows bq)) {X:List (ak S)} {p H L}
    (hp:Reach u X p H) (hs:dR u H (ws.map (I rows)))
    (hl : ∀ q bs,Reach u X q bs → A u bs (I rows bq) → L ≤ q) :
    L + dA (ws.map (I rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dp nc (ez rows h) X hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aD:=Nat × Nat × List Nat × Bool
def cA (u:Bool) (R:List Nat) (T:Nat) (s:aD):Prop :=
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
def eV (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eV d l)
def ff (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>ff u (bif ey u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eK (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aO → aO) (v:Nat):ak aO:=I f (O (W v))
def PS (u:Bool) (f:aO → aO) (H:List (ak aO)) (P:List Nat):Prop := ∀ v ∈ P,A u H (RF f v)
theorem cv (f:aO → aO) (v:Nat) (r:aO):RF f v r = v.testBit (f r).val:=al _ _
theorem dE {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [al] at h;rw [cv,cv]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eA {f:aO → aO}:RF f 0 = fun _=>false:=by funext r;rw [cv];exact Nat.zero_testBit _
theorem gR {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fx {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eF (RF f m):=by
  funext r;have h:=dom r;rw [al] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cv,cv]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gl {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bK (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:af (RF f v):=by
      rw [← dE dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eA];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gR dom];exact ⟨true,rfl⟩
    simp only [bK,c,↓reduceIte];exact Nat.le_refl 1
theorem ji {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P v} (hP:PS u f H P)
    (h:av u d P v = true):A u H (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dE dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eA];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gR dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fx dom] at e
    have e' := bw hu e;rwa [cg] at e'
theorem gO {u} {f:aO → aO} {X H p P} (o a b:Nat) (ho:ey u o = true) (hr:Reach u X p H) (hP:PS u f H P)
    (ha:A u H (RF f a)) (hb:A u H (RF f b)) :
    ∃ aj,Reach u X (p + 1) aj ∧ PS u f aj P ∧ A u aj (RF f (nb o a b)) ∧ ∀ v,A u H v → A u aj v:=by
  obtain ⟨e,he,heq⟩:=gj u o ho
  have hn:RF f (nb o a b) = dh e (RF f a) (RF f b):=by unfold RF;rw [gg,heq,fL,cN]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dH (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bg _ (hP v hv),?_,fun v hv=>bg _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fB {u} {f:aO → aO} {H P} (hP:PS u f H P) (i:Nat):A u H (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eA⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem fZ {u} {f:aO → aO} {X} (cs:List (Nat × Nat × Nat)) {H p P} (hr:Reach u X p H)
    (hP:PS u f H P) : ∃ aj,Reach u X (p + cs.length) aj ∧ PS u f aj (ff u P cs):=by
  induction cs generalizing H p P with
  | nil=>exact ⟨H,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aj,Reach u X (p + 1) aj ∧ PS u f aj (bif ey u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:ey u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bg _ (hP v hv)⟩
      · obtain ⟨aj,h1,h2,h3,_⟩:=gO c.1 _ _ ho hr hP (fB hP c.2.1) (fB hP c.2.2)
        refine ⟨aj,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aj,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bP:=Nat × Nat × Nat × List Nat
def cB (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cB u d m)
def cm (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cm u d P vs (Nat.add acc 1)
    else if avD u d P m then cm u d P vs acc
    else none
def dq (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eh (u:Bool) (k:Nat) (ab:List Nat) (a b z:Nat) (ka kb:Bool) (c:bP):Bool :=
  match cm u c.1 c.2.2.2 ab 0 with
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
  · exact ji dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cB u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dE dom v]
    unfold cB at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fx dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bw hn.1 got
      rwa [cg] at out
    · exact got
theorem cQ {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) :
    ∀ (l:List Nat) (acc s0:Nat),cm u d P l acc = some s0 →
      (∀ v ∈ l,A u H (RF f v)) ∧ acc + eV d l = s0
  | [],acc,s0,h=>by
    simp only [cm,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eV,Nat.add_zero];exact h⟩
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eV d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cQ dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cP dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eV d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem ib {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eV d l ≤ dA (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ci];exact Nat.add_le_add (gl dom v) ih
theorem d0 {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ak aO)) :
    dq d ka a + dA l ≤ dA (aA ka (RF f a) l):=by
  cases ka
  · simp only [dq,aA,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gl dom a) _
theorem fD (f:aO → aO) (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bC ab a b z ka kb).map O).map (I f) =
      RF f z :: aA ka (RF f a) (aA kb (RF f b) (ab.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bC,aA,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gT (u:Bool) (_R:List Nat) (T:Nat) (c:bP):Prop :=
  ∃ (f:aO → aO) (X:List aE) (H:List (ak aO)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬af (I f (O (W T))) ∧ Reach u (X.map O) c.2.2.1 H ∧ PS u f H c.2.2.2 ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → c.2.1 ≤ p
theorem fR {u R T c k ab a b o ka kb} (hc:gT u R T c) (ho:ey u o = true)
    (nd:(bC ab a b (nb o a b) ka kb).Nodup)
    (h:eh u k ab a b (nb o a b) ka kb c = true) :
    ac u (W T) k (bC ab a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,X,H,dom,nc,hr,hP,lo⟩:=hc
  unfold eh at h
  cases hr0:cm u c.1 c.2.2.2 ab 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cQ dom hP ab 0 s0 hr0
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
        (eV c.1 ab + cn c.1 (nb o a b)) + (dq c.1 ka a + dq c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dq c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dq c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (X.map O) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u H v → A u bank' v) ∧
        k + q < c.2.1 + ((eV c.1 ab + cn c.1 (nb o a b)) + (dq c.1 ka a + dq c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aj,n1,n2,n3,n4⟩:=gO o a b ho hr hP (cP dom hP ha') (cP dom hP hb')
        refine ⟨_,aj,n1,n2,n3,n4,?_⟩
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
    have supp:dR u bank' (((bC ab a b (nb o a b) ka kb).map O).map (I f)):=by
      rw [fD]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aA kb (RF f b) (ab.map (RF f)),A u bank' v:=by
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
    have cT:=dB f (eL run _ nd rfl) nc r1 supp lo
    rw [fD,ci] at cT
    have m1:=d0 dom ka a (aA kb (RF f b) (ab.map (RF f)))
    have m2:=d0 dom kb b (ab.map (RF f))
    have m3:=ib dom ab
    have m4:=gl dom (nb o a b)
    omega
def bk (u:Bool) (Z:List aD) (c:Nat × List (Nat × Nat × Nat)):bP :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(ff u (eK s.1 s.2.2.1) c.2).map (cB u s.1))
theorem ei {u d} {f:aO → aO} {H P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f H P):PS u f H (P.map (cB u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cB
  dsimp only
  split
  · rename_i hn
    rw [fx dom]
    simp only [Bool.and_eq_true] at hn
    exact bw hn.1 (hP x hx)
  · exact hP x hx
theorem aL {u R T} {Z:List aD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cA u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bk u Z),gT u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,X,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (X.map O) (eK (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dE dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨H,b1,b2⟩:=fZ q.2 (Reach.start (u:=u) (X:=X.map O)) ps
  exact ⟨f,X,H,dom,nc,by simpa only [bk,Nat.zero_add] using b1,
    by simpa only [bk] using ei dom b2,lo⟩
def bo (f:aO → aO) (a:aE):=bJ fun r=>bit (f r) a
theorem aV (f:aO → aO) (a:aE) (r:aO):bit r (bo f a) = bit (f r) a:=be _ _
theorem fv (f:aO → aO) (d:Nat) (a b:aE):bo f (bx d a b) = bx d (bo f a) (bo f b):=by
  apply aS;intro r;simp only [aV,bU]
theorem fw (f:aO → aO) (onto:Function.Surjective f):Function.Injective (bo f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aV,aV,hr] at he
  exact he
theorem dm (f:aO → aO):bo f zero = zero ∧ bo f dd = dd:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aV f zero ⟨j,hj⟩).trans ((aW _).trans (aW ⟨j,hj⟩).symm)
  · exact (aV f dd ⟨j,hj⟩).trans ((bi _).trans (bi ⟨j,hj⟩).symm)
theorem eM {u T k S} (h:Live u T k S) (f:aO → aO) (onto:Function.Surjective f) :
    Live u (bo f T) k (S.image (bo f)):=by
  have inj:=fw f onto
  obtain ⟨fz,fo⟩:=dm f
  have pp (v) (p:aB v):aB (bo f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bo f (bx d a b) ∉ (insert a (insert b U)).image (bo f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fv] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gW:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gX:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def jj:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def db:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def ck (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (jj i)) (Nat.land v (gW i) <<< db i)) (Nat.land v (gX i) >>> db i)
def fN (i:Nat) (r:aO):aO :=
  if (gW i).testBit r.val then Fin.ofNat 64 (r.val + db i) else
    if (gX i).testBit r.val then Fin.ofNat 64 (r.val - db i) else r
def ea (i:Nat) (r:aO):Prop :=
  ((jj i).testBit r.val = true ∧ (fN i r).val = r.val ∧ (decide (db i ≤ r.val) && (gW i).testBit (r.val - db i)) = false ∧ (gX i).testBit (db i + r.val) = false) ∨
  ((jj i).testBit r.val = false ∧ db i ≤ r.val ∧ (fN i r).val = r.val - db i ∧ (gW i).testBit (r.val - db i) = true ∧ (gX i).testBit (db i + r.val) = false) ∨
  ((jj i).testBit r.val = false ∧ (fN i r).val = db i + r.val ∧ (decide (db i ≤ r.val) && (gW i).testBit (r.val - db i)) = false ∧ (gX i).testBit (db i + r.val) = true)
theorem cR : ∀ (i:Fin 5) (r:aO),ea i.val r ∧ fN i.val (fN i.val r) = r:=by
  unfold ea;decide +kernel
theorem dF (i:Nat) (hi:i < 5) (v:Nat):W (ck i v) = bo (fN i) (W v):=by
  apply aS;intro r;rw [al,aV,al]
  have e:(ck i v).testBit r.val = (((v.testBit r.val && (jj i).testBit r.val) ||
      (decide (db i ≤ r.val) && (v.testBit (r.val - db i) && (gW i).testBit (r.val - db i)))) ||
      (v.testBit (db i + r.val) && (gX i).testBit (db i + r.val))):=by
    have s1:((Nat.land v (gW i) <<< db i).testBit r.val) =
        (decide (db i ≤ r.val) && (Nat.land v (gW i)).testBit (r.val - db i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gW i))
    have s2:((Nat.land v (gX i) >>> db i).testBit r.val) =
        (Nat.land v (gX i)).testBit (db i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gX i))
    unfold ck;rw [bA,bA,s1,s2,aq,aq,aq]
  rw [e]
  rcases (cR ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fN i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (db i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fN i r).val = r.val - db i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fN i r).val = db i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (db i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bF (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>ck i v) v
theorem d5 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bF l a) = W (bF l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (ck i a) = W (ck i b):=d5 l hl' h
    rw [dF i hi a,dF i hi b] at e
    apply aS;intro r
    have e' := congrArg (bit (fN i r)) e
    rw [aV,aV,(cR ⟨i,hi⟩ r).2] at e'
    exact e'
def eW (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bF l T) T
theorem fr {u T k} (l:List Nat) (hT:eW T l = true) (s:List Nat)
    (h:ac u (W T) k ((s.map (bF l)).map W).toFinset):ac u (W T) k (s.map W).toFinset:=by
  simp only [eW,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ac u (W (bF l T)) k ((s.map (bF l)).map W).toFinset),
      ac u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bF [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ac u (W (ck i T)) k ((s.map (ck i)).map W).toFinset:=by
        apply ih hl' (ck i T) (s.map (ck i))
        have e1:(s.map (ck i)).map (bF l) = s.map (bF (i :: l)):=by rw [List.map_map];rfl
        have e2:bF l (ck i T) = bF (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fN i):=fun r=>⟨fN i r,(cR ⟨i,hi⟩ r).2⟩
      have r2:=eM run (fN i) onto
      rw [← dF i hi T] at r2
      apply hs' k' hk
      have e:((s.map (ck i)).map W).toFinset = (s.map W).toFinset.image (bo (fN i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dF i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev kD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gf:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bD (q:kD):gf :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def jk (T:Nat) (q:kD):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eC T q.1 && eC T q.2.2.2.1 && eC T q.2.2.2.2.2 &&
  !(eC T q.2.1) && !(eC T q.2.2.1) && !(eC T q.2.2.2.2.1)
theorem cH (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dG (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cH (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bX {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bG (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dG b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dv {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem ee {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aq,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dw {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← ee hv]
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
def aQ (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aQ N m) (Nat.pow 2 N))
theorem c7 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aQ N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aQ,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c7 N m x hx
    change x * (1 + aQ N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aQ N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aQ N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aQ N m * x * 2 ^ N < 2 ^ N + aQ N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aQ N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aQ N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aQ N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c8 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aQ N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aQ N (m + 1)) = 2 ^ N * Nat.mul x (aQ N m) + x:=by
      change x * (1 + aQ N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aQ N m)]
      rw [Nat.mul_comm (aQ N m) x,Nat.mul_comm (x * aQ N m) (2 ^ N)]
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
def bn (bT aY:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eD w m then bT else 0) (Nat.mul (bn bT aY w ms) aY)
theorem eR (N w:Nat) : ∀ P:List Nat,
    bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bn,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eR N w ps
    simp only [List.map_cons,bn,List.length_cons,Nat.succ_mul,bY]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eS (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bn,bA,bY]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have go:i' * N + N + j - N = i' * N + j:=by omega
      rw [go]
      exact eS N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ao (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eD w m then 1 else 0) (Nat.mul (ao w ms) 2)
theorem cu (w:Nat) : ∀ Q:List Nat,ao w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ao,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cu w qs
    simp only [List.map_cons,ao,List.length_cons,Nat.pow_succ,bY]
    change ((bif w.testBit q then 1 else 0) ||| (ao w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem du (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ao w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ao,bA,bY]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ao w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (ao w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ao w (qs.map (Nat.pow 2)) * 2 = ao w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (ao w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ao w (qs.map (Nat.pow 2)) * 2 = ao w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact du w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dK {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ac uB (W T) k (l.map W).toFinset:=by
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cI run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [al];exact hpi.2) (by rw [al];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [al] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bI run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [al,al,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [al,al];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dk:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dk fuel mid (xs.take mid)) (dk fuel (Nat.sub n mid) (xs.drop mid))
def bu (l:List α):Index α:=dk 16 l.length l
def cW:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>kA xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cW l i else cW r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cJ {eE:Index α} {i:Nat} {x:α} (h:cW eE i = some x) :
    x ∈ Index.flatten eE:=by
  induction eE generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact ex h
    | inr mid =>
      simp only [cW] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bP × List kD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bP:=t.1
def Tabs.kws (t:Tabs):List kD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ek (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bP) (_kwms:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ab:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cW cuts i with
    | some c=>eh u k ab a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match kA perms (Nat.div d nl),cW nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aZ ab a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bF l w) s))
    | _,_=>false
def aJ:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aJ ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cU (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D aw:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m au) then some hs
  else match hs with
    | h :: hs' => if ek u k n0 n1 nl cuts aI perms nx (D ++ aw) a b z ka kb h then some hs' else none
    | []=>none
def aK (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cK dC ah kz:Nat) (D aw hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ah kz
  match cU u au k rlen n0 n1 nl cuts aI perms nx D aw a b z true true (Nat.lor m0 (Nat.lor cK dC)) hs with
  | none=>none
  | some hs1 =>
  match cU u au k rlen n0 n1 nl cuts aI perms nx D aw a b z true false (Nat.lor m0 cK) hs1 with
  | none=>none
  | some hs2 =>
  match cU u au k rlen n0 n1 nl cuts aI perms nx D aw a b z false true (Nat.lor m0 dC) hs2 with
  | none=>none
  | some hs3 =>
  cU u au k rlen n0 n1 nl cuts aI perms nx D aw a b z false false m0 hs3
def bE (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cK b ub vb dC ah:Nat) (D aw hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aK true au k rlen n0 n1 nl cuts aI perms nx a b z0 cK dC ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aw hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
      else aK true au k rlen n0 n1 nl cuts aI perms nx a b z1 cK dC ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aw hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bz || mem1 z2 s then some hs2
      else aK true au k rlen n0 n1 nl cuts aI perms nx a b z2 cK dC ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aw hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bz || mem1 z3 s then some hs3
    else aK true au k rlen n0 n1 nl cuts aI perms nx a b z3 cK dC ah (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D aw hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bz || mem1 z0 s then some hs
      else aK false au k rlen n0 n1 nl cuts aI perms nx a b z0 cK dC ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aw hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bz || mem1 z1 s then some hs1
    else aK false au k rlen n0 n1 nl cuts aI perms nx a b z1 cK dC ah (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D aw hs1
def fb (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cK:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dC) :: bs,_ :: aw,_ :: sfs,aM,hs =>
    let h9:=match sfs with | x :: _=>x | []=>0
    let ah:=Nat.lor aM h9
    match bE u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK b ub vb dC ah D aw hs with
    | none=>none
    | some hs' => fb u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK (b :: D) bs aw sfs (Nat.lor aM dC) hs'
  | _,_,_,_,hs=>some hs
def fV (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cK) :: as,_ :: asWs,_ :: sfs,aM,hs =>
    match fb u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK D as asWs sfs aM hs with
    | none=>none
    | some hs' => fV u au k rlen n0 n1 nl cuts aI perms nx s (a :: D) as asWs sfs (Nat.lor aM cK) hs'
  | _,_,_,_,hs=>some hs
def jm (u:Bool) (bT aY co au:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bn bT aY w PM
  let vw:=Nat.mul (ao w QM) co
  let vw' := bif u then vw else Nat.sub au vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def ia (u:Bool) (T:Nat) (k n0 n1 nl bT aY co au:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aI:Index gf)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(iH s && !(mem1 T s)) then none
  else
    let cO:=s.map (jm u bT aY co au PM QM)
    fV u au k (s.length - 2) n0 n1 nl cuts aI perms nx s [] cO s (aJ cO) 0 hs
def ch (u:Bool) (T k n0 n1 nl bT aY co au:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aI:Index gf) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match ia u T k n0 n1 nl bT aY co au PM QM cuts aI perms nx s hs with
    | none=>false
    | some hs' => ch u T k n0 n1 nl bT aY co au PM QM cuts aI perms nx ss hs'
abbrev aU (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gT u R T c) ∧ t.kws.all (jk T) = true ∧ t.perms.all (eW T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dS (T:Nat) (t:Tabs):Bool :=
  t.kws.all (jk T) && t.perms.all (eW T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eC T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eC T n))
theorem aT {u R T t} (hc : ∀ c ∈ t.cuts,gT u R T c) (h:dS T t = true):aU u R T t:=by
  simp only [dS,fy,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fc {u R T t k aj o ab a b ja jb i} {ct:Index bP} {nx:Index (List Nat)} (ht:aU u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ s ∈ aj,ac u (W T) k (s.map W).toFinset)
    (ho4:ey u o = true) (nk:(bC ab a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aZ ab a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ek u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx ab a b (nb o a b) ja jb i = true) :
    ac u (W T) k (bC ab a b (nb o a b) ja jb).toFinset:=by
  unfold ek at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:kA t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cW nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dy,hall0⟩:=hi
        have hall : ∀ x ∈ aZ ab a b (nb o a b) ja jb,mem1 (bF l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (ex hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eW,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dJ]
        apply fr l hsym
        have go:(((aZ ab a b (nb o a b) ja jb).map (bF l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aZ ab a b (nb o a b) ja jb).map (bF l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bF l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d5 l hlt5 he⟩
          exact hgen _ (fX nk)
        have hcard:(s.map W).toFinset.card ≤ (((aZ ab a b (nb o a b) ja jb).map (bF l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dy]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le go hcard]
        exact hn s (hnx ▸ cJ hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cW ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fR (ht.1 q (hct ▸ cJ hg)) ho4 nk hi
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
theorem dL (u:Bool) (P Q:List Nat):ag u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aH {u P Q m1 m2 l1 l2} (h1:ag u P Q m1 l1) (h2:ag u P Q m2 l2) :
    ag u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bA,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bj {u P Q x} (hx:cS u P Q x):ag u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem ie (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ao w (Q.map (Nat.pow 2))) (aQ Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cS u P Q (w,bn (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bn (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bn (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ao w (Q.map (Nat.pow 2))) (aQ N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eR N w P
  have hvw:vw < 2 ^ (M * N):=c7 N M (ao w (Q.map (Nat.pow 2))) (cu w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dv
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=eS N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c8 N M (ao w (Q.map (Nat.pow 2))) (cu w Q) i j hi hj,du w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dw hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aq,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cw,etu,etv']
    simp only [↓reduceIte]
theorem d9 (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cS u P Q x) →
    ag u P Q ((aJ ws).headD 0) (ws.map Prod.fst)
  | [],_=>dL u P Q
  | x :: xs,hxs=>by
    have ih:=d9 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bj (hxs x (List.mem_cons_self ..))
    unfold aJ
    cases hs:aJ xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bA,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aH hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aH hx ih
theorem dM {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem el {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ag u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dv
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aq,dw hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cw,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bd (ab:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ab ++ z :: aA ja a (aA jb b [])).map W).toFinset = (bC ab a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bC,aA,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cV {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D aw hs hs' : List Nat} {extra:List Nat}
    (ht:aU u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ac u (W T0) k (sx.map W).toFinset)
    (ho4:ey u o = true) (nk:(bC (D ++ aw) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aZ (D ++ aw) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ aw).length) (hfit:(D ++ aw).length + (bl ja + bl jb) ≤ k)
    (hmc:ag u t.mts t.xts m ((D ++ aw) ++ extra))
    (hefin:(((D ++ aw) ++ extra).map W).toFinset = (bC (D ++ aw) a b (nb o a b) ja jb).toFinset)
    (hbr:cU u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
      D aw a b (nb o a b) ja jb m hs = some hs') :
    ac u (W T0) k (bC (D ++ aw) a b (nb o a b) ja jb).toFinset:=by
  unfold cU at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ek u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx (D ++ aw) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fc ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dK ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ef {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cK dC ah kz:Nat} {D aw hs hs' : List Nat}
    (ht:aU u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ac u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aF u o)
    (hperm:(a :: b :: (D ++ aw)).Perm s)
    (hfit:(D ++ aw).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ag u t.mts t.xts ah (D ++ aw))
    (hka:ag u t.mts t.xts cK [a]) (hkb:ag u t.mts t.xts dC [b])
    (hkz:ag u t.mts t.xts kz [nb o a b])
    (hchk:aK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
      a b (nb o a b) cK dC ah kz D aw hs = some hs') :
    ac u (W T0) k (bC (D ++ aw) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:ey u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [ey,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ aw)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bC (D ++ aw) a b z ja jb).Nodup:=by
    have n1:=cC jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aA jb (W b) ((D ++ aw).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aA,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cC ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ aw)).map W:=by
      rcases c6 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c6 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aZ (D ++ aw) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fe hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aK at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ aw).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set au:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aj.length
  set cuts:=ct
  set aI:=bu (t.kws.map bD)
  set m0:=Nat.lor ah kz
  cases h1:cU u au k (s.length - 2) n0 n1 nl cuts aI t.perms nx D aw a b z true true (Nat.lor m0 (Nat.lor cK dC)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cU u au k (s.length - 2) n0 n1 nl cuts aI t.perms nx D aw a b z true false (Nat.lor m0 cK) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cU u au k (s.length - 2) n0 n1 nl cuts aI t.perms nx D aw a b z false true (Nat.lor m0 dC) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (aH hkR hkz) (bd (D ++ aw) a b z false false) hchk
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aH (aH hkR hkz) hkb;rwa [List.append_assoc] at h) (bd (D ++ aw) a b z false true) h3
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aH (aH hkR hkz) hka;rwa [List.append_assoc] at h) (bd (D ++ aw) a b z true false) h2
        · exact cV ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aH (aH hkR hkz) (aH hka hkb);rwa [List.append_assoc] at h) (bd (D ++ aw) a b z true true) h1
theorem eT {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a ua va cK b ub vb dC ah o:Nat} {ja jb:Bool}
    {D aw hs hs_out:List Nat}
    (ht:aU u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ac u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aF u o)
    (hperm:(a :: b :: (D ++ aw)).Perm s) (hfit:(D ++ aw).length + (bl ja + bl jb) ≤ k)
    (ha:cS u t.mts t.xts (a,ua,va,cK)) (hb:cS u t.mts t.xts (b,ub,vb,dC))
    (hkR:ag u t.mts t.xts ah (D ++ aw))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dd)
    (hpk:bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
      s a ua va cK b ub vb dC ah D aw hs = some hs_out) :
    ac u (W T) k (bC (D ++ aw) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ef ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bj ha) (bj hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else aK false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cK dC ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aw hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bf hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dM (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aq,aq,bA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aq,aq];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bf hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dM (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aq,bA,aq,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bA,bA];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s then some hs
        else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cK dC ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aw hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s then some hs1
          else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
            a b (Nat.lor a b) cK dC ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aw hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cK dC ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aw hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bz || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=el (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aq,aq];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bz || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=el (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bA,bA];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bz || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=el (u:=true) (z:=nb 2 a b) (@bX ua ub _ ha.1) (@bX va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bG,bG,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cw,aq,cw,aq]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bz || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=el (u:=true) (z:=nb 3 a b) (@bX ub ua _ hb.1) (@bX vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bG,bG,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cw,aq,cw,aq]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fC {u:Bool} {au k rlen n0 n1 nl:Nat} {cuts:Index bP} {aI:Index gf}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cK:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aM:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cS u P Q x) → ag u P Q aM D →
    fb u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK D ws wsWs (aJ ws) aM hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ag u P Q ah (pW ++ bW) ∧
      bE u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK w.1 w.2.1 w.2.2.1 w.2.2.2 ah pW bW hs' = some hs_r:=by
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
      have hsuf:=d9 u P Q tl htl
      unfold fb at hgo
      cases hst:aJ tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aJ l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aJ;cases aJ tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aJ (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aJ;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ag u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aH hkP hsf_cov
        cases hpk_eq:bE u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aM sf) D tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨D,tlWs,Nat.lor aM sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ag u P Q (Nat.lor aM hd.2.2.2) (hd.1 :: D):=by
              have hc:=aH (bj hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aM = Nat.lor aM hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fb u au k rlen n0 n1 nl cuts aI perms nx s a ua va cK (hd.1 :: D) tl tlWs (aJ tl) (Nat.lor aM hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aM hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ah,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gV {u:Bool} {au k rlen n0 n1 nl:Nat} {cuts:Index bP} {aI:Index gf}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aM:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cS u P Q x) → ag u P Q aM D →
    fV u au k rlen n0 n1 nl cuts aI perms nx s D ws wsWs (aJ ws) aM hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bE u au k rlen n0 n1 nl cuts aI perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ah pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bE u au k rlen n0 n1 nl cuts aI perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ah pW bW hs' = some hs_r):=by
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
      unfold fV at hgo
      cases hst:aJ tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aJ l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aJ;cases aJ tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aJ (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aJ;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fb u au k rlen n0 n1 nl cuts aI perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aM hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fb u au k rlen n0 n1 nl cuts aI perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aJ tl) aM hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fC tl tlWs D aM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fC tl tlWs D aM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ag u P Q (Nat.lor aM hd.2.2.2) (hd.1 :: D):=by
              have hc:=aH (bj hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aM = Nat.lor aM hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fV u au k rlen n0 n1 nl cuts aI perms nx s (hd.1 :: D) tl tlWs (aJ tl) (Nat.lor aM hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aM hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem jg {u R T E t k aj s hs hs_out} {ct:Index bP} {nx:Index (List Nat)} (hB:bh T R E = true) (ht:aU u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ac u (W T) k (sx.map W).toFinset)
    (h:ia u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aQ t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bu (t.kws.map bD)) t.perms nx s hs = some hs_out) :
    ac u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bN hB
  unfold ia at h
  dsimp only at h
  cases hpre:iH s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fQ ha
    have lt:=(gh ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ii (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cO:=s.map (jm u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aQ t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cO.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cO,cS u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact ie u t.mts t.xts (lt w hw)
    apply fS ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dy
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
    have hgo' : fV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
        s [] cO s (aJ cO) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gV cO s [] 0 hs hs_out hfst.symm hwinfo (dL u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb},
        cS u t.mts t.xts (p1,u1,v1,k1) → cS u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ag u t.mts t.xts ah (pW ++ bW) →
        bE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bu (t.kws.map bD)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ah pW bW hs' = some hs_r →
        aF u o → W (nb o p1 p2) = bx d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ac u (W T) k (bC (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eT ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dy;unfold aX at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gg d a c) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aX bC;rw [gg];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dy;unfold aX at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fT hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gg];exact (eG hd _ _).symm) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bC (pW ++ bW) c a (nb (di d) c a) kb ka).toFinset:=by
        unfold aX bC;rw [gg,eG hd];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cZ {u R T E t k aj} {ct:Index bP} {nx:Index (List Nat)} (hB:bh T R E = true) (ht:aU u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ac u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ch u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aQ t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bu (t.kws.map bD)) t.perms nx Ws hs = true →
    df u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ch at hl
    cases h1:ia u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aQ t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bu (t.kws.map bD)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact jg hB ht hct hnx hn h1
      · exact cZ hB ht hct hnx hn ss hs' hl st hst
def gk (t:Tabs) (n0 n1 bT M N aY co au:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aY (Nat.pow 2 t.xts.length) &&
  Nat.beq bT (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq co (aQ t.xts.length t.mts.length) &&
  Nat.beq au (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ed (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bT M N aY co au:Nat) (PM QM:List Nat) (cuts:Index bP) (aI:Index gf):Prop :=
  bh T R E = true ∧ aU u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aY = Nat.pow 2 t.xts.length ∧
  bT = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  co = aQ t.xts.length t.mts.length ∧
  au = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aI = bu (t.kws.map bD)
theorem an {u R T E t n0 n1 bT M N aY co au PM QM cuts} (hB:bh T R E = true) (ht:aU u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gk t n0 n1 bT M N aY co au PM QM = true) :
    ed u R T E t n0 n1 bT M N aY co au PM QM cuts (bu (t.kws.map bD)):=by
  simp only [gk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dz {u R T E t k aj Wpart n0 n1 nl bT M N aY co au PM QM cuts aI} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ed u R T E t n0 n1 bT M N aY co au PM QM cuts aI)
    (hI:df u T k aj) (hnl:nl = aj.length) (hnx:(Index.flatten nx) = aj)
    (h:ch u T k n0 n1 nl bT aY co au PM QM cuts aI t.perms nx Wpart hs = true) :
    df u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cZ hB ht ecuts hnx hI Wpart hs h
def ij (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def hY (T:Nat):Nat:=if T.testBit 0 then T ^^^ bz else T
def ai:List aE:=bc [0,1,2,3,4,5]
def cd (r:aO) (i:Fin 6):Bool:=bit r (ai.getD i.val zero)
theorem ic:List.ofFn (fun i:Fin 6=>ai.getD i.val zero) = ai:=rfl
theorem h8 (r:aO):List.ofFn (cd r) = ai.map (bit r):=by rw [← ic,List.map_ofFn];rfl
theorem gS : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem d8 (r:aO) (i:Fin 6):cd r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (al r (xN 0)).trans (ec 0 r)
  | ⟨1,_⟩=>exact (al r (xN 1)).trans (ec 1 r)
  | ⟨2,_⟩=>exact (al r (xN 2)).trans (ec 2 r)
  | ⟨3,_⟩=>exact (al r (xN 3)).trans (ec 3 r)
  | ⟨4,_⟩=>exact (al r (xN 4)).trans (ec 4 r)
  | ⟨5,_⟩=>exact (al r (xN 5)).trans (ec 5 r)
theorem gd (r:aO):PEqualNP.MetaComplexity.tableIndex (cd r) = r.val:=by
  have he:cd r = fun i:Fin 6=>r.val.testBit i.val:=funext (d8 r)
  rw [he];exact gS r
theorem eY (T:Nat) : ∀ r:aO,bit r (W T) = ij T (cd r):=by
  intro r;rw [al];simp only [ij,gd]
theorem fO (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aO) :
    bit r ((bL C.gates ai).getD i zero) = (C.wires (List.ofFn (cd r))).getD i false:=by
  rw [← gi,ej _ _ _ (fun g hg=>(h g hg).1),h8];rfl
def fM (b0 b1 b2 b3 b4 b5:Bool):aO :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eB (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cd (fM b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [d8]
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
theorem eU (x:Fin 6 → Bool) :
    cd (fM (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eB]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem eZ {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bL C.gates ai).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ij T x:=by
  have heq' : (bL C.gates ai).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eU x]
  change (C.wires (List.ofFn (cd (fM (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fO C h C.output (fM (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',eY]
theorem gP {T_raw:Nat} {E} (hB:bh (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aP g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ij T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aP g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bz else T_raw)) k ai.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bz else T_raw
  have b:=bN hB
  have goalEq:(bL C.gates ai).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aO:=⟨j,hj⟩
    exact (fO C legal C.output r).trans ((computes (cd r)).trans (eY T_raw r).symm)
  have hnorm:cp u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(al 0 T_raw).trans hb0
      rw [ht,fq hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bz:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(al 0 T_raw).trans hb0
      rw [ht];unfold cp;simp only [hbw,Bool.true_and,ite_true]
      apply aS;intro r;rw [cl,al,al]
      have hfr:bz.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cX (u:=u) (bL C.gates ai) C.output
  unfold cG at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gU (u:=u) C.gates ai legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ai at sub
  rw [fJ b.2.2.2.1] at sub
  have eq:S = ai.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact da run ai a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gm {u:Bool} {T L:Nat} {E} (hB:bh T [0,1,2,3,4,5] E = true) (low:fP u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ai.toFinset:=by
  intro k small run
  have nd:ai.Nodup:=(bN hB).2.2.1
  have steps:=eL run ai nd rfl
  obtain ⟨q,H,built,hit,_⟩:=dp (bQ (bN hB).2.2.2.2.2) steps (ai.map O) Reach.start (fun _ h=>Or.inl h)
  have cT:=low q H built hit
  omega
theorem fU (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bB (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dy:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dy]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dy ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dy,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact fU g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cj (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aP g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aP,h,Bool.true_eq_false] at this
private lemma dx (gs:List Gate) (h:gs.countP aP = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aP g = true ∧
      (∀ x ∈ pre,aP x = false) ∧ (∀ x ∈ post,aP x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aP g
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
      have hz0:gs.countP aP = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aP x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cE (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cD (p q:Nat) (hle:p &&& q = p) :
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
private lemma dN {wa wb:List Bool} {va vb:Bool} (dy:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dy ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dy,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma eg (gs:List Gate) :
    gs.countP aP + gs.countP (fun q => !aP q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aP g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def iF (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dn {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (hY T) Tp = true)
    (hnm:iF T p0 p1 p2 p3 = true)
    (hB:bh Tp [0,1,2,3,4,5] E = true)
    (hf:fP true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ij T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bz else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bh (if T.testBit 0 then T ^^^ bz else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [iF,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aP:=by
    by_contra hlt2
    have hle1:C.gates.countP aP ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold ij;have:=gS ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aP) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aP g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bB C.gates (cj C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cD p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aP = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dx C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aP,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bB pre (cj pre lgpre hpre) (x p0) (x p1) rfl (cD p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bB pre (cj pre lgpre hpre) (x p1) (x p2) rfl (cD p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bB pre (cj pre lgpre hpre) (x p2) (x p3) rfl (cD p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cE,cE];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cE,cE];simp only [x,List.length_ofFn]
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
        have hstep23:=dN l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bB post (cj post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cc g hgop hpre01 hv1
        have hstep01:=dN l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bB post (cj post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eg C.gates
  have lt:C.gates.countP (fun q => !aP q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gP hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gm hB hf k (by omega) (hTpEq ▸ run)
def dI (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dI base n (Nat.div w base)
def fW (base kB:Nat) (kC:List Nat):List Nat :=
  kC.flatMap (dI base kB)
def em (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cq (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eC (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eC c 0
def en (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cq (em m i) r then Nat.pow 2 i else 0)) 0) 64

def ds (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=em m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eC (xN i) (en m r) == cq c r)) &&
  (List.range 64).all (fun r=>let q:=en m r;eC d q && ((eC T q ^^ fl) == eC G r))
theorem bt {R T R' E' G d k vs m fl} (b:bh G R' E' = true) (lo:fP true R' G k)
    (h:ds R T R' G d vs m fl = true):cA true R T (d,k,vs,fl):=by
  have bp:=bN b
  simp only [ds,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fy] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aO → aO:=fun r=>⟨en m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aO):bit (f r) (W d) = true:=(al _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bc R,A true ((bc R').map O) (I f (O a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=em m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cq c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [al]
      exact (he r.val r.isLt).trans (by simp only [cq,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:A true ((bc R').map O) (O (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:I f (O (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eC c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eC c 0)
        rw [al,al]
        exact (he r.val r.isLt).trans (by simp only [cq,hc,Bool.cond_false,j,fy])
      rw [e]
      cases hp:eC c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bw rfl av
  have e:I f (O (W T)) = if fl then eF (O (W G)) else O (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [al]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (al _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (en m r.val) = !(bit r (W G))
      rw [al,← hr,Bool.not_not]
  refine ⟨⟨f,bc R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bQ bp.2.2.2.2.2
    · intro hc
      apply bQ bp.2.2.2.2.2
      rw [← cg (O (W G))]
      exact bM hc
  · rw [e]
    cases fl
    · exact lo
    · intro p H hp ha
      change A true H (eF (O (W G))) at ha
      have hh:=bw rfl ha
      rw [cg] at hh
      exact lo p H hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fW b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bu ((U b n ws).take len)
def fa (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ab:=Nat.div w base
    let gates:=(dI 256 count ab).map fa
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ab (Nat.pow 256 count))
def dT (dict:Index Nat) (cT:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cT then dT dict cT xs ((cW dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dT dict cT xs ((row.take (Nat.sub x cT)).reverse)
def F (dict:Index Nat) (cT:Nat) (ws:List Nat):List (List Nat) :=
  dT dict cT ws []
abbrev L:=df true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=e8 true
theorem S {T R E t n0 n1 bT M N aY co au PM QM cuts aI k jf nl} {nx:Index (List Nat)}
    (hc:ed true R T E t n0 n1 bT M N aY co au PM QM cuts aI)
    (hp:L T k jf) (hn:nl = jf.length) (hx:Index.flatten nx = jf)
    (d:List (List Nat)) (hs:List Nat)
    (h:ch true T k n0 n1 nl bT aY co au PM QM cuts aI t.perms nx d hs = true) :
    L T (k + 1) d :=
  dz hs hc hp hn hx h
abbrev cf:=BinaryTree (Option Nat)
abbrev V (value:Nat):cf := .node (some value) .nil .nil
abbrev J (left right:cf):cf := .node none left right
def dg:Nat → Nat → List Nat → List cf → cf
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ab:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dg fuel ab more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dg fuel ab xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cf :=
  dg len shape (U b n ws) []
def dQ:cf → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dQ l (Nat.div w 2) else dQ r (Nat.div w 2)
def dl (eE:cf) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ab):=dQ eE w
      if Nat.beq v escape then Nat.mod ab b :: dl eE escape b fuel (Nat.div ab b)
      else v :: dl eE escape b fuel ab
def Y (eE:cf) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dl eE escape b 512)
abbrev ad R T (ss:List aD) := ∀ s ∈ ss,cA true R T s
theorem dc {R T}:ad R T []:=fun _ h=>by cases h
theorem bv {R T s ss} (h:cA true R T s) (hs:ad R T ss) :
    ad R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bh T R E = true
abbrev Lo R T k:=fP true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ed true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aQ n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ay (z:List aD):Index (Nat × List (Nat × Nat × Nat)) → Index bP
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bk true z))
  | .node (.inr k) l r=>Index.branch k (ay z l) (ay z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ae (z b):Index.flatten (ay z b) = (Index.flatten b).map (bk true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ay,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 40 18446744073709551616 32 [0xfafaaaaafafaaaaafafa0000fafa0000f5f5f0f0f5f5f0f0f500f500f500f500f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0f00000f0f00000eeeeeeeeeeeeeeeeececececececececd0d0d0d0d0d0d0d0ccccccccccccccccc8c8c8c8c8c8c8c8afaf0000afaf0000aaaafafaaaaafafaaaaaaaaaaaaaaaaaaa00aa00aa00aa00a0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888888888888888555500005555000050505050505050504444444444444444323232323232323222222222222222220f0f0a0a0f0f0a0a0f0f00000f0f00000f000f000f000f000a0a0a0a0a0a0a0a00aa00aa00aa00aa0000fafa0000fafa0000f0f00000f0f0,0xffffffff00000000fffff0f0fffff0f0ffffaaaaffffaaaaffff0000ffff0000fff0fff0fff0fff0ff0aff0aff0aff0aff00ff00ff00ff00fafafafafafafafa]
def fg:=0x7272727272727272
def gq:List Nat:=[0,1,2]
def jo:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem gp:Bp fg gq jo:=by decide +kernel
def iJ:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gY:ad gq fg iJ :=
  dc
def jn:=(BC [])
def kE:=ay iJ jn
def jp:Tabs:=((Index.flatten jn).map (bk true iJ),[],[],[1,4,5,6],[0,2,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jq:aU true gq fg jp :=
  aT (aL gY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:Cf gq fg jo jp 0 4 4 kE:=an gp jq (ae _ _) (by decide +kernel)
def jr:=F Wd 40 ((U 32 102 [0x6ab1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iI:Lo gq fg 3:=by
  have f2:=S iK (nx:=B []) (nl:=0) (Z fg 1) rfl rfl
  have q2:L fg 2 jr:=(f2 jr (U 2 512 []) (by decide +kernel))
  exact aC gp q2 (by decide +kernel)
def ep:=0x7a7a7a7a7a7a7a7a
def gF:List Nat:=[0,1,2]
def jH:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4)]
theorem g1:Bp ep gF jH:=by decide +kernel
def iQ:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g2:ad gF ep iQ :=
  dc
def jG:=(BC [])
def kI:=ay iQ jG
def jJ:Tabs:=((Index.flatten jG).map (bk true iQ),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:aU true gF ep jJ :=
  aT (aL g2 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fh:Cf gF ep jH jJ 0 5 3 kI:=an g1 jK (ae _ _) (by decide +kernel)
def ld:cf:=K 15 0x7914 64 682 [0x54d307691e28]
def g3:=F Wd 40 ((U 32 102 [0x34d]).take 2)
def kJ:=(B g3)
def g4:=F Wd 40 (Y ld 56 64 [0xb5863])
def kK:=(B g4)
def jL:=F Wd 40 ((U 32 102 [0x6ab1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jI:Lo gF ep 4:=by
  have f1:=S fh (nx:=B []) (nl:=0) (Z ep 0) rfl rfl
  have q1:L ep 1 g3:=(f1 g3 (U 2 512 []) (by decide +kernel))
  have e1:1 = g3.length:=by decide +kernel
  have f2:=S fh (nx:=kJ) q1 e1 rfl
  have q2:L ep 2 g4:=(f2 g4 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = g4.length:=by decide +kernel
  have f3:=S fh (nx:=kK) q2 e2 rfl
  have q3:L ep 3 jL:=(f3 jL (U 4 256 [0xb1]) (by decide +kernel))
  exact aC g1 q3 (by decide +kernel)
def es:=0x7c7c7c7c7c7c7c7c
def gG:List Nat:=[0,1,2]
def jN:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem iR:Bp es gG jN:=by decide +kernel
def iS:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:ad gG es iS :=
  dc
def jM:=(BC [])
def kM:=ay iS jM
def jO:Tabs:=((Index.flatten jM).map (bk true iS),[],[[],[1]],[2,3,4,5,6],[0,1,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:aU true gG es jO :=
  aT (aL g5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fi:Cf gG es jN jO 0 5 3 kM:=an iR jP (ae _ _) (by decide +kernel)
def lf:cf:=K 15 0x7914 64 682 [0x44e309695e28]
def g6:=F Wd 40 ((U 32 102 [0x34e]).take 2)
def kN:=(B g6)
def g7:=F Wd 40 (Y lf 56 64 [0xb5863])
def kO:=(B g7)
def jQ:=F Wd 40 ((U 32 102 [0x6ab1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Lo gG es 4:=by
  have f1:=S fi (nx:=B []) (nl:=0) (Z es 0) rfl rfl
  have q1:L es 1 g6:=(f1 g6 (U 2 512 []) (by decide +kernel))
  have e1:1 = g6.length:=by decide +kernel
  have f2:=S fi (nx:=kN) q1 e1 rfl
  have q2:L es 2 g7:=(f2 g7 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = g7.length:=by decide +kernel
  have f3:=S fi (nx:=kO) q2 e2 rfl
  have q3:L es 3 jQ:=(f3 jQ (U 4 256 [0xb1]) (by decide +kernel))
  exact aC iR q3 (by decide +kernel)
def eP:=0x37cc37cc37cc37cc
def f0:List Nat:=[0,1,2,3]
def jS:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,10,14),(3,0,8)]
theorem iT:Bp eP f0 jS:=by decide +kernel
def jW:List aD:=[(0x5555,4,[1,2,3],false)]
def iU:List aD:=jW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g8:ad f0 eP iU :=
  (show ad f0 eP jW from bv (bt (m:=0x6420) g1 jI (by decide +kernel)) (dc))
def jR:=(BC (JC 16 5 0x4714412212010))
def kQ:=ay iU jR
def jT:Tabs:=((Index.flatten jR).map (bk true iU),[],[],[2,3,6,7,8,9,10,12,13],[0,1,4,5,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:aU true f0 eP jT :=
  aT (aL g8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:Cf f0 eP jS jT 5 9 7 kQ:=an iT jU (ae _ _) (by decide +kernel)
def jV:=F Wd 40 ((U 64 85 [0x85a551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Lo f0 eP 5:=by
  have f4:=S iV (nx:=B []) (nl:=0) (Z eP 3) rfl rfl
  have q4:L eP 4 jV:=(f4 jV (U 8 170 [0x4688000000]) (by decide +kernel))
  exact aC iT q4 (by decide +kernel)
def fj:=0xe2e2e2e2e2e2e2e2
def gH:List Nat:=[0,1,2]
def jY:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6)]
theorem iW:Bp fj gH jY:=by decide +kernel
def iX:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g9:ad gH fj iX :=
  dc
def jX:=(BC [])
def kS:=ay iX jX
def jZ:Tabs:=((Index.flatten jX).map (bk true iX),[],[],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:aU true gH fj jZ :=
  aT (aL g9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iY:Cf gH fj jY jZ 0 4 4 kS:=an iW j0 (ae _ _) (by decide +kernel)
def j1:=F Wd 40 ((U 32 102 [0x6ab1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Lo gH fj 3:=by
  have f2:=S iY (nx:=B []) (nl:=0) (Z fj 1) rfl rfl
  have q2:L fj 2 j1:=(f2 j1 (U 2 512 []) (by decide +kernel))
  exact aC iW q2 (by decide +kernel)
def fk:=0xea22ea22ea22ea22
def gI:List Nat:=[0,1,2,3]
def j3:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,10,14),(3,3,11)]
theorem iZ:Bp fk gI j3:=by decide +kernel
def i0:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hA:ad gI fk i0 :=
  dc
def j2:=(BC [])
def kU:=ay i0 j2
def j4:Tabs:=((Index.flatten j2).map (bk true i0),[],[],[1,5,9,11,13,14,15],[0,2,3,4,6,7,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j5:aU true gI fk j4 :=
  aT (aL hA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:Cf gI fk j3 j4 0 7 9 kU:=an iZ j5 (ae _ _) (by decide +kernel)
def j6:=F Wd 40 ((U 64 85 [0x85a551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Lo gI fk 4:=by
  have f3:=S i3 (nx:=B []) (nl:=0) (Z fk 2) rfl rfl
  have q3:L fk 3 j6:=(f3 j6 (U 2 512 []) (by decide +kernel))
  exact aC iZ q3 (by decide +kernel)
def et:=0x3e3e3e3e3e3e3e3e
def gJ:List Nat:=[0,1,2]
def j8:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem i4:Bp et gJ j8:=by decide +kernel
def i5:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hD:ad gJ et i5 :=
  dc
def j7:=(BC [])
def kW:=ay i5 j7
def j9:Tabs:=((Index.flatten j7).map (bk true i5),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kc:aU true gJ et j9 :=
  aT (aL hD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf gJ et j8 j9 0 5 3 kW:=an i4 kc (ae _ _) (by decide +kernel)
def lg:cf:=K 15 0x7914 64 682 [0x6d844355ae28]
def hF:=F Wd 40 ((U 32 102 [0x375]).take 2)
def kX:=(B hF)
def hG:=F Wd 40 (Y lg 56 64 [0xce893])
def kY:=(B hG)
def kf:=F Wd 40 ((U 32 102 [0x6ab1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kV:Lo gJ et 4:=by
  have f1:=S fm (nx:=B []) (nl:=0) (Z et 0) rfl rfl
  have q1:L et 1 hF:=(f1 hF (U 2 512 []) (by decide +kernel))
  have e1:1 = hF.length:=by decide +kernel
  have f2:=S fm (nx:=kX) q1 e1 rfl
  have q2:L et 2 hG:=(f2 hG (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = hG.length:=by decide +kernel
  have f3:=S fm (nx:=kY) q2 e2 rfl
  have q3:L et 3 kf:=(f3 kf (U 4 256 [0x39]) (by decide +kernel))
  exact aC i4 q3 (by decide +kernel)
def eQ:=0x3fee3fee3fee3fee
def f9:List Nat:=[0,1,2,3]
def kh:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,10,14),(3,0,8)]
theorem i6:Bp eQ f9 kh:=by decide +kernel
def kl:List aD:=[(0x5555,4,[1,2,3],false)]
def i7:List aD:=kl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:ad f9 eQ i7 :=
  (show ad f9 eQ kl from bv (bt (m:=0x6420) g1 jI (by decide +kernel)) (dc))
def kg:=(BC (JC 16 5 0x4714412212010))
def k0:=ay i7 kg
def ki:Tabs:=((Index.flatten kg).map (bk true i7),[],[],[1,2,3,5,6,7,8,9,10,11,12,13],[0,4,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kj:aU true f9 eQ ki :=
  aT (aL hH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i8:Cf f9 eQ kh ki 5 12 4 k0:=an i6 kj (ae _ _) (by decide +kernel)
def kk:=F Wd 40 ((U 64 85 [0x85a551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:Lo f9 eQ 5:=by
  have f4:=S i8 (nx:=B []) (nl:=0) (Z eQ 3) rfl rfl
  have q4:L eQ 4 kk:=(f4 kk (U 8 170 [0x8d1000]) (by decide +kernel))
  exact aC i6 q4 (by decide +kernel)
def ew:=0x1c1c1c1c1c1c1c1c
def gL:List Nat:=[0,1,2]
def kn:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem gK:Bp ew gL kn:=by decide +kernel
def jc:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hJ:ad gL ew jc :=
  dc
def km:=(BC [])
def k3:=ay jc km
def ko:Tabs:=((Index.flatten km).map (bk true jc),[],[[]],[2,3,4],[0,1,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:aU true gL ew ko :=
  aT (aL hJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf gL ew kn ko 0 3 5 k3:=an gK kp (ae _ _) (by decide +kernel)
def lh:cf:=K 21 0x1f2164 64 682 [0x113ca1e8695e185d6]
def hK:=F Wd 40 ((U 64 85 [0x1a5e8595]).take 5)
def k4:=(B hK)
def hL:=F Wd 40 (Y lh 56 64 [0x1526cf6d76c7])
def k5:=(B hL)
def kq:=F Wd 40 ((U 32 102 [0x6ab1]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:Lo gL ew 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z ew 0) rfl rfl
  have q1:L ew 1 hK:=(f1 hK (U 2 512 []) (by decide +kernel))
  have e1:2 = hK.length:=by decide +kernel
  have f2:=S fn (nx:=k4) q1 e1 rfl
  have q2:L ew 2 hL:=(f2 hL (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = hL.length:=by decide +kernel
  have f3:=S fn (nx:=k5) q2 e2 rfl
  have q3:L ew 3 kq:=(f3 kq (U 4 256 [0x63]) (by decide +kernel))
  exact aC gK q3 (by decide +kernel)
def dW:=0x37f237f237f237f2
def ga:List Nat:=[0,1,2,3]
def kt:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem jd:Bp dW ga kt:=by decide +kernel
def ky:List aD:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
def je:List aD:=ky
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hO:ad ga dW je :=
  (show ad ga dW ky from bv (bt (m:=0x6420) iR kL (by decide +kernel)) (bv (bt (m:=0x6412) gK i9 (by decide +kernel)) (bv (bt (m:=0x6042) gp iI (by decide +kernel)) (dc))))
def ks:=(BC (JC 32 4 0x4408520))
def k7:=ay je ks
def ku:Tabs:=((Index.flatten ks).map (bk true je),[],[[]],[1,4,5,6,7,8,9,10,12,13],[0,2,3,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:aU true ga dW ku :=
  aT (aL hO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf ga dW kt ku 4 10 6 k7:=an jd kv (ae _ _) (by decide +kernel)
def lc:cf:=K 19 0x7a298 64 682 [0x45411a563e28821]
def li:cf:=K 9 0x1e0 8 1365 [0x2318]
def hR:=F Wd 40 (Y lc 56 64 [0x1915c277])
def k8:=(B hR)
def hS:=F Wd 40 (Y lc 56 64 [0x44ee91dfc3be7])
def k9:=(B hS)
def kx:=F Wd 40 ((U 64 85 [0x85a551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k6:Lo ga dW 6:=by
  have f3:=S fp (nx:=B []) (nl:=0) (Z dW 2) rfl rfl
  have q3:L dW 3 hR:=(f3 hR (U 2 512 []) (by decide +kernel))
  have e3:2 = hR.length:=by decide +kernel
  have f4:=S fp (nx:=k8) q3 e3 rfl
  have q4:L dW 4 hS:=(f4 hS (U 8 170 [0x2a0184d]) (by decide +kernel))
  have e4:3 = hS.length:=by decide +kernel
  have f5:=S fp (nx:=k9) q4 e4 rfl
  have q5:L dW 5 kx:=(f5 kx (Y li 4 8 [0xc7f5faaaa80cc0]) (by decide +kernel))
  exact aC jd q5 (by decide +kernel)
def cL:=0x7f207f207f207f2
def d2:List Nat:=[0,1,2,3]
def il:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem gr:Bp cL d2 il:=by decide +kernel
def ip:List aD:=[(0xaaaa,3,[1,2,3],true),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,1,3],false)]
def gt:List aD:=ip
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gu:ad d2 cL gt :=
  (show ad d2 cL ip from bv (bt (m:=0x6421) iW kR (by decide +kernel)) (bv (bt (m:=0x6402) i4 kV (by decide +kernel)) (bv (bt (m:=0x6412) gK i9 (by decide +kernel)) (bv (bt (m:=0x6042) gp iI (by decide +kernel)) (dc)))))
def ik:=(BC (JC 32 12 0x424a0448a2d44526922510c418811248528))
def jt:=ay gt ik
def im:Tabs:=((Index.flatten ik).map (bk true gt),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:aU true d2 cL im :=
  aT (aL gu (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eo:Cf d2 cL il im 12 8 8 jt:=an gr iL (ae _ _) (by decide +kernel)
def ju:cf:=K 31 0x77262c98 64 682 [0x5698e04040ab862703e11a1a]
def kF:cf:=K 25 0x1f31868 16 1024 [0x31ba87620594c]
def fE:=F Wd 40 (Y ju 56 64 [0xe4693e591a4f1])
def jv:=(B fE)
def fF:=F Wd 40 (Y ju 56 64 [0xdace9ba7ca9f16a9f66a9fba7d154f93])
def jw:=(B fF)
def io:=F Wd 40 ((U 64 85 [0x85a551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem js:Lo d2 cL 6:=by
  have f3:=S eo (nx:=B []) (nl:=0) (Z cL 2) rfl rfl
  have q3:L cL 3 fE:=(f3 fE (U 16 128 [0x7878]) (by decide +kernel))
  have e3:4 = fE.length:=by decide +kernel
  have f4:=S eo (nx:=jv) q3 e3 rfl
  have q4:L cL 4 fF:=(f4 fF (U 16 128 [0x526116a29cd1592592ef30b]) (by decide +kernel))
  have e4:7 = fF.length:=by decide +kernel
  have f5:=S eo (nx:=jw) q4 e4 rfl
  have q5:L cL 5 io:=(f5 io (Y kF 12 32 [0xbc2884aaafd730d0338692313f55]) (by decide +kernel))
  exact aC gr q5 (by decide +kernel)
def dO:=0xf8c8f8c8f8c8f8c8
def eO:List Nat:=[0,1,2,3]
def ir:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,4,12)]
theorem gw:Bp dO eO ir:=by decide +kernel
def gx:List aD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gy:ad eO dO gx :=
  dc
def iq:=(BC [])
def jy:=ay gx iq
def it:Tabs:=((Index.flatten iq).map (bk true gx),[],[],[3,6,7,11,12,13,14,15],[0,1,2,4,5,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:aU true eO dO it :=
  aT (aL gy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:Cf eO dO ir it 0 8 8 jy:=an gw iM (ae _ _) (by decide +kernel)
def iu:=F Wd 40 ((U 64 85 [0x85a551]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:Lo eO dO 4:=by
  have f3:=S gZ (nx:=B []) (nl:=0) (Z dO 2) rfl rfl
  have q3:L dO 3 iu:=(f3 iu (U 2 512 []) (by decide +kernel))
  exact aC gw q3 (by decide +kernel)
def cr:=0x737f2f20737f2f2
def d3:List Nat:=[0,1,2,3,4]
def iw:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,20,28),(4,0,16)]
theorem gz:Bp cr d3 iw:=by decide +kernel
def iz:List aD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],true),(0x33333333,5,[0,2,3,4],false),(0xcc00cc,4,[0,2,4],false),(0xf000f,3,[0,1,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],true)]
def gA:List aD:=iz
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:ad d3 cr gA :=
  (show ad d3 cr iz from bv (bt (m:=0x86420) iT kP (by decide +kernel)) (bv (bt (m:=0x86421) iZ kT (by decide +kernel)) (bv (bt (m:=0x86402) i6 kZ (by decide +kernel)) (bv (bt (m:=0x60412) gK i9 (by decide +kernel)) (bv (bt (m:=0x60042) gp iI (by decide +kernel)) (bv (bt (m:=0x80642) jd k6 (by decide +kernel)) (bv (bt (m:=0x81642) gr js (by decide +kernel)) (bv (bt (m:=0x18642) gw jx (by decide +kernel)) (dc)))))))))
def iv:=(IC 16 (BC (JC 64 16 0x41801ae96aa5a6968a58e962a586960a50e940a6842a5069)) (IC 16 (BC (JC 64 16 0x42c5a506a808c18741c88018441aa110728741a8859e205a2ac107121448)) (BC (JC 64 15 0x1af16ac605aaa816ac9a7168c605a3263c6390aa8d42a987161450f12264891))))
def jA:=ay gA iv
def ix:Tabs:=((Index.flatten iv).map (bk true gA),[],[[]],[1,4,6,7,9,12,13,14,15,16,18,20,21,24,25,26],[0,2,3,8,10,11,19,22,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:aU true d3 cr ix :=
  aT (aL gB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dD:Cf d3 cr iw ix 47 16 14 jA:=an gz iN (ae _ _) (by decide +kernel)
def iO:cf:=K 57 0x1dc712769917264 64 682 [0x21a99800e2678b91a445b5f4d2286568ae995d5080c1]
def kG:cf:=K 95 0x798dcb25c4f264e26b327854 64 682 [0x40274ebc05d65258de1d114399c6aeb6aa6892181b60c2ca341246b2b9e27c84d53d2119]
def fG:=F Wd 40 (Y iO 56 64 [0x790dae97c650979c00])
def jB:=(B fG)
def fH:=F Wd 40 (Y iO 56 64 [0xa77afbbcb777ae32a5eb384bca4d2f8f8bc83dd1cb698bcacdd396d7072f59425e570697acada27794c5e56d04bd6501395c1f3])
def jC:=(B fH)
def fI:=F Wd 40 (Y iO 56 64 [0x1bd6544eb517f17acf7796d74bcae0e5e57469795db4bca825e5773])
def jD:=(B fI)
def iy:=F Wd 40 ((U 64 85 [0x2485a551]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:Lo d3 cr 8:=by
  have f4:=S dD (nx:=B []) (nl:=0) (Z cr 3) rfl rfl
  have q4:L cr 4 fG:=(f4 fG (U 2 512 []) (by decide +kernel))
  have e4:3 = fG.length:=by decide +kernel
  have f5:=S dD (nx:=jB) q4 e4 rfl
  have q5:L cr 5 fH:=(f5 fH (U 64 85 [0x4807a8528528501014a10412030619bd061961969a6585d1aecaecb2b0404c25264c2c4140dc666d74306d76d771c6d765142509304049f05d05fbc048d]) (by decide +kernel))
  have e5:17 = fH.length:=by decide +kernel
  have f6:=S dD (nx:=jC) q5 e5 rfl
  have q6:L cr 6 fI:=(f6 fI (Y kG 47 64 [0x14588f9705216b8dffbcaaaaac4f791eebcaaaa9226489aaaf2aa48992276db6aaaf2ab76db6730a6d11cc30b9bcd37b051de18590b97c922116b5a46c9fd9fa6,0xa646570b8d8f83deff6f7c7bfd09cbcf6384e390b6fdbf7f173b8e3eff93f8f5c25e0a0050400b6fdb9fa7bc103b1747ae377fca29b4df9451f389e6796ddd1,0x1c1562949d2749d4a5a1ffed3835292fd71f1f0929f73f6dbd2ba1be9fd1bb361aefb0dd5b05fae3e3e3f7eddddf83f6db4bbf19cb689b33923b766467277ca1,0x30dddddfc0ffd3d86eeee67bfcf7b0ddddd59acad65ddd86eea6d65ff0e56b2b5952165905c1705ec8288a226ec82b85c0367f7ec8ff3]) (by decide +kernel))
  have e6:10 = fI.length:=by decide +kernel
  have f7:=S dD (nx:=jD) q6 e6 rfl
  have q7:L cr 7 iy:=(f7 iy (U 64 85 [0x4c2082082c6fdf409308208238f38f08209308238f38fccdd8d082082cb0378d4d3cd38d]) (by decide +kernel))
  exact aC gz q7 (by decide +kernel)
def c9:=0x113f1f3faa0cae0c
def d4:List Nat:=[0,1,2,3,4,5]
def iB:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,10,26),(5,0,32)]
theorem gC:Bp c9 d4 iB:=by decide +kernel
def iE:List aD:=[(0xaaaaaaaaaaaaaaaa,8,[1,2,3,4,5],false)]
def gD:List aD:=iE
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:ad d4 c9 gD :=
  (show ad d4 c9 iE from bv (bt (m:=0xa86421) gz jz (by decide +kernel)) (dc))
def iA:=(IC 16 (BC (JC 16 16 0x8d16a16818618516716616518318116216012112010221)) (IC 16 (BC (JC 16 16 0x8416414714614514418218016316114314214114012318e1)) (BC (JC 16 9 0x8f18c18b18a18918816b1691871))))
def jF:=ay gD iA
def iC:Tabs:=((Index.flatten iA).map (bk true gD),[],[],[2,3,9,10,13,15,18,25,29,31,32,37,44,53,56,60],[0,1,5,6,7,8,12,14,16,17,26,45,57,58,59,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:aU true d4 c9 iC :=
  aT (aL gE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g0:Cf d4 c9 iB iC 41 16 16 jF:=an gC iP (ae _ _) (by decide +kernel)
def kH:cf:=K 83 0x7e4c9a51f264e4c9e4c64 64 682 [0x2ca247185103002a48a270669648e28607de75c6da6585d65544d24503ce34c]
def iD:=F Wd 40 ((U 64 85 [0x9e485a551]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jE:Lo d4 c9 9:=by
  have f8:=S g0 (nx:=B []) (nl:=0) (Z c9 7) rfl rfl
  have q8:L c9 8 iD:=(f8 iD (Y kH 41 64 [0x319098c07f3d71db210b4213001ffe33efdf7ce73e9aa8ac8f3d2df78825d7f279dcb0cd14def7b1c7aeb555555555555]) (by decide +kernel))
  exact aC gC q8 (by decide +kernel)

def raw:Nat:=17203997693235646963
def wit:Circuit:=⟨[⟨.and,[3,0]⟩,⟨.or,[6,5]⟩,⟨.or,[6,1]⟩,⟨.not,[8]⟩,⟨.or,[9,2]⟩,⟨.and,[4,3]⟩,⟨.and,[8,5]⟩,⟨.or,[11,10]⟩,⟨.not,[7]⟩,⟨.or,[14,12]⟩,⟨.and,[15,13]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (ij raw) 11 :=
  ⟨wit,legal,by decide,eZ legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ij raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dn (T:=raw) (Tp:=c9) (V:=11) (p0:=0) (p1:=2) (p2:=6) (p3:=15)
    (by decide +kernel) (by decide +kernel) gC jE h hlt
end PEqualNP.Outside.V_meta_129037__k11

theorem PEqualNP.Outside.V_meta_129037__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203997693235646963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17203997693235646963 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129037__k11.upper, PEqualNP.Outside.V_meta_129037__k11.lower⟩
