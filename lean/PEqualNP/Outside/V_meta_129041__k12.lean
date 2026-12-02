import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129041__k12
open PEqualNP.CircuitLowerBounds
abbrev aE:=BitVec 64
abbrev aO:=Fin 64
def zero:aE:=0
def dd:aE:=BitVec.allOnes 64
def fa (a:aE):aE := ~~~a
def bv (d:Nat) (a b:aE):aE :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aC (a:aE):Prop:=a ≠ zero ∧ a ≠ dd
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
theorem eF {u d} (h:aF u d) (a b:aE):bv d a b = bv (di d) b a:=by
  rcases aG h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bv,di,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fS {u d} (h:aF u d):aF u (di d) ∧ di (di d) = d:=by
  rcases aG h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (ap:aE):Nat → Finset aE → Prop
  | 0,S=>S = {ap} ∧ aC ap
  | k + 1,S => ∃ (U:Finset aE) (a b:aE) (d:Nat),aF u d ∧ S = insert a (insert b U) ∧
      aC a ∧ aC b ∧ a ≠ b ∧
      bv d a b ∉ insert a (insert b U) ∧ Live u ap k (insert (bv d a b) U)
theorem Live.stop {u} {ap:aE} (hp:aC ap):Live u ap 0 {ap}:=⟨rfl,hp⟩
theorem Live.binary {u} {ap:aE} {k:Nat} {U:Finset aE} {a b:aE} {d:Nat} (hd:aF u d)
    (ha:aC a) (hb:aC b) (hab:a ≠ b)
    (hfresh:bv d a b ∉ insert a (insert b U)) (tail:Live u ap k (insert (bv d a b) U)) :
    Live u ap (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {ap:aE} {ba : ∀ (k:Nat) (S:Finset aE),Live u ap k S → Prop}
    (stop : ∀ (hp:aC ap),ba 0 {ap} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aE} {a b:aE} {d:Nat} (hd:aF u d)
      (ha:aC a) (hb:aC b) (hab:a ≠ b)
      (hfresh:bv d a b ∉ insert a (insert b U)) (tail:Live u ap k (insert (bv d a b) U)),
      ba k (insert (bv d a b) U) tail →
      ba (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aE} (h:Live u ap k S):ba k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dr {u ap k S} (h:Live u ap k S) : ∀ a ∈ S,aC a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fX {u ap k S} (h:Live u ap k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bv d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aO) (a:aE):Bool:=a.getLsbD i.val
private lemma aW (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bi (i):bit i dd = true:=by simp only [bit,dd,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cl (i) (a:aE):bit i (fa a) = !(bit i a):=by simp only [bit,fa,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bU (i d) (a b:aE):bit i (bv d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bv
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aS {a b:aE} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cq (u:Bool) (a:aE):aE:=if u && bit 0 a then fa a else a
theorem gd (a:aE):cq false a = a:=rfl
theorem hX (a:aE):bit 0 (cq true a) = false:=by
  cases h:bit 0 a <;> simp only [cq,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cl,Bool.not_true]
theorem fp {u} {a:aE} (h:bit 0 a = false):cq u a = a:=by simp only [cq,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gN (a:aE):fa (fa a) = a:=by simp only [fa,BitVec.not_not]
theorem fJ (a:aE):cq true (fa a) = cq true a:=by
  cases h:bit 0 a <;> simp only [cq,cl,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gN]
theorem fr {a:aE} (h:aC (fa a)):aC a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fs {u} {a:aE} (h:aC (cq u a)):aC a:=by
  unfold cq at h
  split at h
  · exact fr h
  · exact h
def bR (d:Bool) (a b:aE):=if d then a ||| b else a &&& b
theorem bO (i) (d:Bool) (a b:aE):bit i (bR d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bR,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bR,bit,ite_true,BitVec.getLsbD_or]]
theorem ge (d:Bool) (a b:aE) :
    ∃ e,e < 4 ∧ cq true (bR d a b) = bv e (cq true a) (cq true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aS
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cq,bO,ha,hb,bU,cl,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aE) (g:Gate):aE :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bR false) dd
  | .or=>xs.foldr (bR true) zero
  | .not=>fa (xs.headD zero)
  | _=>zero
def bL:List Gate → List aE → List aE
  | [],w=>w
  | g :: gs,w=>bL gs (w ++ [gv w g])
def aN (w:List aE) (v:aE):Prop:=v ∈ w ∨ ¬aC v
def cH (u:Bool) (w:List aE) (v:aE):Prop:=aN w (cq u v)
private lemma eG (a:aE) :
    bv 0 a dd = a ∧ bv 1 a zero = a ∧
    bv 0 a zero = zero ∧ bv 1 a dd = dd ∧
    bv 0 a a = a ∧ bv 1 a a = a ∧ bv 2 a a = zero ∧ bv 3 a a = zero ∧ bv 2 a zero = a ∧
    bv 3 zero a = a ∧ bv 2 zero a = zero ∧ bv 3 a zero = zero ∧ bv 0 zero a = zero ∧ bv 1 zero a = a ∧
    bv 0 dd a = a ∧ bv 1 dd a = dd:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aS <;> intro i <;>
    simp only [bU,aW,bi,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gM:fa zero = dd ∧ fa dd = zero:=by decide
private lemma cM {w:List aE} {a:aE} (h:aN w a) :
    a = zero ∨ a = dd ∨ a ∈ w ∧ aC a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dd
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cG (u:Bool) (w:List aE) (z:aE):Prop :=
  ∃ d a b,aF u d ∧ a ∈ w ∧ b ∈ w ∧ aC a ∧ aC b ∧ a ≠ b ∧ z = bv d a b
private lemma fy {u w a b} (d:Nat) (hd:aF u d) (ha:aN w a) (hb:aN w b)
    (no:u = true → a ≠ dd ∧ b ≠ dd) :
    aN w (bv d a b) ∨ cG u w (bv d a b):=by
  have rz:aN w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aN w dd:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eG a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eG b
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
theorem du (a:aE):cq true a ≠ dd:=by
  intro h
  have:=hX a
  rw [h,bi] at this
  exact Bool.noConfusion this
theorem d7 {u w a b} (d:Bool) (ha:cH u w a) (hb:cH u w b) :
    cH u w (bR d a b) ∨ cG u w (cq u (bR d a b)):=by
  cases u
  · have e:bR d a b = bv (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fy (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cH
    simp only [gd] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=ge d a b
    unfold cH
    rw [eq]
    exact fy e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨du a,du b⟩)
theorem bS {u w} {v:aE} (h:v = zero ∨ v = dd):cH u w v:=by
  refine Or.inr fun hp => ?_
  have:=fs hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cY {u} (w:List aE) (i:Nat):cH u (w.map (cq u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bS (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gQ {w a} (h:cH true w a):cH true w (fa a):=by
  unfold cH
  rwa [fJ]
def aP (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gp (u:Bool) (w:List aE) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aP g = false) :
    cH u (w.map (cq u)) (gv w g) ∨ (aP g = false ∧ cG u (w.map (cq u)) (cq u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cH u (w.map (cq u)) ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dd)) ∨
      cG u (w.map (cq u)) (cq u ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dd))):=by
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
        exact Or.inl (cY w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact d7 d (cY w i) (cY w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bS (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gM]))
    | cons i l=>exact gQ (cY w i)
private lemma d8 {u ap} {w:List aE} {z:aE} {k S c} (h:Live u ap k S)
    (hz:aN w z ∨ (c = 1 ∧ cG u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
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
        let U:=S.erase (bv d a b)
        have ht:Live u ap k (insert (bv d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bv d a b ∉ insert a (insert b U):=by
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
    (hp:aC ap) (hout:ap ∈ (bL gs w).map (cq u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aP g) ∧ Live u ap k S ∧ ∀ a ∈ S,a ∈ w.map (cq u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{ap},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gp u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aN (w.map (cq u)) (cq u (gv w g)) ∨
        ((if aP g then 0 else 1) = 1 ∧ cG u (w.map (cq u)) (cq u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=d8 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aP g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gk (i) (w:List aE) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aW _).symm
  | some a=>rfl
private lemma h8 (i) (g:Gate) (w:List aE)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gk]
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
      change bit i (fa zero) = !false
      rw [cl,aW]
    | cons a l=>exact cl _ _
private lemma ek (gs:List Gate) (i) (w:List aE)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bL gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bL gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,h8 i g w (hg g (List.mem_cons_self ..))]
abbrev ak (R:Type):=R → Bool
def eE {R} (a:ak R):ak R:=fun r => !(a r)
def aA {R} (isOr:Bool) (a b:ak R):ak R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dh {R} (d:Nat) (a b:ak R):ak R :=
  if d = 0 then aA false a b else if d = 1 then aA true a b else
    if d = 2 then aA false a (eE b) else aA false (eE a) b
def af {R} (a:ak R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bK {R} (a:ak R):Nat:=by
  classical exact if af a then 1 else 0
noncomputable def dB {R} (xs:List (ak R)):Nat:=(xs.map bK).sum
def A {R} (u:Bool) (h7:List (ak R)) (v:ak R):Prop :=
  v ∈ h7 ∨ af v ∨ (u = true ∧ eE v ∈ h7)
def dU {R} (u:Bool) (h7 xs:List (ak R)) := ∀ a ∈ xs,A u h7 a
def Reach {R} (u:Bool) (ab:List (ak R)):Nat → List (ak R) → Prop
  | 0,b=>b = ab
  | p + 1,c => ∃ (op:Bool) (I:List (ak R)) (a b:ak R),Reach u ab p I ∧ A u I a ∧
      A u I b ∧ c = aA op a b :: I
theorem Reach.start {R u} {ab:List (ak R)}:Reach u ab 0 ab:=rfl
theorem Reach.two {R u} {ab:List (ak R)} {p I a b} (op:Bool) (h:Reach u ab p I)
    (ha:A u I a) (hb:A u I b):Reach u ab (p + 1) (aA op a b :: I) :=
  ⟨op,I,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ab:List (ak R)} {ba : ∀ p I,Reach u ab p I → Prop}
    (start:ba 0 ab Reach.start)
    (two : ∀ {p I a b} (op:Bool) (h:Reach u ab p I) (ha:A u I a)
      (hb:A u I b),ba p I h →
      ba (p + 1) (aA op a b :: I) (Reach.two op h ha hb))
    {p I} (h:Reach u ab p I):ba p I h:=by
  induction p generalizing I with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,I,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aB {α:Type} (lj:Bool) (x:α) (xs:List α):=if lj then x :: xs else xs
def Run {R} (u:Bool) (bq:ak R):Nat → List (ak R) → Prop
  | 0,zs=>List.Perm [bq] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ak R) (ac:List (ak R)),aF u op ∧ (a :: b :: ac).Perm zs ∧
      Run u bq s (dh op a b :: aB ka a (aB kb b ac))
theorem Run.stop {R u} {bq:ak R}:Run u bq 0 [bq]:=List.Perm.refl _
theorem Run.perm {R u} {bq:ak R} {s:Nat} {xs zs:List (ak R)} (p:xs.Perm zs)
    (h:Run u bq s xs):Run u bq s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ac,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ac,hd,q.trans p,h⟩
theorem Run.two {R u} {bq:ak R} {s:Nat} {a b:ak R} {ac:List (ak R)} (op:Nat) (hd:aF u op) (ka kb:Bool)
    (h:Run u bq s (dh op a b :: aB ka a (aB kb b ac))):Run u bq (s + 1) (a :: b :: ac) :=
  ⟨op,ka,kb,a,b,ac,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bq:ak R} {ba : ∀ s ws,Run u bq s ws → Prop}
    (stop:ba 0 [bq] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bq s xs),ba s xs h → ba s zs (Run.perm p h))
    (two : ∀ {s a b ac} (op:Nat) (hd:aF u op) (ka kb:Bool) (h:Run u bq s (dh op a b :: aB ka a (aB kb b ac))),
      ba s _ h → ba (s + 1) (a :: b :: ac) (Run.two op hd ka kb h))
    {s ws} (h:Run u bq s ws):ba s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ac,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ci {R} (a:ak R) (xs):dB (a :: xs) = bK a + dB xs:=by simp only [dB,List.map_cons,List.sum_cons]
theorem d3 {R} (a:ak R) (xs) (k:Bool):dB xs ≤ dB (aB k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bM {R} {a:ak R} (h:af a):af (eE a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cg {R} (a:ak R):eE (eE a) = a:=by funext r;simp only [eE,Bool.not_not]
theorem eH {R} (a:ak R):bK (eE a) = bK a:=by
  have:af (eE a) ↔ af a:=⟨fun h=>cg a ▸ bM h,bM⟩
  by_cases h:af a
  · simp only [bK,h,this.mpr h,ite_true]
  · simp only [bK,h,show ¬af (eE a) from fun x=>h (this.mp x),ite_false]
theorem bu {R u} {I:List (ak R)} {a} (hu:u = true) (h:A u I a):A u I (eE a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cg a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bM h))
  · exact Or.inl h
theorem dX {R} {a b:ak R} (op) (h:af a) (g:af b):af (aA op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dY {R u} (op) {a b:ak R} {I}
    (h:af a ∨ af b) (ha:A u I a) (hb:A u I b):A u I (aA op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aA,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aA,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aA,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aA,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aA,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aA,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aA,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aA,ite_true,Bool.or_true]⟩)
theorem bg {R u} {I v} (w:ak R) (h:A u I v):A u (w :: I) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fc {R u} (ab:List (ak R)) {p I a b} (op) (hp:Reach u ab p I)
    (ha:A u I a) (hb:A u I b) :
    ∃ q aj,Reach u ab q aj ∧ A u aj (aA op a b) ∧
      (∀ v,A u I v → A u aj v) ∧ q + bK a + bK b ≤ p + 1 + bK (aA op a b):=by
  classical
  by_cases c:af a ∨ af b
  · refine ⟨p,I,hp,dY op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:af a <;> by_cases cb:af b
    · simp only [bK,ca,cb,dX op ca cb,ite_true];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬af a:=fun h=>c (Or.inl h)
    have cb : ¬af b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bg _ h,?_⟩
    simp only [bK,ca,cb,ite_false];omega
theorem dH {R u} {I:List (ak R)} {d a b} (hd:aF u d) (ha:A u I a) (hb:A u I b) :
    ∃ op x y,dh d a b = aA op x y ∧ A u I x ∧ A u I y ∧ bK x = bK a ∧ bK y = bK b:=by
  rcases aG hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eE b,rfl,ha,bu hu hb,rfl,eH b⟩
  · exact ⟨false,eE a,b,rfl,bu hu ha,hb,eH a,rfl⟩
theorem eI {R u} (ab:List (ak R)) {p I a b} (d) (hd:aF u d) (hp:Reach u ab p I)
    (ha:A u I a) (hb:A u I b) :
    ∃ q aj,Reach u ab q aj ∧ A u aj (dh d a b) ∧
      (∀ v,A u I v → A u aj v) ∧ q + bK a + bK b ≤ p + 1 + bK (dh d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dH hd ha hb
  rw [e,← cx,← cy]
  exact fc ab op hp hx hy
theorem c7 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aB k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dp {R u} {bq:ak R} (nc : ¬af bq) {s ws}
    (h:Run u bq s ws) (ab:List (ak R)) {p I}
    (hp:Reach u ab p I) (hs:dU u I ws) :
    ∃ q aj,Reach u ab q aj ∧ A u aj bq ∧ q + dB ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p I with
  | stop=>exact ⟨p,I,hp,hs _ (List.mem_cons_self ..),by simp only [dB,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bK,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gq:dU u I _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gq
    exact ⟨q,W,hW,hv,by simpa only [dB,← (eq.map bK).sum_eq] using hl⟩
  | @two s a b ac op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eI ab op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dU u T (dh op a b :: aB ka a (aB kb b ac)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c7 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c7 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dz:=d3 a (aB kb b ac) ka
    have hlen' := d3 b ac kb
    rw [ci] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ci,ci]
    omega
def X (a:aE):ak aO:=fun r=>bit r a
def bI (f:ak aO):aE:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem be (f:ak aO) (r:aO):bit r (bI f) = f r:=by
  simp only [bit,bI,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cf (v:aE):bI (X v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact be (X v) ⟨j,hj⟩
theorem dZ (f:ak aO):X (bI f) = f:=by funext r;exact be f r
theorem hY (a:aE):X (fa a) = eE (X a):=by funext r;exact cl _ _
theorem fK (d:Nat) (a b:aE):X (bv d a b) = dh d (X a) (X b):=by
  funext r;simp only [X,bU,dh];split_ifs <;> rfl
theorem eM {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aB d a l).map f = aB d (f a) (l.map f):=by cases d <;> rfl
theorem cC {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aB k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cZ (k:Bool) (a:aE) (l:List aE) :
    (aB k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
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
theorem eK {u} {T:aE} {k S} (h:Live u T k S) (v:List aE)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (X T) k (v.map X):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ac:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aB kb b ac
    let tail:=aB ka a mid
    have er:ac.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ac:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ac:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ac.Nodup:=Finset.nodup_toList _
    have bm:=cC kb b ac hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aB];rw [h];exact ar
      · dsimp only [mid,aB];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cC ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aB ka a (aB kb b ac)).toFinset = U
      rw [cZ,cZ,er]
      exact bV a b U
    have hf:bv d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bv d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bv d a b :: aB ka a (aB kb b ac)).map X) at progress
    rw [List.map_cons,eM,eM,fK] at progress
    have perm:(a :: b :: ac).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gg (f:ak aO):bI (eE f) = fa (bI f):=by
  rw [← cf (fa (bI f)),hY,dZ]
theorem eZ (d:Bool) (f g:ak aO):bI (aA d f g) = bR d (bI f) (bI g):=by
  apply aS;intro r;rw [be,bO,be,be];cases d <;> rfl
theorem cc {u} {I:List (ak aO)} {a} (h:A u I a) :
    cH u ((I.map bI).map (cq u)) (bI a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bS
    cases b
    · exact Or.inl (aS fun i=>(be _ i).trans (aW i).symm)
    · exact Or.inr (aS fun i=>(be _ i).trans (bi i).symm)
  · have:=gg a
    refine Or.inl ?_
    rw [← fJ,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dS {u} {ab:List (ak aO)} {p I}
    (h:Reach u ab p I) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (I.map bI).map (cq u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ab.map bI).map (cq u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p I a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eZ] at sub
    have rep:=d7 d (cc ha) (cc hb)
    obtain ⟨k',S',hk,run',sub'⟩:=d8 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aR (a:aE):Bool := !(bit 0 a)
theorem fI {u} {w:List aE} (h:w.all aR = true):w.map (cq u) = w:=by
  have e:w.map (cq u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fp (by have hw:=List.all_eq_true.mp h a ha;simp only [aR,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem ft {u} {ab:List aE} {p I T} (hp:aC T) (nT:aR T = true) (nR:ab.all aR = true)
    (h:Reach u (ab.map X) p I) (hit:A u I (X T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ab:=by
  have hm:=cc hit
  rw [cf] at hm
  unfold cH at hm
  rw [fp (by simp only [aR,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dS h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ab.map X).map bI = ab:=by simp only [List.map_map,Function.comp_def,cf,List.map_id']
  rw [e,fI nR] at hs
  exact hs
theorem bG {u T k S} (h:Live u T k S) {r s:aO}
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
theorem db {u T k S} (h:Live u T k S) (ab:List aE) (a:aE)
    (sub : ∀ v ∈ S,v ∈ ab) (r s:aO) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ab,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bG h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cJ {u T k S} (h:Live u T k S) (none:u = false) {r s:aO}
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
def ij (u:Bool) (ab:List aE) (T:aE) (L:Nat):Prop :=
  ∀ p I,Reach u (ab.map X) p I → A u I (X T) → L ≤ p
def ad (u:Bool) (T:aE) (cap:Nat) (S:Finset aE):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def de (T:aE) (ab:List aE) (a:aE):Prop :=
  ∃ r s:aO,bit r T ≠ bit s T ∧ ∀ v ∈ ab,v ≠ a → bit r v = bit s v
theorem dj {u ab T L} (hp:aC T) (nT:aR T = true) (nR:ab.all aR = true)
    (essential : ∀ a ∈ ab,de T ab a)
    (noRun:ad u T L ab.toFinset):ij u ab T (L + 1):=by
  intro p I h ha
  obtain ⟨k,S,hk,run,hs⟩:=ft hp nT nR h ha
  have he:ab.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact db run ab a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bQ {v:aE} (hv:aC v) : ¬af (X v):=by
  rintro ⟨b,h⟩
  have hr:cH false [] v:=by
    apply bS
    cases b
    · exact Or.inl (aS fun i=>(congrFun h i).trans (aW i).symm)
    · exact Or.inr (aS fun i=>(congrFun h i).trans (bi i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aE:=BitVec.ofNat 64 a
def bw:Nat:=18446744073709551615
def eB (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fx (w p:Nat):eB w p = w.testBit p:=by
  unfold eB
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eC (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bx (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cw (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem hV {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bZ (w p:Nat):eC w (Nat.pow 2 p) = w.testBit p:=by
  unfold eC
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
    rw [hV hnz];rfl
theorem gi (o a b:Nat):W (nb o a b) = bv o (W a) (W b):=by
  apply aS;intro r;rw [bU,al,al,al]
  by_cases h0:o = 0
  · subst h0;exact aq a b _
  by_cases h1:o = 1
  · subst h1;exact bx a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cw,aq];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [hV h0,hV h1,hV h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cw,aq];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gl (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aF u e ∧ ∀ a b,bv o a b = bv e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bv,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem iJ:W bw = dd:=by
  apply aS;intro r;rw [al,bi];revert r;decide +kernel
theorem ik {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bc (R:List Nat):List aE:=R.map fun i=>W (xN i)
def fO (u:Bool) (R:List Nat) (T L:Nat):Prop:=ij u (bc R) (W T) L
def bh (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bc R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev jk (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aR (W T) = true ∧ (bc R).Nodup ∧ (bc R).all aR = true ∧
  (∀ a ∈ bc R,de (W T) (bc R) a) ∧ aC (W T)
theorem bN {T R E} (h:bh T R E = true):jk T R:=by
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
theorem jo {u T R E K} (hB:bh T R E = true) (h:ad u (W T) K (bc R).toFinset) :
    fO u R T (K + 1):=by
  have b:=bN hB
  exact dj b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem ed : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aX (ws:List aE) (a b:aE) (d:Nat) (ka kb:Bool):List aE :=
  bv d a b :: aB ka a (aB kb b ((ws.erase a).erase b))
theorem d1 {l:List aE} (h:l.Nodup) (a:aE):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fR {u} {T:aE} {cap:Nat} {ws:List aE} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aF u d → ∀ ka kb,a ≠ b → bv d a b ∉ ws →
      aC (bv d a b) → (aX ws a b d ka kb).length ≤ cap →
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
    have fresh:bv d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dr tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ac:=(ws.erase a).erase b
    have er:ac.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ac = (ws.erase a).erase b by rfl,d1 (hn.erase _) b,d1 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aB ka a (aB kb b ac)).toFinset = U:=by
      rw [cZ,cZ,er,he,her]
      exact bV a b U
    have rn:ac.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ac:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ac:=(hn.erase a).not_mem_erase
    have nk:=cC kb b ac rn br
    have ax:a ∉ aB kb b ac:=by cases hkb:kb;exact ar;simp only [aB,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aX ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cC ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aX ws a b d ka kb).toFinset = insert (bv d a b) U:=by
      change (bv d a b :: aB ka a (aB kb b ac)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fX tail
    have len:(aX ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ex (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bA (ac:List Nat) (a b z:Nat) (ka kb:Bool):List aE:=W z :: aB ka (W a) (aB kb (W b) (ac.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aZ (ac:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ac else ac) else bif kb then b :: ac else ac)
theorem dJ (ac:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aZ ac a b z ka kb).map W).toFinset = (bA ac a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aZ,bA,aB,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fg (ac:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aZ ac a b z ka kb).length = (bA ac a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aZ,bA,aB,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fh {ac:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aZ ac a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ac:=by
  cases ka <;> cases kb <;> simp only [aZ,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fW {ac:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bA ac a b z ka kb).Nodup) :
    ((aZ ac a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aZ ac a b z ka kb).map W).toFinset.card = (bA ac a b z ka kb).length:=by
    rw [dJ,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fg]
def kF:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>kF xs n
theorem ew : ∀ {l:List α} {n:Nat} {x:α},kF l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (ew h)
def iK:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && iK (y :: l)
theorem gj {l:List Nat} (h:iK l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [iK,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [iK,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fP {l:List Nat} (h:iK l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gj h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ik (h2 x hx) (h2 y hy) e⟩
def df (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ad u (W T) k (s.map W).toFinset
theorem fb (u T k):df u T k []:=fun _ h=>by cases h
private lemma bf {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dd) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bw || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bw || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact iJ))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aD {u R T E K W'} (hB:bh T R E = true) (hI:df u T K W')
    (h:W'.contains (R.map xN) = true):fO u R T (K + 1):=by
  apply jo hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bc,List.map_map,Function.comp_def] using this
def O {R S:Type} (rows:S → R) (a:ak R):ak S:=fun r=>a (rows r)
theorem d0 {R S:Type} (rows:S → R) (k:Bool) (a:ak R) (ws) :
    (aB k a ws).map (O rows) = aB k (O rows a) (ws.map (O rows)):=by cases k <;> rfl
theorem cN {R S:Type} (rows:S → R) (d) (a b:ak R) :
    O rows (dh d a b) = dh d (O rows a) (O rows b):=by unfold dh;split_ifs <;> rfl
theorem ey {R S:Type} {u} (rows:S → R) {bq s ws} (h:Run u bq s ws) :
    Run u (O rows bq) s (ws.map (O rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d0,cN] at ih ⊢;exact Run.two op hd ka kb ih
theorem dC {R S:Type} {u} (rows:S → R) {bq s ws} (h:Run u bq s ws)
    (nc : ¬af (O rows bq)) {ab:List (ak S)} {p I L}
    (hp:Reach u ab p I) (hs:dU u I (ws.map (O rows)))
    (hl : ∀ q bs,Reach u ab q bs → A u bs (O rows bq) → L ≤ q) :
    L + dB (ws.map (O rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dp nc (ey rows h) ab hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev au:=Nat × Nat × List Nat × Bool
def cA (u:Bool) (R:List Nat) (T:Nat) (s:au):Prop :=
  (∃ (f:aO → aO) (ab:List aE),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bc R,A u (ab.map X) (O f (X a))) ∧
    ¬af (O f (X (W T))) ∧
    ∀ p I,Reach u (ab.map X) p I → A u I (O f (X (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def eX (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eX d l)
def fi (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fi u (bif ex u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eJ (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aO → aO) (v:Nat):ak aO:=O f (X (W v))
def PS (u:Bool) (f:aO → aO) (I:List (ak aO)) (P:List Nat):Prop := ∀ v ∈ P,A u I (RF f v)
theorem cv (f:aO → aO) (v:Nat) (r:aO):RF f v r = v.testBit (f r).val:=al _ _
theorem dE {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [al] at h;rw [cv,cv]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem ez {f:aO → aO}:RF f 0 = fun _=>false:=by funext r;rw [cv];exact Nat.zero_testBit _
theorem gR {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fw {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eE (RF f m):=by
  funext r;have h:=dom r;rw [al] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cv,cv]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gn {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bK (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:af (RF f v):=by
      rw [← dE dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,ez];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gR dom];exact ⟨true,rfl⟩
    simp only [bK,c,↓reduceIte];exact Nat.le_refl 1
theorem jl {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {I P v} (hP:PS u f I P)
    (h:av u d P v = true):A u I (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dE dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,ez];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gR dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fw dom] at e
    have e' := bu hu e;rwa [cg] at e'
theorem gO {u} {f:aO → aO} {ab I p P} (o a b:Nat) (ho:ex u o = true) (hr:Reach u ab p I) (hP:PS u f I P)
    (ha:A u I (RF f a)) (hb:A u I (RF f b)) :
    ∃ aj,Reach u ab (p + 1) aj ∧ PS u f aj P ∧ A u aj (RF f (nb o a b)) ∧ ∀ v,A u I v → A u aj v:=by
  obtain ⟨e,he,heq⟩:=gl u o ho
  have hn:RF f (nb o a b) = dh e (RF f a) (RF f b):=by unfold RF;rw [gi,heq,fK,cN]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dH (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bg _ (hP v hv),?_,fun v hv=>bg _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fA {u} {f:aO → aO} {I P} (hP:PS u f I P) (i:Nat):A u I (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,ez⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem fY {u} {f:aO → aO} {ab} (cs:List (Nat × Nat × Nat)) {I p P} (hr:Reach u ab p I)
    (hP:PS u f I P) : ∃ aj,Reach u ab (p + cs.length) aj ∧ PS u f aj (fi u P cs):=by
  induction cs generalizing I p P with
  | nil=>exact ⟨I,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aj,Reach u ab (p + 1) aj ∧ PS u f aj (bif ex u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:ex u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bg _ (hP v hv)⟩
      · obtain ⟨aj,h1,h2,h3,_⟩:=gO c.1 _ _ ho hr hP (fA hP c.2.1) (fA hP c.2.2)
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
def ei (u:Bool) (k:Nat) (ac:List Nat) (a b z:Nat) (ka kb:Bool) (c:bP):Bool :=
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
theorem cP {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {I P} (hP:PS u f I P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u I (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact jl dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cB u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dE dom v]
    unfold cB at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fw dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bu hn.1 got
      rwa [cg] at out
    · exact got
theorem cQ {u} {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {I P} (hP:PS u f I P) :
    ∀ (l:List Nat) (acc s0:Nat),cm u d P l acc = some s0 →
      (∀ v ∈ l,A u I (RF f v)) ∧ acc + eX d l = s0
  | [],acc,s0,h=>by
    simp only [cm,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eX,Nat.add_zero];exact h⟩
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eX d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cQ dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cP dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eX d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem ic {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eX d l ≤ dB (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ci];exact Nat.add_le_add (gn dom v) ih
theorem d2 {f:aO → aO} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ak aO)) :
    dq d ka a + dB l ≤ dB (aB ka (RF f a) l):=by
  cases ka
  · simp only [dq,aB,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gn dom a) _
theorem fC (f:aO → aO) (ac:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bA ac a b z ka kb).map X).map (O f) =
      RF f z :: aB ka (RF f a) (aB kb (RF f b) (ac.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bA,aB,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gT (u:Bool) (_R:List Nat) (T:Nat) (c:bP):Prop :=
  ∃ (f:aO → aO) (ab:List aE) (I:List (ak aO)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬af (O f (X (W T))) ∧ Reach u (ab.map X) c.2.2.1 I ∧ PS u f I c.2.2.2 ∧
    ∀ p I,Reach u (ab.map X) p I → A u I (O f (X (W T))) → c.2.1 ≤ p
theorem fQ {u R T c k ac a b o ka kb} (hc:gT u R T c) (ho:ex u o = true)
    (nd:(bA ac a b (nb o a b) ka kb).Nodup)
    (h:ei u k ac a b (nb o a b) ka kb c = true) :
    ad u (W T) k (bA ac a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ab,I,dom,nc,hr,hP,lo⟩:=hc
  unfold ei at h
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
        (eX c.1 ac + cn c.1 (nb o a b)) + (dq c.1 ka a + dq c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dq c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dq c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ab.map X) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u I v → A u bank' v) ∧
        k + q < c.2.1 + ((eX c.1 ac + cn c.1 (nb o a b)) + (dq c.1 ka a + dq c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aj,n1,n2,n3,n4⟩:=gO o a b ho hr hP (cP dom hP ha') (cP dom hP hb')
        refine ⟨_,aj,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,I,hr,hP,cP dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dU u bank' (((bA ac a b (nb o a b) ka kb).map X).map (O f)):=by
      rw [fC]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aB kb (RF f b) (ac.map (RF f)),A u bank' v:=by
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
    have cU:=dC f (eK run _ nd rfl) nc r1 supp lo
    rw [fC,ci] at cU
    have m1:=d2 dom ka a (aB kb (RF f b) (ac.map (RF f)))
    have m2:=d2 dom kb b (ac.map (RF f))
    have m3:=ic dom ac
    have m4:=gn dom (nb o a b)
    omega
def bk (u:Bool) (Z:List au) (c:Nat × List (Nat × Nat × Nat)):bP :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fi u (eJ s.1 s.2.2.1) c.2).map (cB u s.1))
theorem ej {u d} {f:aO → aO} {I P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f I P):PS u f I (P.map (cB u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cB
  dsimp only
  split
  · rename_i hn
    rw [fw dom]
    simp only [Bool.and_eq_true] at hn
    exact bu hn.1 (hP x hx)
  · exact hP x hx
theorem aL {u R T} {Z:List au} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cA u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bk u Z),gT u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ab,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ab.map X) (eJ (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dE dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨I,b1,b2⟩:=fY q.2 (Reach.start (u:=u) (ab:=ab.map X)) ps
  exact ⟨f,ab,I,dom,nc,by simpa only [bk,Nat.zero_add] using b1,
    by simpa only [bk] using ej dom b2,lo⟩
def bo (f:aO → aO) (a:aE):=bI fun r=>bit (f r) a
theorem aV (f:aO → aO) (a:aE) (r:aO):bit r (bo f a) = bit (f r) a:=be _ _
theorem fu (f:aO → aO) (d:Nat) (a b:aE):bo f (bv d a b) = bv d (bo f a) (bo f b):=by
  apply aS;intro r;simp only [aV,bU]
theorem fv (f:aO → aO) (onto:Function.Surjective f):Function.Injective (bo f):=by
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
theorem eL {u T k S} (h:Live u T k S) (f:aO → aO) (onto:Function.Surjective f) :
    Live u (bo f T) k (S.image (bo f)):=by
  have inj:=fv f onto
  obtain ⟨fz,fo⟩:=dm f
  have pp (v) (p:aC v):aC (bo f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bo f (bv d a b) ∉ (insert a (insert b U)).image (bo f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fu] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gW:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gX:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def jm:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dc:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def ck (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (jm i)) (Nat.land v (gW i) <<< dc i)) (Nat.land v (gX i) >>> dc i)
def fM (i:Nat) (r:aO):aO :=
  if (gW i).testBit r.val then Fin.ofNat 64 (r.val + dc i) else
    if (gX i).testBit r.val then Fin.ofNat 64 (r.val - dc i) else r
def ec (i:Nat) (r:aO):Prop :=
  ((jm i).testBit r.val = true ∧ (fM i r).val = r.val ∧ (decide (dc i ≤ r.val) && (gW i).testBit (r.val - dc i)) = false ∧ (gX i).testBit (dc i + r.val) = false) ∨
  ((jm i).testBit r.val = false ∧ dc i ≤ r.val ∧ (fM i r).val = r.val - dc i ∧ (gW i).testBit (r.val - dc i) = true ∧ (gX i).testBit (dc i + r.val) = false) ∨
  ((jm i).testBit r.val = false ∧ (fM i r).val = dc i + r.val ∧ (decide (dc i ≤ r.val) && (gW i).testBit (r.val - dc i)) = false ∧ (gX i).testBit (dc i + r.val) = true)
theorem cR : ∀ (i:Fin 5) (r:aO),ec i.val r ∧ fM i.val (fM i.val r) = r:=by
  unfold ec;decide +kernel
theorem dF (i:Nat) (hi:i < 5) (v:Nat):W (ck i v) = bo (fM i) (W v):=by
  apply aS;intro r;rw [al,aV,al]
  have e:(ck i v).testBit r.val = (((v.testBit r.val && (jm i).testBit r.val) ||
      (decide (dc i ≤ r.val) && (v.testBit (r.val - dc i) && (gW i).testBit (r.val - dc i)))) ||
      (v.testBit (dc i + r.val) && (gX i).testBit (dc i + r.val))):=by
    have s1:((Nat.land v (gW i) <<< dc i).testBit r.val) =
        (decide (dc i ≤ r.val) && (Nat.land v (gW i)).testBit (r.val - dc i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gW i))
    have s2:((Nat.land v (gX i) >>> dc i).testBit r.val) =
        (Nat.land v (gX i)).testBit (dc i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gX i))
    unfold ck;rw [bx,bx,s1,s2,aq,aq,aq]
  rw [e]
  rcases (cR ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fM i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dc i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fM i r).val = r.val - dc i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fM i r).val = dc i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dc i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bD (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>ck i v) v
theorem d6 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bD l a) = W (bD l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (ck i a) = W (ck i b):=d6 l hl' h
    rw [dF i hi a,dF i hi b] at e
    apply aS;intro r
    have e' := congrArg (bit (fM i r)) e
    rw [aV,aV,(cR ⟨i,hi⟩ r).2] at e'
    exact e'
def eY (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bD l T) T
theorem fq {u T k} (l:List Nat) (hT:eY T l = true) (s:List Nat)
    (h:ad u (W T) k ((s.map (bD l)).map W).toFinset):ad u (W T) k (s.map W).toFinset:=by
  simp only [eY,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ad u (W (bD l T)) k ((s.map (bD l)).map W).toFinset),
      ad u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bD [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ad u (W (ck i T)) k ((s.map (ck i)).map W).toFinset:=by
        apply ih hl' (ck i T) (s.map (ck i))
        have e1:(s.map (ck i)).map (bD l) = s.map (bD (i :: l)):=by rw [List.map_map];rfl
        have e2:bD l (ck i T) = bD (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fM i):=fun r=>⟨fM i r,(cR ⟨i,hi⟩ r).2⟩
      have r2:=eL run (fM i) onto
      rw [← dF i hi T] at r2
      apply hs' k' hk
      have e:((s.map (ck i)).map W).toFinset = (s.map W).toFinset.image (bo (fM i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dF i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev kI:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gh:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bB (q:kI):gh :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def jn (T:Nat) (q:kI):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eB T q.1 && eB T q.2.2.2.1 && eB T q.2.2.2.2.2 &&
  !(eB T q.2.1) && !(eB T q.2.2.1) && !(eB T q.2.2.2.2.1)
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
theorem dG (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bY {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bE (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dG b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dw {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem ef {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aq,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dx {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← ef hv]
  rw [bE,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bF {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
theorem c8 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aQ N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aQ,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c8 N m x hx
    change x * (1 + aQ N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aQ N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aQ N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aQ N m * x * 2 ^ N < 2 ^ N + aQ N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aQ N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aQ N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aQ N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c9 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact c9 N m x hx i' j (by omega) hj
def bn (bT aY:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eC w m then bT else 0) (Nat.mul (bn bT aY w ms) aY)
theorem eT (N w:Nat) : ∀ P:List Nat,
    bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bn,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eT N w ps
    simp only [List.map_cons,bn,List.length_cons,Nat.succ_mul,bZ]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eU (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bn,bx,bZ]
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
      have gq:i' * N + N + j - N = i' * N + j:=by omega
      rw [gq]
      exact eU N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ao (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eC w m then 1 else 0) (Nat.mul (ao w ms) 2)
theorem cu (w:Nat) : ∀ Q:List Nat,ao w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ao,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cu w qs
    simp only [List.map_cons,ao,List.length_cons,Nat.pow_succ,bZ]
    change ((bif w.testBit q then 1 else 0) ||| (ao w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dv (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ao w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ao,bx,bZ]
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
      exact dv w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dK {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ad uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bF hlt hne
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
      (by rw [al];exact hpi.2) (by rw [al];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [al] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bG run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def bt (l:List α):Index α:=dk 16 l.length l
def cX:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>kF xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cX l i else cX r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cK {eD:Index α} {i:Nat} {x:α} (h:cX eD i = some x) :
    x ∈ Index.flatten eD:=by
  induction eD generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact ew h
    | inr mid =>
      simp only [cX] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bP × List kI × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bP:=t.1
def Tabs.kws (t:Tabs):List kI:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def el (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bP) (_kwms:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ac:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cX cuts i with
    | some c=>ei u k ac a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match kF perms (Nat.div d nl),cX nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aZ ac a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bD l w) s))
    | _,_=>false
def aJ:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aJ ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cV (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D ay:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aw) then some hs
  else match hs with
    | h :: hs' => if el u k n0 n1 nl cuts aI perms nx (D ++ ay) a b z ka kb h then some hs' else none
    | []=>none
def aK (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cL dD ah kz:Nat) (D ay hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ah kz
  match cV u aw k rlen n0 n1 nl cuts aI perms nx D ay a b z true true (Nat.lor m0 (Nat.lor cL dD)) hs with
  | none=>none
  | some hs1 =>
  match cV u aw k rlen n0 n1 nl cuts aI perms nx D ay a b z true false (Nat.lor m0 cL) hs1 with
  | none=>none
  | some hs2 =>
  match cV u aw k rlen n0 n1 nl cuts aI perms nx D ay a b z false true (Nat.lor m0 dD) hs2 with
  | none=>none
  | some hs3 =>
  cV u aw k rlen n0 n1 nl cuts aI perms nx D ay a b z false false m0 hs3
def bC (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL b ub vb dD ah:Nat) (D ay hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bw || mem1 z0 s then some hs
      else aK true aw k rlen n0 n1 nl cuts aI perms nx a b z0 cL dD ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D ay hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bw || mem1 z1 s then some hs1
      else aK true aw k rlen n0 n1 nl cuts aI perms nx a b z1 cL dD ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D ay hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bw || mem1 z2 s then some hs2
      else aK true aw k rlen n0 n1 nl cuts aI perms nx a b z2 cL dD ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D ay hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bw || mem1 z3 s then some hs3
    else aK true aw k rlen n0 n1 nl cuts aI perms nx a b z3 cL dD ah (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D ay hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bw || mem1 z0 s then some hs
      else aK false aw k rlen n0 n1 nl cuts aI perms nx a b z0 cL dD ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D ay hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bw || mem1 z1 s then some hs1
    else aK false aw k rlen n0 n1 nl cuts aI perms nx a b z1 cL dD ah (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D ay hs1
def fe (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dD) :: bs,_ :: ay,_ :: sfs,aM,hs =>
    let ia:=match sfs with | x :: _=>x | []=>0
    let ah:=Nat.lor aM ia
    match bC u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL b ub vb dD ah D ay hs with
    | none=>none
    | some hs' => fe u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL (b :: D) bs ay sfs (Nat.lor aM dD) hs'
  | _,_,_,_,hs=>some hs
def fU (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aI:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cL) :: as,_ :: asWs,_ :: sfs,aM,hs =>
    match fe u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL D as asWs sfs aM hs with
    | none=>none
    | some hs' => fU u aw k rlen n0 n1 nl cuts aI perms nx s (a :: D) as asWs sfs (Nat.lor aM cL) hs'
  | _,_,_,_,hs=>some hs
def jp (u:Bool) (bT aY co aw:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bn bT aY w PM
  let vw:=Nat.mul (ao w QM) co
  let vw' := bif u then vw else Nat.sub aw vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def ib (u:Bool) (T:Nat) (k n0 n1 nl bT aY co aw:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aI:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(iK s && !(mem1 T s)) then none
  else
    let cO:=s.map (jp u bT aY co aw PM QM)
    fU u aw k (s.length - 2) n0 n1 nl cuts aI perms nx s [] cO s (aJ cO) 0 hs
def ch (u:Bool) (T k n0 n1 nl bT aY co aw:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aI:Index gh) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match ib u T k n0 n1 nl bT aY co aw PM QM cuts aI perms nx s hs with
    | none=>false
    | some hs' => ch u T k n0 n1 nl bT aY co aw PM QM cuts aI perms nx ss hs'
abbrev aU (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gT u R T c) ∧ t.kws.all (jn T) = true ∧ t.perms.all (eY T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dV (T:Nat) (t:Tabs):Bool :=
  t.kws.all (jn T) && t.perms.all (eY T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eB T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eB T n))
theorem aT {u R T t} (hc : ∀ c ∈ t.cuts,gT u R T c) (h:dV T t = true):aU u R T t:=by
  simp only [dV,fx,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem ff {u R T t k aj o ac a b ja jb i} {ct:Index bP} {nx:Index (List Nat)} (ht:aU u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ s ∈ aj,ad u (W T) k (s.map W).toFinset)
    (ho4:ex u o = true) (nk:(bA ac a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aZ ac a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:el u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx ac a b (nb o a b) ja jb i = true) :
    ad u (W T) k (bA ac a b (nb o a b) ja jb).toFinset:=by
  unfold el at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:kF t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cX nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dz,hall0⟩:=hi
        have hall : ∀ x ∈ aZ ac a b (nb o a b) ja jb,mem1 (bD l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (ew hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eY,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dJ]
        apply fq l hsym
        have gq:(((aZ ac a b (nb o a b) ja jb).map (bD l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aZ ac a b (nb o a b) ja jb).map (bD l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bD l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d6 l hlt5 he⟩
          exact hgen _ (fW nk)
        have hcard:(s.map W).toFinset.card ≤ (((aZ ac a b (nb o a b) ja jb).map (bD l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dz]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gq hcard]
        exact hn s (hnx ▸ cK hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cX ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fQ (ht.1 q (hct ▸ cK hg)) ho4 nk hi
def cT (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
  rw [bx,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bj {u P Q x} (hx:cT u P Q x):ag u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem ig (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ao w (Q.map (Nat.pow 2))) (aQ Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cT u P Q (w,bn (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bn (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bn (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bn (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ao w (Q.map (Nat.pow 2))) (aQ N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eT N w P
  have hvw:vw < 2 ^ (M * N):=c8 N M (ao w (Q.map (Nat.pow 2))) (cu w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dw
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=eU N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c9 N M (ao w (Q.map (Nat.pow 2))) (cu w Q) i j hi hj,dv w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dx hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aq,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cw,etu,etv']
    simp only [↓reduceIte]
theorem ea (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cT u P Q x) →
    ag u P Q ((aJ ws).headD 0) (ws.map Prod.fst)
  | [],_=>dL u P Q
  | x :: xs,hxs=>by
    have ih:=ea u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bj (hxs x (List.mem_cons_self ..))
    unfold aJ
    cases hs:aJ xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bx,Nat.zero_testBit,Bool.or_false]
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
theorem em {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ag u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dw
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aq,dx hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cw,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bd (ac:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ac ++ z :: aB ja a (aB jb b [])).map W).toFinset = (bA ac a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bA,aB,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cW {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D ay hs hs' : List Nat} {extra:List Nat}
    (ht:aU u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ad u (W T0) k (sx.map W).toFinset)
    (ho4:ex u o = true) (nk:(bA (D ++ ay) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aZ (D ++ ay) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ ay).length) (hfit:(D ++ ay).length + (bl ja + bl jb) ≤ k)
    (hmc:ag u t.mts t.xts m ((D ++ ay) ++ extra))
    (hefin:(((D ++ ay) ++ extra).map W).toFinset = (bA (D ++ ay) a b (nb o a b) ja jb).toFinset)
    (hbr:cV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
      D ay a b (nb o a b) ja jb m hs = some hs') :
    ad u (W T0) k (bA (D ++ ay) a b (nb o a b) ja jb).toFinset:=by
  unfold cV at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:el u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx (D ++ ay) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact ff ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dK ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eg {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cL dD ah kz:Nat} {D ay hs hs' : List Nat}
    (ht:aU u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ad u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aF u o)
    (hperm:(a :: b :: (D ++ ay)).Perm s)
    (hfit:(D ++ ay).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ag u t.mts t.xts ah (D ++ ay))
    (hka:ag u t.mts t.xts cL [a]) (hkb:ag u t.mts t.xts dD [b])
    (hkz:ag u t.mts t.xts kz [nb o a b])
    (hchk:aK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
      a b (nb o a b) cL dD ah kz D ay hs = some hs') :
    ad u (W T0) k (bA (D ++ ay) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:ex u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [ex,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ ay)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bA (D ++ ay) a b z ja jb).Nodup:=by
    have n1:=cC jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aB jb (W b) ((D ++ ay).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aB,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cC ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ ay)).map W:=by
      rcases c7 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c7 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aZ (D ++ ay) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fh hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aK at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ ay).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aw:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aj.length
  set cuts:=ct
  set aI:=bt (t.kws.map bB)
  set m0:=Nat.lor ah kz
  cases h1:cV u aw k (s.length - 2) n0 n1 nl cuts aI t.perms nx D ay a b z true true (Nat.lor m0 (Nat.lor cL dD)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cV u aw k (s.length - 2) n0 n1 nl cuts aI t.perms nx D ay a b z true false (Nat.lor m0 cL) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cV u aw k (s.length - 2) n0 n1 nl cuts aI t.perms nx D ay a b z false true (Nat.lor m0 dD) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (aH hkR hkz) (bd (D ++ ay) a b z false false) hchk
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aH (aH hkR hkz) hkb;rwa [List.append_assoc] at h) (bd (D ++ ay) a b z false true) h3
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aH (aH hkR hkz) hka;rwa [List.append_assoc] at h) (bd (D ++ ay) a b z true false) h2
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aH (aH hkR hkz) (aH hka hkb);rwa [List.append_assoc] at h) (bd (D ++ ay) a b z true true) h1
theorem eV {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a ua va cL b ub vb dD ah o:Nat} {ja jb:Bool}
    {D ay hs hs_out:List Nat}
    (ht:aU u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ad u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aF u o)
    (hperm:(a :: b :: (D ++ ay)).Perm s) (hfit:(D ++ ay).length + (bl ja + bl jb) ≤ k)
    (ha:cT u t.mts t.xts (a,ua,va,cL)) (hb:cT u t.mts t.xts (b,ub,vb,dD))
    (hkR:ag u t.mts t.xts ah (D ++ ay))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dd)
    (hpk:bC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
      s a ua va cL b ub vb dD ah D ay hs = some hs_out) :
    ad u (W T) k (bA (D ++ ay) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eg ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bj ha) (bj hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bC at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s then some hs
        else aK false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
          a b (Nat.land a b) cL dD ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D ay hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bf hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dM (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aq,aq,bx,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aq,aq];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bf hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bw || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dM (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aq,bx,aq,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bx,bx];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s then some hs
        else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
          a b (Nat.land a b) cL dD ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D ay hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bw || mem1 (Nat.lor a b) s then some hs1
          else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
            a b (Nat.lor a b) cL dD ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D ay hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bw || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cL dD ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D ay hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=em (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aq,aq];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bw || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=em (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bx,bx];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bw || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=em (u:=true) (z:=nb 2 a b) (@bY ua ub _ ha.1) (@bY va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bE,bE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cw,aq,cw,aq]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bf hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bw || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=em (u:=true) (z:=nb 3 a b) (@bY ub ua _ hb.1) (@bY vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bE,bE,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cw,aq,cw,aq]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fB {u:Bool} {aw k rlen n0 n1 nl:Nat} {cuts:Index bP} {aI:Index gh}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cL:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aM:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cT u P Q x) → ag u P Q aM D →
    fe u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL D ws wsWs (aJ ws) aM hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ag u P Q ah (pW ++ bW) ∧
      bC u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL w.1 w.2.1 w.2.2.1 w.2.2.2 ah pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aM hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cT u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=ea u P Q tl htl
      unfold fe at hgo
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
        cases hpk_eq:bC u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aM sf) D tlWs hs with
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
            have hgo'' : fe u aw k rlen n0 n1 nl cuts aI perms nx s a ua va cL (hd.1 :: D) tl tlWs (aJ tl) (Nat.lor aM hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aM hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ah,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gV {u:Bool} {aw k rlen n0 n1 nl:Nat} {cuts:Index bP} {aI:Index gh}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aM:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cT u P Q x) → ag u P Q aM D →
    fU u aw k rlen n0 n1 nl cuts aI perms nx s D ws wsWs (aJ ws) aM hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bC u aw k rlen n0 n1 nl cuts aI perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ah pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bC u aw k rlen n0 n1 nl cuts aI perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ah pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aM hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cT u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fU at hgo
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
        cases hbk0:fe u aw k rlen n0 n1 nl cuts aI perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aM hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fe u aw k rlen n0 n1 nl cuts aI perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aJ tl) aM hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fB tl tlWs D aM hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fB tl tlWs D aM hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ag u P Q (Nat.lor aM hd.2.2.2) (hd.1 :: D):=by
              have hc:=aH (bj hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aM = Nat.lor aM hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fU u aw k rlen n0 n1 nl cuts aI perms nx s (hd.1 :: D) tl tlWs (aJ tl) (Nat.lor aM hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aM hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem jj {u R T E t k aj s hs hs_out} {ct:Index bP} {nx:Index (List Nat)} (hB:bh T R E = true) (ht:aU u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ad u (W T) k (sx.map W).toFinset)
    (h:ib u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aQ t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bt (t.kws.map bB)) t.perms nx s hs = some hs_out) :
    ad u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bN hB
  unfold ib at h
  dsimp only at h
  cases hpre:iK s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fP ha
    have lt:=(gj ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ik (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cO:=s.map (jp u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aQ t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cO.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cO,cT u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact ig u t.mts t.xts (lt w hw)
    apply fR ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dz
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
    have hgo' : fU u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
        s [] cO s (aJ cO) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gV cO s [] 0 hs hs_out hfst.symm hwinfo (dL u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb},
        cT u t.mts t.xts (p1,u1,v1,k1) → cT u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ag u t.mts t.xts ah (pW ++ bW) →
        bC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ah pW bW hs' = some hs_r →
        aF u o → W (nb o p1 p2) = bv d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ad u (W T) k (bA (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eV ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dz;unfold aX at h
        cases ka <;> cases kb <;> simp only [aB,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gi d a c) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bA (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aX bA;rw [gi];ext v;cases ka <;> cases kb <;> simp only [aB,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dz;unfold aX at h
        cases ka <;> cases kb <;> simp only [aB,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fS hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gi];exact (eF hd _ _).symm) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bA (pW ++ bW) c a (nb (di d) c a) kb ka).toFinset:=by
        unfold aX bA;rw [gi,eF hd];ext v;cases ka <;> cases kb <;> simp only [aB,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c6 {u R T E t k aj} {ct:Index bP} {nx:Index (List Nat)} (hB:bh T R E = true) (ht:aU u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ad u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ch u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aQ t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bt (t.kws.map bB)) t.perms nx Ws hs = true →
    df u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ch at hl
    cases h1:ib u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aQ t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bt (t.kws.map bB)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact jj hB ht hct hnx hn h1
      · exact c6 hB ht hct hnx hn ss hs' hl st hst
def gm (t:Tabs) (n0 n1 bT M N aY co aw:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aY (Nat.pow 2 t.xts.length) &&
  Nat.beq bT (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq co (aQ t.xts.length t.mts.length) &&
  Nat.beq aw (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ee (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bT M N aY co aw:Nat) (PM QM:List Nat) (cuts:Index bP) (aI:Index gh):Prop :=
  bh T R E = true ∧ aU u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aY = Nat.pow 2 t.xts.length ∧
  bT = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  co = aQ t.xts.length t.mts.length ∧
  aw = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aI = bt (t.kws.map bB)
theorem an {u R T E t n0 n1 bT M N aY co aw PM QM cuts} (hB:bh T R E = true) (ht:aU u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gm t n0 n1 bT M N aY co aw PM QM = true) :
    ee u R T E t n0 n1 bT M N aY co aw PM QM cuts (bt (t.kws.map bB)):=by
  simp only [gm,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dA {u R T E t k aj Wpart n0 n1 nl bT M N aY co aw PM QM cuts aI} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ee u R T E t n0 n1 bT M N aY co aw PM QM cuts aI)
    (hI:df u T k aj) (hnl:nl = aj.length) (hnx:(Index.flatten nx) = aj)
    (h:ch u T k n0 n1 nl bT aY co aw PM QM cuts aI t.perms nx Wpart hs = true) :
    df u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c6 hB ht ecuts hnx hI Wpart hs h
def il (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def h6 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bw else T
def ai:List aE:=bc [0,1,2,3,4,5]
def ce (r:aO) (i:Fin 6):Bool:=bit r (ai.getD i.val zero)
theorem ie:List.ofFn (fun i:Fin 6=>ai.getD i.val zero) = ai:=rfl
theorem h9 (r:aO):List.ofFn (ce r) = ai.map (bit r):=by rw [← ie,List.map_ofFn];rfl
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
theorem d9 (r:aO) (i:Fin 6):ce r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (al r (xN 0)).trans (ed 0 r)
  | ⟨1,_⟩=>exact (al r (xN 1)).trans (ed 1 r)
  | ⟨2,_⟩=>exact (al r (xN 2)).trans (ed 2 r)
  | ⟨3,_⟩=>exact (al r (xN 3)).trans (ed 3 r)
  | ⟨4,_⟩=>exact (al r (xN 4)).trans (ed 4 r)
  | ⟨5,_⟩=>exact (al r (xN 5)).trans (ed 5 r)
theorem gf (r:aO):PEqualNP.MetaComplexity.tableIndex (ce r) = r.val:=by
  have he:ce r = fun i:Fin 6=>r.val.testBit i.val:=funext (d9 r)
  rw [he];exact gS r
theorem e8 (T:Nat) : ∀ r:aO,bit r (W T) = il T (ce r):=by
  intro r;rw [al];simp only [il,gf]
theorem fN (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aO) :
    bit r ((bL C.gates ai).getD i zero) = (C.wires (List.ofFn (ce r))).getD i false:=by
  rw [← gk,ek _ _ _ (fun g hg=>(h g hg).1),h9];rfl
def fL (b0 b1 b2 b3 b4 b5:Bool):aO :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eA (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ce (fL b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [d9]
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
theorem eW (x:Fin 6 → Bool) :
    ce (fL (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eA]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem e9 {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bL C.gates ai).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = il T x:=by
  have heq' : (bL C.gates ai).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eW x]
  change (C.wires (List.ofFn (ce (fL (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fN C h C.output (fL (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',e8]
theorem gP {T_raw:Nat} {E} (hB:bh (if T_raw.testBit 0 then T_raw ^^^ bw else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aP g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = il T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aP g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bw else T_raw)) k ai.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bw else T_raw
  have b:=bN hB
  have goalEq:(bL C.gates ai).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aO:=⟨j,hj⟩
    exact (fN C legal C.output r).trans ((computes (ce r)).trans (e8 T_raw r).symm)
  have hnorm:cq u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(al 0 T_raw).trans hb0
      rw [ht,fp hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bw:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(al 0 T_raw).trans hb0
      rw [ht];unfold cq;simp only [hbw,Bool.true_and,ite_true]
      apply aS;intro r;rw [cl,al,al]
      have hfr:bw.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cY (u:=u) (bL C.gates ai) C.output
  unfold cH at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gU (u:=u) C.gates ai legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ai at sub
  rw [fI b.2.2.2.1] at sub
  have eq:S = ai.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact db run ai a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem go {u:Bool} {T L:Nat} {E} (hB:bh T [0,1,2,3,4,5] E = true) (low:fO u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ai.toFinset:=by
  intro k small run
  have nd:ai.Nodup:=(bN hB).2.2.1
  have steps:=eK run ai nd rfl
  obtain ⟨q,I,built,hit,_⟩:=dp (bQ (bN hB).2.2.2.2.2) steps (ai.map X) Reach.start (fun _ h=>Or.inl h)
  have cU:=low q I built hit
  omega
theorem fT (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bz (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dz:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dz]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dz ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dz,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact fT g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma dy (gs:List Gate) (h:gs.countP aP = 1) :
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
private lemma cF (gs:List Gate) (a:List Bool) :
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
private lemma dN {wa wb:List Bool} {va vb:Bool} (dz:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dz ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dz,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma cd (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma eh (gs:List Gate) :
    gs.countP aP + gs.countP (fun q => !aP q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aP g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def iI (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dn {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (h6 T) Tp = true)
    (hnm:iI T p0 p1 p2 p3 = true)
    (hB:bh Tp [0,1,2,3,4,5] E = true)
    (hf:fO true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (il T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bw else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bh (if T.testBit 0 then T ^^^ bw else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [iI,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold il;have:=gS ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aP) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aP g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bz C.gates (cj C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cD p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aP = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dy C.gates h1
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
        bz pre (cj pre lgpre hpre) (x p0) (x p1) rfl (cD p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bz pre (cj pre lgpre hpre) (x p1) (x p2) rfl (cD p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bz pre (cj pre lgpre hpre) (x p2) (x p3) rfl (cD p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cF,cF];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cF,cF];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cd g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cd g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dN l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bz post (cj post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cd g hgop hpre01 hv1
        have hstep01:=dN l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bz post (cj post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eh C.gates
  have lt:C.gates.countP (fun q => !aP q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gP hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact go hB hf k (by omega) (hTpEq ▸ run)
def dI (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dI base n (Nat.div w base)
def fV (base kG:Nat) (kH:List Nat):List Nat :=
  kH.flatMap (dI base kG)
def en (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cr (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eB (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eB c 0
def eo (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cr (en m i) r then Nat.pow 2 i else 0)) 0) 64

def ds (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=en m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eB (xN i) (eo m r) == cr c r)) &&
  (List.range 64).all (fun r=>let q:=eo m r;eB d q && ((eB T q ^^ fl) == eB G r))
theorem bH {R T R' E' G d k vs m fl} (b:bh G R' E' = true) (lo:fO true R' G k)
    (h:ds R T R' G d vs m fl = true):cA true R T (d,k,vs,fl):=by
  have bp:=bN b
  simp only [ds,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fx] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aO → aO:=fun r=>⟨eo m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aO):bit (f r) (W d) = true:=(al _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bc R,A true ((bc R').map X) (O f (X a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=en m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cr c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [al]
      exact (he r.val r.isLt).trans (by simp only [cr,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:A true ((bc R').map X) (X (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:O f (X (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eB c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eB c 0)
        rw [al,al]
        exact (he r.val r.isLt).trans (by simp only [cr,hc,Bool.cond_false,j,fx])
      rw [e]
      cases hp:eB c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bu rfl av
  have e:O f (X (W T)) = if fl then eE (X (W G)) else X (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [al]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (al _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eo m r.val) = !(bit r (W G))
      rw [al,← hr,Bool.not_not]
  refine ⟨⟨f,bc R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bQ bp.2.2.2.2.2
    · intro hc
      apply bQ bp.2.2.2.2.2
      rw [← cg (X (W G))]
      exact bM hc
  · rw [e]
    cases fl
    · exact lo
    · intro p I hp ha
      change A true I (eE (X (W G))) at ha
      have hh:=bu rfl ha
      rw [cg] at hh
      exact lo p I hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fV b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bt ((U b n ws).take len)
def fd (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ac:=Nat.div w base
    let gates:=(dI 256 count ac).map fd
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ac (Nat.pow 256 count))
def dW (dict:Index Nat) (cU:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cU then dW dict cU xs ((cX dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dW dict cU xs ((row.take (Nat.sub x cU)).reverse)
def F (dict:Index Nat) (cU:Nat) (ws:List Nat):List (List Nat) :=
  dW dict cU ws []
abbrev L:=df true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fb true
theorem S {T R E t n0 n1 bT M N aY co aw PM QM cuts aI k ji nl} {nx:Index (List Nat)}
    (hc:ee true R T E t n0 n1 bT M N aY co aw PM QM cuts aI)
    (hp:L T k ji) (hn:nl = ji.length) (hx:Index.flatten nx = ji)
    (d:List (List Nat)) (hs:List Nat)
    (h:ch true T k n0 n1 nl bT aY co aw PM QM cuts aI t.perms nx d hs = true) :
    L T (k + 1) d :=
  dA hs hc hp hn hx h
abbrev cp:=BinaryTree (Option Nat)
abbrev V (value:Nat):cp := .node (some value) .nil .nil
abbrev J (left right:cp):cp := .node none left right
def dg:Nat → Nat → List Nat → List cp → cp
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ac:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dg fuel ac more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dg fuel ac xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cp :=
  dg len shape (U b n ws) []
def dT:cp → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dT l (Nat.div w 2) else dT r (Nat.div w 2)
def dl (eD:cp) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ac):=dT eD w
      if Nat.beq v escape then Nat.mod ac b :: dl eD escape b fuel (Nat.div ac b)
      else v :: dl eD escape b fuel ac
def Y (eD:cp) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dl eD escape b 512)
abbrev H R T (ss:List au) := ∀ s ∈ ss,cA true R T s
theorem cS {R T}:H R T []:=fun _ h=>by cases h
theorem bJ {R T s ss} (h:cA true R T s) (hs:H R T ss) :
    H R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem ii {R T a b} (ha:H R T a) (hb:H R T b) :
    H R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bh T R E = true
abbrev Lo R T k:=fO true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ee true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aQ n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def az (z:List au):Index (Nat × List (Nat × Nat × Nat)) → Index bP
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bk true z))
  | .node (.inr k) l r=>Index.branch k (az z l) (az z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ae (z b):Index.flatten (az z b) = (Index.flatten b).map (bk true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [az,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 113 18446744073709551616 32 [0x55005500550055005454545454545454507300005073000050505050505050504c4c4c4c4c4c4c4c3c3c3c3c3c3c3c3c3838383838383838323232323232323230303030303030302a2a2a2a2a2a2a2a222222222222222220202020202020200f0f0a000f0f0a000f0f00000f0f00000f0cffcc0f0cffcc0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a2a0a2a0a2a0a2a0a0a0a0a0a0a0a0a0a080a080a080a0808080808080808080404040404040404020202020202020200ff000a00ff000a00f000f000f000f000aa00aa00aa00aa0000f0f00000f0f00000aaaa0000aaaa,0xcfcccfcccfcccfcccececececececececcccccccccccccccc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0babababababababab0b0b0b0b0b0b0b0af8caf8caf8caf8caf00af00af00af00aeaeaeaeaeaeaeaeaaccaaccaaccaaccaaaaaaaaaaaaaaaaaaaa0a00aaaa0a00aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa0aaa0aaa0aaa0aaa00aa00aa00aa00a8a8a8a8a8a8a8a8a2a2a2a2a2a2a2a2a0aaa0aaa0aaa0aaa0a2a0a2a0a2a0a2a0a0a0a0a0a0a0a08c8c8c8c8c8c8c8c8a8a8a8a8a8a8a8a8888888888888888808080808080808066666666666666665f4c5f4c5f4c5f4c5e5e5e5e5e5e5e5e5a5a5a5a5a5a5a5a55550500555505005544554455445544,0xff0aff0aff0aff0aff00ff00ff00ff00ff000f00ff000f00ff000a00ff000a00fefefefefefefefefdccfdccfdccfdccfcfcfcfcfcfcfcfcfcfcecccfcfcecccfcccfcccfcccfcccfafafafafafafafafaf8faf8faf8faf8faf0faf0faf0faf0fac8fac8fac8fac8f5f50000f5f50000f5f4f5f4f5f4f5f4f5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4f500f500f500f500f4f4f4f4f4f4f4f4f0faf0faf0faf0faf0f50000f0f50000f0f0f0f0f0f0f0f0f0f0a000f0f0a000f0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000eeeeeeeeeeeeeeeeeecceecceecceeccececececececececeaeaeaeaeaeaeaeaddccddccddccddccdcdcdcdcdcdcdcdc,0xffffffff00000000fffff0f0fffff0f0ffffaf8cffffaf8cffffaa88ffffaa88ffffaa0affffaa0affffaa00ffffaa00ffff0f0cffff0f0cffff0f0affff0f0affff0f00ffff0f00ffff0a0affff0a0affff0a08ffff0a08ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffccceccffccceccffaaffaaffaaffaaff50ff50ff50ff50]
def fj:=0xfd30fd30fd30fd30
def gr:List Nat:=[0,1,2,3]
def jr:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,0,4),(3,0,8)]
theorem iL:Bp fj gr jr:=by decide +kernel
def iM:List au:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gY:H gr fj iM :=
  cS
def jq:=(BC [])
def kL:=az iM jq
def js:Tabs:=((Index.flatten jq).map (bk true iM),[],[],[4,5,8,10,11,12,13,14,15],[0,1,2,3,6,7,9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:aU true gr fj js :=
  aT (aL gY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:Cf gr fj jr js 0 9 7 kL:=an iL jt (ae _ _) (by decide +kernel)
def ju:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Lo gr fj 4:=by
  have f3:=S iN (nx:=B []) (nl:=0) (Z fj 2) rfl rfl
  have q3:L fj 3 ju:=(f3 ju (U 2 512 []) (by decide +kernel))
  exact aD iL q3 (by decide +kernel)
def ep:=0x4646464646464646
def gH:List Nat:=[0,1,2]
def jK:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem iS:Bp ep gH jK:=by decide +kernel
def iT:List au:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g2:H gH ep iT :=
  cS
def jJ:=(BC [])
def kQ:=az iT jJ
def jL:Tabs:=((Index.flatten jJ).map (bk true iT),[],[[]],[1,2,6],[0,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:aU true gH ep jL :=
  aT (aL g2 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Cf gH ep jK jL 0 3 5 kQ:=an iS jM (ae _ _) (by decide +kernel)
def lk:cp:=K 21 0x1f2164 256 512 [0x2a281709713d3481594a43]
def g3:=F Wd 113 ((U 128 73 [0x4369c5ea8]).take 5)
def kR:=(B g3)
def g4:=F Wd 113 (Y lk 129 128 [0x1466df6d76c7])
def kS:=(B g4)
def jN:=F Wd 113 ((U 128 73 [0x129eb4]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Lo gH ep 4:=by
  have f1:=S fk (nx:=B []) (nl:=0) (Z ep 0) rfl rfl
  have q1:L ep 1 g3:=(f1 g3 (U 2 512 []) (by decide +kernel))
  have e1:2 = g3.length:=by decide +kernel
  have f2:=S fk (nx:=kR) q1 e1 rfl
  have q2:L ep 2 g4:=(f2 g4 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = g4.length:=by decide +kernel
  have f3:=S fk (nx:=kS) q2 e2 rfl
  have q3:L ep 3 jN:=(f3 jN (U 4 256 [0x72]) (by decide +kernel))
  exact aD iS q3 (by decide +kernel)
def es:=0x2626262626262626
def gJ:List Nat:=[0,1,2]
def jP:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem gI:Bp es gJ jP:=by decide +kernel
def iV:List au:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:H gJ es iV :=
  cS
def jO:=(BC [])
def kT:=az iV jO
def jQ:Tabs:=((Index.flatten jO).map (bk true iV),[],[[]],[1,2,5],[0,3,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:aU true gJ es jQ :=
  aT (aL g5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf gJ es jP jQ 0 3 5 kT:=an gI jR (ae _ _) (by decide +kernel)
def ll:cp:=K 23 0x7c9868 256 512 [0x4a423b291c0c813d71725634]
def g6:=F Wd 113 ((U 128 73 [0x427bc5a29]).take 5)
def kU:=(B g6)
def g7:=F Wd 113 (Y ll 129 128 [0x934dcc9bc8b])
def kV:=(B g7)
def jS:=F Wd 113 ((U 128 73 [0x129eb4]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:Lo gJ es 4:=by
  have f1:=S fm (nx:=B []) (nl:=0) (Z es 0) rfl rfl
  have q1:L es 1 g6:=(f1 g6 (U 2 512 []) (by decide +kernel))
  have e1:2 = g6.length:=by decide +kernel
  have f2:=S fm (nx:=kU) q1 e1 rfl
  have q2:L es 2 g7:=(f2 g7 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = g7.length:=by decide +kernel
  have f3:=S fm (nx:=kV) q2 e2 rfl
  have q3:L es 3 jS:=(f3 jS (U 4 256 [0x27]) (by decide +kernel))
  exact aD gI q3 (by decide +kernel)
def eO:=0x3236323632363236
def fZ:List Nat:=[0,1,2,3]
def jU:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem iW:Bp eO fZ jU:=by decide +kernel
def jY:List au:=[(0x5555,4,[1,2,3],false)]
def iX:List au:=jY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g8:H fZ eO iX :=
  (show H fZ eO jY from bJ (bH (m:=0x6420) iS kP (by decide +kernel)) (cS))
def jT:=(BC (JC 16 5 0x4714514214010))
def kX:=az iX jT
def jV:Tabs:=((Index.flatten jT).map (bk true iX),[],[],[1,2,4,5,9,12,13],[0,3,6,7,8,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:aU true fZ eO jV :=
  aT (aL g8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iY:Cf fZ eO jU jV 5 7 9 kX:=an iW jW (ae _ _) (by decide +kernel)
def jX:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kW:Lo fZ eO 5:=by
  have f4:=S iY (nx:=B []) (nl:=0) (Z eO 3) rfl rfl
  have q4:L eO 4 jX:=(f4 jX (U 8 170 [0x11a200000]) (by decide +kernel))
  exact aD iW q4 (by decide +kernel)
def et:=0x7676767676767676
def gK:List Nat:=[0,1,2]
def j0:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem iZ:Bp et gK j0:=by decide +kernel
def i0:List au:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g9:H gK et i0 :=
  cS
def jZ:=(BC [])
def kZ:=az i0 jZ
def j1:Tabs:=((Index.flatten jZ).map (bk true i0),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j2:aU true gK et j1 :=
  aT (aL g9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf gK et j0 j1 0 5 3 kZ:=an iZ j2 (ae _ _) (by decide +kernel)
def lm:cp:=K 15 0x7914 256 512 [0x564a4017343d8171]
def hA:=F Wd 113 ((U 128 73 [0x2034]).take 2)
def k0:=(B hA)
def hD:=F Wd 113 (Y lm 129 128 [0xfc893])
def k3:=(B hD)
def j3:=F Wd 113 ((U 128 73 [0x129eb4]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kY:Lo gK et 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z et 0) rfl rfl
  have q1:L et 1 hA:=(f1 hA (U 2 512 []) (by decide +kernel))
  have e1:1 = hA.length:=by decide +kernel
  have f2:=S fn (nx:=k0) q1 e1 rfl
  have q2:L et 2 hD:=(f2 hD (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = hD.length:=by decide +kernel
  have f3:=S fn (nx:=k3) q2 e2 rfl
  have q3:L et 3 j3:=(f3 j3 (U 4 256 [0x39]) (by decide +kernel))
  exact aD iZ q3 (by decide +kernel)
def dQ:=0x9292929292929292
def gL:List Nat:=[0,1,2]
def j5:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem hF:Bp dQ gL j5:=by decide +kernel
def i3:List au:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:H gL dQ i3 :=
  cS
def j4:=(BC [])
def k4:=az i3 j4
def j7:Tabs:=((Index.flatten j4).map (bk true i3),[],[[],[1,0,1]],[1,4,7],[0,2,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j8:aU true gL dQ j7 :=
  aT (aL hG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dR:Cf gL dQ j5 j7 0 3 5 k4:=an hF j8 (ae _ _) (by decide +kernel)
def kJ:cp:=K 93 0x1d7264ac676992e4c9f13264 256 512 [0x4a722d2718153b3a1a0c3d734517563471740981433e2e28262a25231e1c1916140d06055b4d4229221b07593c3936]
def hH:=F Wd 113 (Y kJ 129 128 [0x1ac890508086b622a535013])
def k5:=(B hH)
def hJ:=F Wd 113 (Y kJ 129 128 [0xd89f6fa19613ef34e2436c285d4745f1d0b98b833341b775da285e6e86beb0cd9d34a6ba3bf3660b835fe4bf22e88935a1d813a79a20d5a4bd4f62c888])
def k6:=(B hJ)
def hK:=F Wd 113 (Y kJ 129 128 [0x6cfc799af7062f74841e79f7535ee445f19f67e3d7ed2fd677f224d7ba117b8117a05e1cf67e3d7ef3bfcbcc88358703cf75fb4bb892ee4762f7085eef85ee78,0x3625c703e7e33cb27989f996c3cf3ea17ea3bf40cbdc98bdbf77341b78703cf7517bb42f7462f8dbf8cf])
def k7:=(B hK)
def hL:=F Wd 113 (Y kJ 129 128 [0x10f9f8dcbdd45ee66bdc4d7b81af76c])
def k8:=(B hL)
def j9:=F Wd 113 ((U 128 73 [0x129eb4]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j6:Lo gL dQ 6:=by
  have f1:=S dR (nx:=B []) (nl:=0) (Z dQ 0) rfl rfl
  have q1:L dQ 1 hH:=(f1 hH (U 2 512 []) (by decide +kernel))
  have e1:6 = hH.length:=by decide +kernel
  have f2:=S dR (nx:=k5) q1 e1 rfl
  have q2:L dQ 2 hJ:=(f2 hJ (U 16 128 [0x66151141880410006136365162]) (by decide +kernel))
  have e2:37 = hJ.length:=by decide +kernel
  have f3:=S dR (nx:=k6) q2 e2 rfl
  have q3:L dQ 3 hK:=(f3 hK (U 128 73 [0x3f44b44454005312449808f6a408a946a52871105029461c733269e48540111a1088248446f81a17d257956251832061402e0c09240028cf1e465c0004091149,0x4cf93447911a2676293383982f6285f321e4889f3a60b1f205cf1b92e5d1a]) (by decide +kernel))
  have e3:56 = hK.length:=by decide +kernel
  have f4:=S dR (nx:=k7) q3 e3 rfl
  have q4:L dQ 4 hL:=(f4 hL (U 128 73 [0x262b7df3d3a4999e0c1671f8a51121a20b51e8d14b942659d95830a198296c06524d0c20282458a1e3760fb03552918077ac200818878103856a1ee006209285,0x70c6ce1a02d97b05cfdf3f0ea2f267045b63305e05f8f1a39844866a77a1545e]) (by decide +kernel))
  have e4:7 = hL.length:=by decide +kernel
  have f5:=S dR (nx:=k8) q4 e4 rfl
  have q5:L dQ 5 j9:=(f5 j9 (U 16 128 [0x91ca70648253]) (by decide +kernel))
  exact aD hF q5 (by decide +kernel)
def eP:=0xdf92df92df92df92
def f0:List Nat:=[0,1,2,3]
def kf:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem i4:Bp eP f0 kf:=by decide +kernel
def kj:List au:=[(0xff,6,[0,1,2],false)]
def i5:List au:=kj
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hO:H f0 eP i5 :=
  (show H f0 eP kj from bJ (bH (m:=0x642) hF j6 (by decide +kernel)) (cS))
def kc:=(BC (JC 16 13 0x4714614514410431421411401231221211201))
def lb:=az i5 kc
def kg:Tabs:=((Index.flatten kc).map (bk true i5),[],[],[1,4,7,8,9,10,11,12,14,15],[0,2,3,5,6,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kh:aU true f0 eP kg :=
  aT (aL hO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i6:Cf f0 eP kf kg 13 10 6 lb:=an i4 kh (ae _ _) (by decide +kernel)
def ki:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k9:Lo f0 eP 7:=by
  have f6:=S i6 (nx:=B []) (nl:=0) (Z eP 5) rfl rfl
  have q6:L eP 6 ki:=(f6 ki (U 16 128 [0x88888888cba9888876543210]) (by decide +kernel))
  exact aD i4 q6 (by decide +kernel)
def eQ:=0xdc98dc98dc98dc98
def ga:List Nat:=[0,1,2,3]
def kl:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem i7:Bp eQ ga kl:=by decide +kernel
def kp:List au:=[(0xf0f0,4,[0,1,3],true)]
def i8:List au:=kp
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:H ga eQ i8 :=
  (show H ga eQ kp from bJ (bH (m:=0x6142) gI iU (by decide +kernel)) (cS))
def kk:=(BC (JC 16 5 0x4614414314110))
def ld:=az i8 kk
def km:Tabs:=((Index.flatten kk).map (bk true i8),[],[],[3,4,7,10,11,12,14,15],[0,1,2,5,6,8,9,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:aU true ga eQ km :=
  aT (aL hR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:Cf ga eQ kl km 5 8 8 ld:=an i7 kn (ae _ _) (by decide +kernel)
def ko:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lc:Lo ga eQ 5:=by
  have f4:=S i9 (nx:=B []) (nl:=0) (Z eQ 3) rfl rfl
  have q4:L eQ 4 ko:=(f4 ko (U 8 170 [0x8c0440]) (by decide +kernel))
  exact aD i7 q4 (by decide +kernel)
def eR:=0x5352535253525352
def gb:List Nat:=[0,1,2,3]
def ks:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem jc:Bp eR gb ks:=by decide +kernel
def kx:List au:=[(0x3333,4,[0,2,3],false)]
def jd:List au:=kx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hS:H gb eR jd :=
  (show H gb eR kx from bJ (bH (m:=0x6402) iZ kY (by decide +kernel)) (cS))
def kq:=(BC (JC 16 5 0x4714510431411))
def lg:=az jd kq
def kt:Tabs:=((Index.flatten kq).map (bk true jd),[],[],[1,4,6,8,9,12,14],[0,2,3,5,7,10,11,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:aU true gb eR kt :=
  aT (aL hS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:Cf gb eR ks kt 5 7 9 lg:=an jc ku (ae _ _) (by decide +kernel)
def kv:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lf:Lo gb eR 5:=by
  have f4:=S je (nx:=B []) (nl:=0) (Z eR 3) rfl rfl
  have q4:L eR 4 kv:=(f4 kv (U 8 170 [0x8d2488]) (by decide +kernel))
  exact aD jc q4 (by decide +kernel)
def eS:=0xf382f382f382f382
def gc:List Nat:=[0,1,2,3]
def kA:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem jf:Bp eS gc kA:=by decide +kernel
def kE:List au:=[(0xaaaa,4,[1,2,3],true)]
def jg:List au:=kE
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hU:H gc eS jg :=
  (show H gc eS kE from bJ (bH (m:=0x6421) gI iU (by decide +kernel)) (cS))
def ky:=(BC (JC 16 1 0x0))
def li:=az jg ky
def kB:Tabs:=((Index.flatten ky).map (bk true jg),[],[],[1,7,8,9,12,13,14,15],[0,2,3,4,5,6,10,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:aU true gc eS kB :=
  aT (aL hU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:Cf gc eS kA kB 1 8 8 li:=an jf kC (ae _ _) (by decide +kernel)
def kD:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lh:Lo gc eS 5:=by
  have f4:=S jh (nx:=B []) (nl:=0) (Z eS 3) rfl rfl
  have q4:L eS 4 kD:=(f4 kD (U 2 512 [0x0]) (by decide +kernel))
  exact aD jf q4 (by decide +kernel)
def dt:=0xa582a582a582a582
def d4:List Nat:=[0,1,2,3]
def io:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem gt:Bp dt d4 io:=by decide +kernel
def ir:List au:=[(0x3333,6,[0,2,3],false)]
def gu:List au:=ir
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gw:H d4 dt gu :=
  (show H d4 dt ir from bJ (bH (m:=0x6402) hF j6 (by decide +kernel)) (cS))
def im:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def jw:=az gu im
def ip:Tabs:=((Index.flatten im).map (bk true gu),[],[],[1,7,8,10,13,15],[0,2,3,4,5,6,9,11,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:aU true d4 dt ip :=
  aT (aL gw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:Cf d4 dt io ip 13 6 10 jw:=an gt iO (ae _ _) (by decide +kernel)
def kM:cp:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def iq:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jv:Lo d4 dt 7:=by
  have f6:=S gZ (nx:=B []) (nl:=0) (Z dt 5) rfl rfl
  have q6:L dt 6 iq:=(f6 iq (Y kM 13 16 [0x603ceffec6d2a42e33f]) (by decide +kernel))
  exact aD gt q6 (by decide +kernel)
def dO:=0xa0c0a0c0a0c0a0c
def eN:List Nat:=[0,1,2,3]
def iu:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
theorem gx:Bp dO eN iu:=by decide +kernel
def gy:List au:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gz:H eN dO gy :=
  cS
def it:=(BC [])
def jy:=az gy it
def iv:Tabs:=((Index.flatten it).map (bk true gy),[],[],[2,3,9,11],[0,1,4,5,6,7,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:aU true eN dO iv :=
  aT (aL gz (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g0:Cf eN dO iu iv 0 4 12 jy:=an gx iP (ae _ _) (by decide +kernel)
def iw:=F Wd 113 ((U 128 73 [0xbd29eb4]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:Lo eN dO 4:=by
  have f3:=S g0 (nx:=B []) (nl:=0) (Z dO 2) rfl rfl
  have q3:L dO 3 iw:=(f3 iw (U 2 512 []) (by decide +kernel))
  exact aD gx q3 (by decide +kernel)
def bX:=0xf5f3a582f5f3a582
def dP:List Nat:=[0,1,2,3,4]
def iy:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,0,16)]
theorem gA:Bp bX dP iy:=by decide +kernel
def iB:List au:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],true),(0x33333333,7,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0x33003300,4,[0,2,4],true),(0xffff,7,[0,1,2,3],false)]
def iC:List au:=[(0xffff0000,4,[0,1,2,3],true)]
def gB:List au:=(iB ++ iC)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gC:H dP bX gB :=
  (ii (show H dP bX iB from bJ (bH (m:=0x86420) iL kK (by decide +kernel)) (bJ (bH (m:=0x86421) iW kW (by decide +kernel)) (bJ (bH (m:=0x86402) i4 k9 (by decide +kernel)) (bJ (bH (m:=0x86412) i7 lc (by decide +kernel)) (bJ (bH (m:=0x86042) jc lf (by decide +kernel)) (bJ (bH (m:=0x80642) jf lh (by decide +kernel)) (bJ (bH (m:=0x61402) gI iU (by decide +kernel)) (bJ (bH (m:=0x8642) gt jv (by decide +kernel)) (cS))))))))) (show H dP bX iC from bJ (bH (m:=0x18642) gx jx (by decide +kernel)) (cS)))
def ix:=(IC 64 (IC 32 (IC 16 (BC (JC 64 16 0xc08811d1464515144450d1424505140448d1224485120450)) (BC (JC 64 16 0x8540490597a87434a150526541e90794065e99798a20498412516103840e68))) (IC 16 (BC (JC 128 16 0x811e84ea2d85d33208a8e2224cc25850a1398e42751a444a2488946a13a8a22250a844a1d009459112)) (BC (JC 64 16 0x8e43ea288d28d43ea248d28543ea3907a856be9af969e595afa874149a597a854349950ba8246490997a)))) (IC 32 (IC 16 (BC (JC 64 16 0x61e5a583a6069e901152424549ad83a69263501260e6208528960ea0115247404a1583a4365e90f9)) (BC (JC 64 16 0x8563e9ad8ba4542491d092626be9091d24047498b98962ea2c8528247491b16165e90598147499587a))) (IC 16 (BC (JC 64 16 0x6569e915984434a0d97a61660197a41c6390128d41290d96563e98d97a63e50598a8963ea0d152)) (IC 16 (BC (JC 64 16 0x8069ea248128568e9a398268ea190928b204a0911288204a2d97a6666391d28d474a2197a4765ad97a)) (BC (JC 64 5 0x1a61826be9ab9826aea19012))))))
def jA:=az gB ix
def iz:Tabs:=((Index.flatten ix).map (bk true gB),[],[[]],[1,7,8,10,13,15,16,17,20,21,22,23,24,26,28,29],[0,2,3,4,5,6,9,11,12,14,18,19,25,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:aU true dP bX iz :=
  aT (aL gC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cE:Cf dP bX iy iz 133 16 14 jA:=an gA iQ (ae _ _) (by decide +kernel)
def gD:cp:=K 129 0x1fe72647c99327263c918dcb1c19e3d10 256 512 [0x1f095d584b483524211d741312110a08040100766e615244322f2c2b1c4e473f200f50313d727334716d100e026f695a386a75655e4a5664672a66626b685f8163]
def jB:cp:=K 267 0x7b4da1f64e487c48f628e7d132647d49c98f15e4c9c991ef89939327932721e4958 256 512 [0x85163826073379783f0c347767664d4c302c2b61440800312f503d293e730f14211c4809371a0e050417807e8481706949221f6a352a231013632d201806827c584f403c0a113903021d7a75746d6b68625e5d5c564b4a463a2e1501272483605b5a595752514e4341321e1b197f7b72716f6e6c64555345257d0d5f423b652847120b765436]
def fD:=F Wd 113 (Y gD 129 128 [0x528afb4ab3f3d662ed749dde6fbd7357f])
def jC:=(B fD)
def fE:=F Wd 113 (Y gD 129 128 [0x3efb664efb57e4ca7ac1917d60cadf52847b2163fff726530ff5832c8aebeb91b5d150f8afd2c82fcf641bde6fbd456047577a8cb67176affa45739bf48ae86f,0x7a8de2d4a915f6c702d80a2d5e2dd03ec3a65a51dfad9b956d337eb051fdca2f5b03e05e1eb6c196457])
def jD:=(B fE)
def fF:=F Wd 113 (Y gD 129 128 [0x84b15c8e66fa47896cc8e7b21197d908edeae91919dfa5c0f9051f60cf9dcaf901e9646f759c9dd753239ec8c8bec8cadf64636bb211d57fd2323dbf5991cd6f,0x56d329243ec8a464ca7b53239b3269de23b3f48de2df519197d3bc4727e9191e3f48c8d3fda991ce3fd217b9ffeb4c8e7f7ea5191ece465f6463f4d908ffdae9,0x1ea2a515832cb83c591aa91646a64591a8916457591a7916cb8b9fb3bc4efb68e3fb0828a8ac705614cfb35c23f5378fb307a])
def jE:=(B fF)
def fG:=F Wd 113 (Y gD 129 128 [0x51cd8134b88e74fd391cc9fa4647e9a46476fa423ffd232347e9191b5d391ccdf484b3bc473aba72398b269192d9af2e6bc94c29c1e8e7b391ceabfe9473ab95,0x9702c897aceae4591bc5b232f7d9cb9fb394126ce5009b393bece023ed05a82b33e5cde3e75423e7577ce98447d9476e43d391cd9fa46465f4e])
def jF:=(B fG)
def fH:=F Wd 113 (Y gD 129 128 [0x2465b2e0a65f9f3bc4b394621cf4e473a7e9c8e7e9a7239ffe9c8e68fd391ceae9c8e6ffa723983269c8e795])
def jG:=(B fH)
def iA:=F Wd 113 ((U 128 73 [0x65bd29eb4]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:Lo dP bX 9:=by
  have f3:=S cE (nx:=B []) (nl:=0) (Z bX 2) rfl rfl
  have q3:L bX 3 fD:=(f3 fD (U 2 512 []) (by decide +kernel))
  have e3:5 = fD.length:=by decide +kernel
  have f4:=S cE (nx:=jC) q3 e3 rfl
  have q4:L bX 4 fE:=(f4 fE (U 256 64 [0x2c878889878915698586158585871662]) (by decide +kernel))
  have e4:36 = fE.length:=by decide +kernel
  have f5:=S cE (nx:=jD) q4 e4 rfl
  have q5:L bX 5 fF:=(f5 fF (U 256 64 [0x29892e2d2698368a151d3e156d1d2306151434a6331c9ea5232b9ca59da09b9c259a0f3998100f3a2d8788960f31950f8791160f351536891d3518a323001328,0x3e18a4003e15a8696867489317060017991d2375547473730f0f878f0c146a3e160f66599065949315211d8b8c0f0f150f15158d8e090c1c151d518e121d1c15,0xa1d000b23212386a79099151d8515601c1515002310431515104a292969692d2d5454a62a13a526a29c26a01047489f134714149297003e003e151514151515,0x6a6a48488f6b8a69676788a854a17373735494542626919a89a695962c2c1d1c151d]) (by decide +kernel))
  have e5:57 = fF.length:=by decide +kernel
  have f6:=S cE (nx:=jE) q5 e5 rfl
  have q6:L bX 6 fG:=(f6 fG (Y jB 133 256 [0xc4972e5cb9999c97afc936bff4e3cbbba2391f7b95de13f7d1ded47ffdcabff849890ff445fb519ff2d796f11ca1e49dd1143c285850aa9b86e226b9ae2b8223,0x1aaa7594e53af7b469a88f8df87f92fc731c89f8af22f48bdbae6edbbbbf6ee43eeb5fdf786f118ef18c723e35179e9790f33a0ce2624ccbba0bbabffabbfe89,0x100000000039b0d9e80000004a79b0d92bfec3fcbffa69349a44d269b44461112121118cbf8dacf94ca5dddaacfe8fd510a71763b045120ec76402739dbbe29a,0x47bce7cd78e23e6feebb0302f3f0277eeb7db56b1d638e38dbd1791437cf4f0c6929333e349494955558427a7ac3e7a63e168f13075d55a4a4afc95ce3400000,0x4c4d7cf73dcff983060c1830d91111110b0582c1672444456de4471132cfbe917a44571384e5d53f51e45bee44224431917855160600e3e0606fbefbfa38c63,0x57cce62f747cf26ffdf7d222f7d2b81c072ea1fdf7f447df463f7d649af5b6e53c72c966e444d8c88a27cae964b2ee4b95adb5b6db7e95bf91c460c183060c18,0xda7e1a27cfe7085a6d363f69fa0d8f1339bd2d55bdafe7f35d4e834e338ce2a8f63dd978f623144eefbbb4feec4850f30447ea3f83b8ee43e9ce76f6c8f4a7c,0xd378ec770f67b20dd4e7a79677453e2c763b58f7d9393cf339fbcaf8f2724b7dc886319457d2fdd764e4defe4d27dcd936d92d6be79f61bee7fdcfba27cc769,0xaac25c97203d0a5db463f87a52394ae52b6776ae67df13939393d3a74e9d3a74e993939389393a22253a74c69d327272727a6aab4e9d3a6aaaa3b1fb3d9f0fe,0xc499972e5cbca1e5d148c6ebd69be14ca642540320a111dd1488a56295d3298c8f543bfbe84ee770dd806099dcec456569f4f6de3a7d3af4eb9dced56dc6977c,0x17493264c993264c4993264c993a0f79bce9fc4445d317f59ee9264c99385f79bceb7e8a226896f33aff332e5cb972e5cbddf972e5cb972f419d1444fd13f4497,0x2993264d67676766aaaa995553264c988549044f7bcde755e22365e2274e9d3a74e9d13a74e9d3a748f8821522a93aa9f953f1d3a74ed774d7af5eba05726e91,0x1659b162c585555655559655974e9d3a74e9d3a1fd1f5d3a74eb758eb1c71c7dc774e9d3a1111f633ecffddf7df7b3b3b3b3b3b3b3b344444c993264c9930d326,0xefbefbb870e1c11091725f17dcefcf3e3c78f1e3c78f02223e3c78f1badb5b6defbefbf8f1e3c36aaaaaaadb6add8b162c58b162c222258b162c6e3df7df7dd9,0x1222197fbaf26a1c870a97c889922f4adb6d96cf77df7f7d18fdbad96cb87f471fd5ad76db06f3fe38dff4a4fcbd70e1c3870e1c38111b4f1170e1c3825f2be79,0x5cdcc62e0b8399f222227373737322238644d911110c183060c183066ebb576da3060c18888896dbbdb68c183060888efbefba2225555c8e239716e571e4443,0xfdfdfdfdeb359acd62b1630cb1befefefec47118d5830fdfbfbfbfb218c8631ab1583f64beebfd737373736633198cc59c472ce7373]) (by decide +kernel))
  have e6:39 = fG.length:=by decide +kernel
  have f7:=S cE (nx:=jF) q6 e6 rfl
  have q7:L bX 7 fH:=(f7 fH (Y jB 133 256 [0x65fd1515112b56ad5ab56ad5a17c46318e7cf9f3e7cf9c79f3e7cf9f3d6ad5ab0aaaa88afcbf67cf9f3c2b56ad5ab42b1caa831fd37e34f979f3e7cf9d79f911,0x8c3f8fe1c478fd52aada69a69a5b5e2276eddbb76eddbb0a22222410410410403820820820eddbb76118c511120820821dbb76edda1d8644b511704104102e0,0x1857b5106115ac71c71e8fc711d63caf8a8a888d14514514514437a44fa34d34d34d3517ed34d34d35451451450bf2fc8aaaa88d34d35085145144ffd115f4428,0x46aaabe2aad6cb2cb349ecab2b66a55af5ebd7af5ebd7af5c510451071c71c71c71e3bc471c71c71c7af5ebd7185f1111486f8df41c71c7842bd7af5e83eb8d7,0xc2f72aa8aab39eaaab5b6db6dd2fb6adadb3957366cd9b366cd991111965965965991f659659659cd9b36655554555555659659866cd9b3668669af15555a2f,0xf9e79e43d7af5ebd43d0a220d1119555f9e79e78bf1a44bd7af5ebd7af5e11116db6db6db6db92f16db6db6db6ef5ebd7af5e155555555556db6db85ebd7af5e,0x22aabf2fdcf3cf30810410450f90244086d55044677c5056be79e79a6fe4795f39c47d7af5ebd7af5e91113cf3cf3cf3c94ff3cf3cf3cf5ebd7a5f97e5544455,0xa40896db6db6db68db6db6db6db6aed5db53e96dabb5b366cd8444511115233d15112db6db48208208208204465bc479e79e79e791e79e79e792082082085511,0x2a3555151a3468d8df49ef45696aaaaaaaaaaa8faaaaaa5d5554baaaaaaa868d1a3468d555556555555156aaaaa9b366cd9b366cd911105120d9b366cda0d874,0x258b168162c58b165cea58b162d1feaaaaa8a23189c71c71c72ce38e59c71c71d55e338e38e38e38b162c595b55555155555538e38e1a3468d80d1a3468d80d5,0x3366cd9b361366cd9b366cd48126cd9b34471114414418618618658c30cb1861861aafc630c30c30c34d9b366a8c6351ccf8c4631cb78a44fcf7a0c30c340b16,0x1baebaebaebae5ad775d75d21fbef4ff1de23abf18dd75d749fefbcc7c9788eabc6323f17f51f29f0]) (by decide +kernel))
  have e7:13 = fH.length:=by decide +kernel
  have f8:=S cE (nx:=jG) q7 e7 rfl
  have q8:L bX 8 iA:=(f8 iA (U 256 64 [0x12121212121212128886908d0000000000000091000000000000121212128a858f8c89878e8b00000000]) (by decide +kernel))
  exact aD gA q8 (by decide +kernel)
def da:=0xf055f032a0558022
def d5:List Nat:=[0,1,2,3,4,5]
def iE:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,11,15),(3,1,9),(4,0,16),(5,4,36)]
theorem gE:Bp da d5 iE:=by decide +kernel
def iH:List au:=[(0xf0f0f0f0f0f0f0f0,9,[0,1,3,4,5],false)]
def gF:List au:=iH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gG:H d5 da gF :=
  (show H d5 da iH from bJ (bH (m:=0xa86142) gA jz (by decide +kernel)) (cS))
def iD:=(IC 16 (BC (JC 16 16 0x4314214114012312212112018f18d10671661831811651)) (IC 16 (BC (JC 16 16 0x681871861851841641471461451441821801631621611601)) (BC (JC 16 9 0x8e18c18b18a18918816b16a1691))))
def jI:=az gF iD
def iF:Tabs:=((Index.flatten iD).map (bk true gF),[],[],[1,5,15,16,18,20,22,29,31,33,36,37,44,46,48,50],[0,3,4,7,9,11,13,14,17,21,23,28,30,32,38,53])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:aU true d5 da iF :=
  aT (aL gG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g1:Cf d5 da iE iF 41 16 16 jI:=an gE iR (ae _ _) (by decide +kernel)
def kO:cp:=K 13 0x1c98 256 512 [0x70655e4a3d3481]
def kN:cp:=K 83 0x6e9939327c99393279264 64 682 [0x140a689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c6103081]
def iG:=F Wd 113 (Y kO 129 128 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jH:Lo d5 da 10:=by
  have f9:=S g1 (nx:=B []) (nl:=0) (Z da 8) rfl rfl
  have q9:L da 9 iG:=(f9 iG (Y kN 41 64 [0x6943484d55945e59a49c7fffffffd1841fb18423bdef5eb8ed96ff84260006e9aa8ac92882fff1cb0c]) (by decide +kernel))
  exact aD gE q9 (by decide +kernel)

def raw:Nat:=17318012042352099362
def wit:Circuit:=⟨[⟨.or,[4,1]⟩,⟨.or,[4,0]⟩,⟨.and,[6,0]⟩,⟨.or,[8,3]⟩,⟨.or,[8,5]⟩,⟨.not,[6]⟩,⟨.and,[10,2]⟩,⟨.or,[3,11]⟩,⟨.not,[9]⟩,⟨.and,[14,7]⟩,⟨.and,[13,12]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (il raw) 12 :=
  ⟨wit,legal,by decide,e9 legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (il raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dn (T:=raw) (Tp:=da) (V:=12) (p0:=36) (p1:=38) (p2:=54) (p3:=55)
    (by decide +kernel) (by decide +kernel) gE jH h hlt
end PEqualNP.Outside.V_meta_129041__k12

theorem PEqualNP.Outside.V_meta_129041__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318012042352099362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17318012042352099362 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129041__k12.upper, PEqualNP.Outside.V_meta_129041__k12.lower⟩
