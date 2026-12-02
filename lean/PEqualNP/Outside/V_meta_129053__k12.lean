import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129053__k12
open PEqualNP.CircuitLowerBounds
abbrev aD:=BitVec 64
abbrev aP:=Fin 64
def zero:aD:=0
def df:aD:=BitVec.allOnes 64
def fe (a:aD):aD := ~~~a
def bw (d:Nat) (a b:aD):aD :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aB (a:aD):Prop:=a ≠ zero ∧ a ≠ df
def aG (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dj (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aH {u d} (h:aG u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eL {u d} (h:aG u d) (a b:aD):bw d a b = bw (dj d) b a:=by
  rcases aH h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bw,dj,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fX {u d} (h:aG u d):aG u (dj d) ∧ dj (dj d) = d:=by
  rcases aH h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aq:aD):Nat → Finset aD → Prop
  | 0,S=>S = {aq} ∧ aB aq
  | k + 1,S => ∃ (U:Finset aD) (a b:aD) (d:Nat),aG u d ∧ S = insert a (insert b U) ∧
      aB a ∧ aB b ∧ a ≠ b ∧
      bw d a b ∉ insert a (insert b U) ∧ Live u aq k (insert (bw d a b) U)
theorem Live.stop {u} {aq:aD} (hp:aB aq):Live u aq 0 {aq}:=⟨rfl,hp⟩
theorem Live.binary {u} {aq:aD} {k:Nat} {U:Finset aD} {a b:aD} {d:Nat} (hd:aG u d)
    (ha:aB a) (hb:aB b) (hab:a ≠ b)
    (hfresh:bw d a b ∉ insert a (insert b U)) (tail:Live u aq k (insert (bw d a b) U)) :
    Live u aq (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aq:aD} {ba : ∀ (k:Nat) (S:Finset aD),Live u aq k S → Prop}
    (stop : ∀ (hp:aB aq),ba 0 {aq} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aD} {a b:aD} {d:Nat} (hd:aG u d)
      (ha:aB a) (hb:aB b) (hab:a ≠ b)
      (hfresh:bw d a b ∉ insert a (insert b U)) (tail:Live u aq k (insert (bw d a b) U)),
      ba k (insert (bw d a b) U) tail →
      ba (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aD} (h:Live u aq k S):ba k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma ds {u aq k S} (h:Live u aq k S) : ∀ a ∈ S,aB a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gb {u aq k S} (h:Live u aq k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bw d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aP) (a:aD):Bool:=a.getLsbD i.val
private lemma aW (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bk (i):bit i df = true:=by simp only [bit,df,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cq (i) (a:aD):bit i (fe a) = !(bit i a):=by simp only [bit,fe,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aD):bit i (bw d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bw
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aU {a b:aD} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cw (u:Bool) (a:aD):aD:=if u && bit 0 a then fe a else a
theorem gi (a:aD):cw false a = a:=rfl
theorem hU (a:aD):bit 0 (cw true a) = false:=by
  cases h:bit 0 a <;> simp only [cw,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cq,Bool.not_true]
theorem fv {u} {a:aD} (h:bit 0 a = false):cw u a = a:=by simp only [cw,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gL (a:aD):fe (fe a) = a:=by simp only [fe,BitVec.not_not]
theorem fO (a:aD):cw true (fe a) = cw true a:=by
  cases h:bit 0 a <;> simp only [cw,cq,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gL]
theorem fx {a:aD} (h:aB (fe a)):aB a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fy {u} {a:aD} (h:aB (cw u a)):aB a:=by
  unfold cw at h
  split at h
  · exact fx h
  · exact h
def bT (d:Bool) (a b:aD):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aD):bit i (bT d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bT,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bT,bit,ite_true,BitVec.getLsbD_or]]
theorem gj (d:Bool) (a b:aD) :
    ∃ e,e < 4 ∧ cw true (bT d a b) = bw e (cw true a) (cw true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aU
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cw,bQ,ha,hb,bX,cq,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aD) (g:Gate):aD :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bT false) df
  | .or=>xs.foldr (bT true) zero
  | .not=>fe (xs.headD zero)
  | _=>zero
def bN:List Gate → List aD → List aD
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aO (w:List aD) (v:aD):Prop:=v ∈ w ∨ ¬aB v
def cK (u:Bool) (w:List aD) (v:aD):Prop:=aO w (cw u v)
private lemma eM (a:aD) :
    bw 0 a df = a ∧ bw 1 a zero = a ∧
    bw 0 a zero = zero ∧ bw 1 a df = df ∧
    bw 0 a a = a ∧ bw 1 a a = a ∧ bw 2 a a = zero ∧ bw 3 a a = zero ∧ bw 2 a zero = a ∧
    bw 3 zero a = a ∧ bw 2 zero a = zero ∧ bw 3 a zero = zero ∧ bw 0 zero a = zero ∧ bw 1 zero a = a ∧
    bw 0 df a = a ∧ bw 1 df a = df:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aU <;> intro i <;>
    simp only [bX,aW,bk,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gK:fe zero = df ∧ fe df = zero:=by decide
private lemma cP {w:List aD} {a:aD} (h:aO w a) :
    a = zero ∨ a = df ∨ a ∈ w ∧ aB a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = df
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cJ (u:Bool) (w:List aD) (z:aD):Prop :=
  ∃ d a b,aG u d ∧ a ∈ w ∧ b ∈ w ∧ aB a ∧ aB b ∧ a ≠ b ∧ z = bw d a b
private lemma fF {u w a b} (d:Nat) (hd:aG u d) (ha:aO w a) (hb:aO w b)
    (no:u = true → a ≠ df ∧ b ≠ df) :
    aO w (bw d a b) ∨ cJ u w (bw d a b):=by
  have rz:aO w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aO w df:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eM a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eM b
  by_cases he:a = b
  · subst b
    left
    rcases aH hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cP ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aH hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aH hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cP hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aH hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aH hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem du (a:aD):cw true a ≠ df:=by
  intro h
  have:=hU a
  rw [h,bk] at this
  exact Bool.noConfusion this
theorem d7 {u w a b} (d:Bool) (ha:cK u w a) (hb:cK u w b) :
    cK u w (bT d a b) ∨ cJ u w (cw u (bT d a b)):=by
  cases u
  · have e:bT d a b = bw (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fF (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cK
    simp only [gi] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gj d a b
    unfold cK
    rw [eq]
    exact fF e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨du a,du b⟩)
theorem bU {u w} {v:aD} (h:v = zero ∨ v = df):cK u w v:=by
  refine Or.inr fun hp => ?_
  have:=fy hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c6 {u} (w:List aD) (i:Nat):cK u (w.map (cw u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bU (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gO {w a} (h:cK true w a):cK true w (fe a):=by
  unfold cK
  rwa [fO]
def aQ (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gw (u:Bool) (w:List aD) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aQ g = false) :
    cK u (w.map (cw u)) (gv w g) ∨ (aQ g = false ∧ cJ u (w.map (cw u)) (cw u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cK u (w.map (cw u)) ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else df)) ∨
      cJ u (w.map (cw u)) (cw u ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else df))):=by
    have unit (v:aD):bT d v (if d then zero else df) = v:=by
      apply aU
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bk,Bool.and_true];simp only [ite_true,bQ,aW,Bool.or_false]]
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
          exact d7 d (c6 w i) (c6 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bU (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gK]))
    | cons i l=>exact gO (c6 w i)
private lemma d8 {u aq} {w:List aD} {z:aD} {k S c} (h:Live u aq k S)
    (hz:aO w z ∨ (c = 1 ∧ cJ u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aq k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=ds h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bw d a b)
        have ht:Live u aq k (insert (bw d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bw d a b ∉ insert a (insert b U):=by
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
private lemma gS {u aq} (gs:List Gate) (w:List aD)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aQ g = false)
    (hp:aB aq) (hout:aq ∈ (bN gs w).map (cw u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aQ g) ∧ Live u aq k S ∧ ∀ a ∈ S,a ∈ w.map (cw u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aq},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gw u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aO (w.map (cw u)) (cw u (gv w g)) ∨
        ((if aQ g then 0 else 1) = 1 ∧ cJ u (w.map (cw u)) (cw u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=d8 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aQ g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gp (i) (w:List aD) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aW _).symm
  | some a=>rfl
private lemma h6 (i) (g:Gate) (w:List aD)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gp]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bk _
    | cons a l ih =>
      change bit i (bT false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aW _
    | cons a l ih =>
      change bit i (bT true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fe zero) = !false
      rw [cq,aW]
    | cons a l=>exact cq _ _
private lemma ek (gs:List Gate) (i) (w:List aD)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,h6 i g w (hg g (List.mem_cons_self ..))]
abbrev an (R:Type):=R → Bool
def eK {R} (a:an R):an R:=fun r => !(a r)
def az {R} (isOr:Bool) (a b:an R):an R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def di {R} (d:Nat) (a b:an R):an R :=
  if d = 0 then az false a b else if d = 1 then az true a b else
    if d = 2 then az false a (eK b) else az false (eK a) b
def ag {R} (a:an R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:an R):Nat:=by
  classical exact if ag a then 1 else 0
noncomputable def dB {R} (xs:List (an R)):Nat:=(xs.map bM).sum
def D {R} (u:Bool) (hY:List (an R)) (v:an R):Prop :=
  v ∈ hY ∨ ag v ∨ (u = true ∧ eK v ∈ hY)
def dS {R} (u:Bool) (hY xs:List (an R)) := ∀ a ∈ xs,D u hY a
def Reach {R} (u:Bool) (ac:List (an R)):Nat → List (an R) → Prop
  | 0,b=>b = ac
  | p + 1,c => ∃ (op:Bool) (O:List (an R)) (a b:an R),Reach u ac p O ∧ D u O a ∧
      D u O b ∧ c = az op a b :: O
theorem Reach.start {R u} {ac:List (an R)}:Reach u ac 0 ac:=rfl
theorem Reach.two {R u} {ac:List (an R)} {p O a b} (op:Bool) (h:Reach u ac p O)
    (ha:D u O a) (hb:D u O b):Reach u ac (p + 1) (az op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ac:List (an R)} {ba : ∀ p O,Reach u ac p O → Prop}
    (start:ba 0 ac Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ac p O) (ha:D u O a)
      (hb:D u O b),ba p O h →
      ba (p + 1) (az op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ac p O):ba p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aA {α:Type} (kU:Bool) (x:α) (xs:List α):=if kU then x :: xs else xs
def Run {R} (u:Bool) (bt:an R):Nat → List (an R) → Prop
  | 0,zs=>List.Perm [bt] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:an R) (ad:List (an R)),aG u op ∧ (a :: b :: ad).Perm zs ∧
      Run u bt s (di op a b :: aA ka a (aA kb b ad))
theorem Run.stop {R u} {bt:an R}:Run u bt 0 [bt]:=List.Perm.refl _
theorem Run.perm {R u} {bt:an R} {s:Nat} {xs zs:List (an R)} (p:xs.Perm zs)
    (h:Run u bt s xs):Run u bt s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ad,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ad,hd,q.trans p,h⟩
theorem Run.two {R u} {bt:an R} {s:Nat} {a b:an R} {ad:List (an R)} (op:Nat) (hd:aG u op) (ka kb:Bool)
    (h:Run u bt s (di op a b :: aA ka a (aA kb b ad))):Run u bt (s + 1) (a :: b :: ad) :=
  ⟨op,ka,kb,a,b,ad,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bt:an R} {ba : ∀ s ws,Run u bt s ws → Prop}
    (stop:ba 0 [bt] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bt s xs),ba s xs h → ba s zs (Run.perm p h))
    (two : ∀ {s a b ad} (op:Nat) (hd:aG u op) (ka kb:Bool) (h:Run u bt s (di op a b :: aA ka a (aA kb b ad))),
      ba s _ h → ba (s + 1) (a :: b :: ad) (Run.two op hd ka kb h))
    {s ws} (h:Run u bt s ws):ba s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ad,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cl {R} (a:an R) (xs):dB (a :: xs) = bM a + dB xs:=by simp only [dB,List.map_cons,List.sum_cons]
theorem d3 {R} (a:an R) (xs) (k:Bool):dB xs ≤ dB (aA k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:an R} (h:ag a):ag (eK a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cj {R} (a:an R):eK (eK a) = a:=by funext r;simp only [eK,Bool.not_not]
theorem eN {R} (a:an R):bM (eK a) = bM a:=by
  have:ag (eK a) ↔ ag a:=⟨fun h=>cj a ▸ bO h,bO⟩
  by_cases h:ag a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ag (eK a) from fun x=>h (this.mp x),ite_false]
theorem bv {R u} {O:List (an R)} {a} (hu:u = true) (h:D u O a):D u O (eK a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cj a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem dW {R} {a b:an R} (op) (h:ag a) (g:ag b):ag (az op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dX {R u} (op) {a b:an R} {O}
    (h:ag a ∨ ag b) (ha:D u O a) (hb:D u O b):D u O (az op a b):=by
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
theorem bi {R u} {O v} (w:an R) (h:D u O v):D u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fg {R u} (ac:List (an R)) {p O a b} (op) (hp:Reach u ac p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q al,Reach u ac q al ∧ D u al (az op a b) ∧
      (∀ v,D u O v → D u al v) ∧ q + bM a + bM b ≤ p + 1 + bM (az op a b):=by
  classical
  by_cases c:ag a ∨ ag b
  · refine ⟨p,O,hp,dX op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ag a <;> by_cases cb:ag b
    · simp only [bM,ca,cb,dW op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ag a:=fun h=>c (Or.inl h)
    have cb : ¬ag b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bi _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem dI {R u} {O:List (an R)} {d a b} (hd:aG u d) (ha:D u O a) (hb:D u O b) :
    ∃ op x y,di d a b = az op x y ∧ D u O x ∧ D u O y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aH hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eK b,rfl,ha,bv hu hb,rfl,eN b⟩
  · exact ⟨false,eK a,b,rfl,bv hu ha,hb,eN a,rfl⟩
theorem eO {R u} (ac:List (an R)) {p O a b} (d) (hd:aG u d) (hp:Reach u ac p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q al,Reach u ac q al ∧ D u al (di d a b) ∧
      (∀ v,D u O v → D u al v) ∧ q + bM a + bM b ≤ p + 1 + bM (di d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dI hd ha hb
  rw [e,← cx,← cy]
  exact fg ac op hp hx hy
theorem c9 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aA k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dq {R u} {bt:an R} (nc : ¬ag bt) {s ws}
    (h:Run u bt s ws) (ac:List (an R)) {p O}
    (hp:Reach u ac p O) (hs:dS u O ws) :
    ∃ q al,Reach u ac q al ∧ D u al bt ∧ q + dB ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dB,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gx:dS u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gx
    exact ⟨q,W,hW,hv,by simpa only [dB,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b ad op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eO ac op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dS u T (di op a b :: aA ka a (aA kb b ad)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c9 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c9 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dz:=d3 a (aA kb b ad) ka
    have hlen' := d3 b ad kb
    rw [cl] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cl,cl]
    omega
def ab (a:aD):an aP:=fun r=>bit r a
def bL (f:an aP):aD:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bg (f:an aP) (r:aP):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ci (v:aD):bL (ab v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bg (ab v) ⟨j,hj⟩
theorem dZ (f:an aP):ab (bL f) = f:=by funext r;exact bg f r
theorem hV (a:aD):ab (fe a) = eK (ab a):=by funext r;exact cq _ _
theorem fP (d:Nat) (a b:aD):ab (bw d a b) = di d (ab a) (ab b):=by
  funext r;simp only [ab,bX,di];split_ifs <;> rfl
theorem eS {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aA d a l).map f = aA d (f a) (l.map f):=by cases d <;> rfl
theorem cG {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aA k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c7 (k:Bool) (a:aD) (l:List aD) :
    (aA k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bY (a b:aD) (U:Finset aD) :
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
theorem eQ {u} {T:aD} {k S} (h:Live u T k S) (v:List aD)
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
    let mid:=aA kb b ad
    let tail:=aA ka a mid
    have er:ad.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ad:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ad:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ad.Nodup:=Finset.nodup_toList _
    have bm:=cG kb b ad hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aA];rw [h];exact ar
      · dsimp only [mid,aA];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cG ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aA ka a (aA kb b ad)).toFinset = U
      rw [c7,c7,er]
      exact bY a b U
    have hf:bw d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bw d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bw d a b :: aA ka a (aA kb b ad)).map ab) at progress
    rw [List.map_cons,eS,eS,fP] at progress
    have perm:(a :: b :: ad).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gl (f:an aP):bL (eK f) = fe (bL f):=by
  rw [← ci (fe (bL f)),hV,dZ]
theorem fb (d:Bool) (f g:an aP):bL (az d f g) = bT d (bL f) (bL g):=by
  apply aU;intro r;rw [bg,bQ,bg,bg];cases d <;> rfl
theorem cf {u} {O:List (an aP)} {a} (h:D u O a) :
    cK u ((O.map bL).map (cw u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bU
    cases b
    · exact Or.inl (aU fun i=>(bg _ i).trans (aW i).symm)
    · exact Or.inr (aU fun i=>(bg _ i).trans (bk i).symm)
  · have:=gl a
    refine Or.inl ?_
    rw [← fO,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dQ {u} {ac:List (an aP)} {p O}
    (h:Reach u ac p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bL).map (cw u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ac.map bL).map (cw u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fb] at sub
    have rep:=d7 d (cf ha) (cf hb)
    obtain ⟨k',S',hk,run',sub'⟩:=d8 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aS (a:aD):Bool := !(bit 0 a)
theorem fN {u} {w:List aD} (h:w.all aS = true):w.map (cw u) = w:=by
  have e:w.map (cw u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fv (by have hw:=List.all_eq_true.mp h a ha;simp only [aS,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fA {u} {ac:List aD} {p O T} (hp:aB T) (nT:aS T = true) (nR:ac.all aS = true)
    (h:Reach u (ac.map ab) p O) (hit:D u O (ab T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ac:=by
  have hm:=cf hit
  rw [ci] at hm
  unfold cK at hm
  rw [fv (by simp only [aS,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dQ h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ac.map ab).map bL = ac:=by simp only [List.map_map,Function.comp_def,ci,List.map_id']
  rw [e,fN nR] at hs
  exact hs
theorem bK {u T k S} (h:Live u T k S) {r s:aP}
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
theorem dd {u T k S} (h:Live u T k S) (ac:List aD) (a:aD)
    (sub : ∀ v ∈ S,v ∈ ac) (r s:aP) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ac,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cM {u T k S} (h:Live u T k S) (none:u = false) {r s:aP}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bX] at hp hn
      subst none
      rcases aH hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def ie (u:Bool) (ac:List aD) (T:aD) (L:Nat):Prop :=
  ∀ p O,Reach u (ac.map ab) p O → D u O (ab T) → L ≤ p
def ae (u:Bool) (T:aD) (cap:Nat) (S:Finset aD):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dg (T:aD) (ac:List aD) (a:aD):Prop :=
  ∃ r s:aP,bit r T ≠ bit s T ∧ ∀ v ∈ ac,v ≠ a → bit r v = bit s v
theorem dk {u ac T L} (hp:aB T) (nT:aS T = true) (nR:ac.all aS = true)
    (essential : ∀ a ∈ ac,dg T ac a)
    (noRun:ae u T L ac.toFinset):ie u ac T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fA hp nT nR h ha
  have he:ac.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dd run ac a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bS {v:aD} (hv:aB v) : ¬ag (ab v):=by
  rintro ⟨b,h⟩
  have hr:cK false [] v:=by
    apply bU
    cases b
    · exact Or.inl (aU fun i=>(congrFun h i).trans (aW i).symm)
    · exact Or.inr (aU fun i=>(congrFun h i).trans (bk i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aD:=BitVec.ofNat 64 a
def bx:Nat:=18446744073709551615
def eH (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fE (w p:Nat):eH w p = w.testBit p:=by
  unfold eH
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def eI (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem ao (r:aP) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem au (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bz (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cD (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem hS {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cd (w p:Nat):eI w (Nat.pow 2 p) = w.testBit p:=by
  unfold eI
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [au,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [au,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [hS hnz];rfl
theorem gn (o a b:Nat):W (nb o a b) = bw o (W a) (W b):=by
  apply aU;intro r;rw [bX,ao,ao,ao]
  by_cases h0:o = 0
  · subst h0;exact au a b _
  by_cases h1:o = 1
  · subst h1;exact bz a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cD,au];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [hS h0,hS h1,hS h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cD,au];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gq (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aG u e ∧ ∀ a b,bw o a b = bw e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bw,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem iy:W bx = df:=by
  apply aU;intro r;rw [ao,bk];revert r;decide +kernel
theorem ig {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bc (R:List Nat):List aD:=R.map fun i=>W (xN i)
def fT (u:Bool) (R:List Nat) (T L:Nat):Prop:=ie u (bc R) (W T) L
def bj (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bc R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev i3 (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aS (W T) = true ∧ (bc R).Nodup ∧ (bc R).all aS = true ∧
  (∀ a ∈ bc R,dg (W T) (bc R) a) ∧ aB (W T)
theorem bP {T R E} (h:bj T R E = true):i3 T R:=by
  simp only [bj,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bc R,dg (W T) (bc R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [ao,ao];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [ao,ao]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(ao 0 T).trans h0;simp only [aS,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(ao 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aS,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aW,aW] at hd;exact hd rfl
      · intro hh;rw [hh,bk,bk] at hd;exact hd rfl
theorem i7 {u T R E K} (hB:bj T R E = true) (h:ae u (W T) K (bc R).toFinset) :
    fT u R T (K + 1):=by
  have b:=bP hB
  exact dk b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem ed : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aX (ws:List aD) (a b:aD) (d:Nat) (ka kb:Bool):List aD :=
  bw d a b :: aA ka a (aA kb b ((ws.erase a).erase b))
theorem d1 {l:List aD} (h:l.Nodup) (a:aD):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fW {u} {T:aD} {cap:Nat} {ws:List aD} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aG u d → ∀ ka kb,a ≠ b → bw d a b ∉ ws →
      aB (bw d a b) → (aX ws a b d ka kb).length ≤ cap →
      ae u T (cap - 1) (aX ws a b d ka kb).toFinset) :
    ae u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bw d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=ds tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ad:=(ws.erase a).erase b
    have er:ad.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ad = (ws.erase a).erase b by rfl,d1 (hn.erase _) b,d1 hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aA ka a (aA kb b ad)).toFinset = U:=by
      rw [c7,c7,er,he,her]
      exact bY a b U
    have rn:ad.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ad:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ad:=(hn.erase a).not_mem_erase
    have nk:=cG kb b ad rn br
    have ax:a ∉ aA kb b ad:=by cases hkb:kb;exact ar;simp only [aA,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aX ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cG ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aX ws a b d ka kb).toFinset = insert (bw d a b) U:=by
      change (bw d a b :: aA ka a (aA kb b ad)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gb tail
    have len:(aX ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eD (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bB (ad:List Nat) (a b z:Nat) (ka kb:Bool):List aD:=W z :: aA ka (W a) (aA kb (W b) (ad.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aZ (ad:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ad else ad) else bif kb then b :: ad else ad)
theorem dK (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aZ ad a b z ka kb).map W).toFinset = (bB ad a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aZ,bB,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fk (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aZ ad a b z ka kb).length = (bB ad a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aZ,bB,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fm {ad:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aZ ad a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ad:=by
  cases ka <;> cases kb <;> simp only [aZ,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem ga {ad:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bB ad a b z ka kb).Nodup) :
    ((aZ ad a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aZ ad a b z ka kb).map W).toFinset.card = (bB ad a b z ka kb).length:=by
    rw [dK,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fk]
def km:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>km xs n
theorem eC : ∀ {l:List α} {n:Nat} {x:α},km l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eC h)
def iz:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && iz (y :: l)
theorem go {l:List Nat} (h:iz l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [iz,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [iz,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fU {l:List Nat} (h:iz l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=go h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ig (h2 x hx) (h2 y hy) e⟩
def cp (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ae u (W T) k (s.map W).toFinset
theorem ff (u T k):cp u T k []:=fun _ h=>by cases h
theorem dV {u T k D1 D2} (h1:cp u T k D1) (h2:cp u T k D2):cp u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bh {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ df) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bx || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bx || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact iy))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aM {u R T E K W'} (hB:bj T R E = true) (hI:cp u T K W')
    (h:W'.contains (R.map xN) = true):fT u R T (K + 1):=by
  apply i7 hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bc,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:an R):an S:=fun r=>a (rows r)
theorem d0 {R S:Type} (rows:S → R) (k:Bool) (a:an R) (ws) :
    (aA k a ws).map (X rows) = aA k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cQ {R S:Type} (rows:S → R) (d) (a b:an R) :
    X rows (di d a b) = di d (X rows a) (X rows b):=by unfold di;split_ifs <;> rfl
theorem eE {R S:Type} {u} (rows:S → R) {bt s ws} (h:Run u bt s ws) :
    Run u (X rows bt) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,d0,cQ] at ih ⊢;exact Run.two op hd ka kb ih
theorem dC {R S:Type} {u} (rows:S → R) {bt s ws} (h:Run u bt s ws)
    (nc : ¬ag (X rows bt)) {ac:List (an S)} {p O L}
    (hp:Reach u ac p O) (hs:dS u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ac q bs → D u bs (X rows bt) → L ≤ q) :
    L + dB (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dq nc (eE rows h) ac hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aF:=Nat × Nat × List Nat × Bool
def cE (u:Bool) (R:List Nat) (T:Nat) (s:aF):Prop :=
  (∃ (f:aP → aP) (ac:List aD),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bc R,D u (ac.map ab) (X f (ab a))) ∧
    ¬ag (X f (ab (W T))) ∧
    ∀ p O,Reach u (ac.map ab) p O → D u O (X f (ab (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def e9 (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (e9 d l)
def fn (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fn u (bif eD u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eP (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aP → aP) (v:Nat):an aP:=X f (ab (W v))
def PS (u:Bool) (f:aP → aP) (O:List (an aP)) (P:List Nat):Prop := ∀ v ∈ P,D u O (RF f v)
theorem cC (f:aP → aP) (v:Nat) (r:aP):RF f v r = v.testBit (f r).val:=ao _ _
theorem dF {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [ao] at h;rw [cC,cC]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eF {f:aP → aP}:RF f 0 = fun _=>false:=by funext r;rw [cC];exact Nat.zero_testBit _
theorem gP {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fD {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eK (RF f m):=by
  funext r;have h:=dom r;rw [ao] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cC,cC]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gt {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ag (RF f v):=by
      rw [← dF dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eF];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gP dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem i4 {u} {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):D u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dF dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eF];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gP dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fD dom] at e
    have e' := bv hu e;rwa [cj] at e'
theorem gM {u} {f:aP → aP} {ac O p P} (o a b:Nat) (ho:eD u o = true) (hr:Reach u ac p O) (hP:PS u f O P)
    (ha:D u O (RF f a)) (hb:D u O (RF f b)) :
    ∃ al,Reach u ac (p + 1) al ∧ PS u f al P ∧ D u al (RF f (nb o a b)) ∧ ∀ v,D u O v → D u al v:=by
  obtain ⟨e,he,heq⟩:=gq u o ho
  have hn:RF f (nb o a b) = di e (RF f a) (RF f b):=by unfold RF;rw [gn,heq,fP,cQ]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dI (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bi _ (hP v hv),?_,fun v hv=>bi _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fG {u} {f:aP → aP} {O P} (hP:PS u f O P) (i:Nat):D u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eF⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gc {u} {f:aP → aP} {ac} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ac p O)
    (hP:PS u f O P) : ∃ al,Reach u ac (p + cs.length) al ∧ PS u f al (fn u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ al,Reach u ac (p + 1) al ∧ PS u f al (bif eD u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eD u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bi _ (hP v hv)⟩
      · obtain ⟨al,h1,h2,h3,_⟩:=gM c.1 _ _ ho hr hP (fG hP c.2.1) (fG hP c.2.2)
        refine ⟨al,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨al,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cF (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cF u d m)
def cr (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cr u d P vs (Nat.add acc 1)
    else if avD u d P m then cr u d P vs acc
    else none
def dr (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ei (u:Bool) (k:Nat) (ad:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match cr u c.1 c.2.2.2 ad 0 with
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
theorem cS {u} {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact i4 dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cF u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dF dom v]
    unfold cF at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fD dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bv hn.1 got
      rwa [cj] at out
    · exact got
theorem cT {u} {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),cr u d P l acc = some s0 →
      (∀ v ∈ l,D u O (RF f v)) ∧ acc + e9 d l = s0
  | [],acc,s0,h=>by
    simp only [cr,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [e9,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cr at h;dsimp only at h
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (e9 d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cT dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cS dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (e9 d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem ia {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    e9 d l ≤ dB (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cl];exact Nat.add_le_add (gt dom v) ih
theorem d2 {f:aP → aP} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (an aP)) :
    dr d ka a + dB l ≤ dB (aA ka (RF f a) l):=by
  cases ka
  · simp only [dr,aA,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gt dom a) _
theorem fI (f:aP → aP) (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bB ad a b z ka kb).map ab).map (X f) =
      RF f z :: aA ka (RF f a) (aA kb (RF f b) (ad.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bB,aA,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gR (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aP → aP) (ac:List aD) (O:List (an aP)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ag (X f (ab (W T))) ∧ Reach u (ac.map ab) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ac.map ab) p O → D u O (X f (ab (W T))) → c.2.1 ≤ p
theorem fV {u R T c k ad a b o ka kb} (hc:gR u R T c) (ho:eD u o = true)
    (nd:(bB ad a b (nb o a b) ka kb).Nodup)
    (h:ei u k ad a b (nb o a b) ka kb c = true) :
    ae u (W T) k (bB ad a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ac,O,dom,nc,hr,hP,lo⟩:=hc
  unfold ei at h
  cases hr0:cr u c.1 c.2.2.2 ad 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cT dom hP ad 0 s0 hr0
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
        (e9 c.1 ad + cn c.1 (nb o a b)) + (dr c.1 ka a + dr c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dr c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dr c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ac.map ab) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u O v → D u bank' v) ∧
        k + q < c.2.1 + ((e9 c.1 ad + cn c.1 (nb o a b)) + (dr c.1 ka a + dr c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨al,n1,n2,n3,n4⟩:=gM o a b ho hr hP (cS dom hP ha') (cS dom hP hb')
        refine ⟨_,al,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cS dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dS u bank' (((bB ad a b (nb o a b) ka kb).map ab).map (X f)):=by
      rw [fI]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aA kb (RF f b) (ad.map (RF f)),D u bank' v:=by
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
    have cW:=dC f (eQ run _ nd rfl) nc r1 supp lo
    rw [fI,cl] at cW
    have m1:=d2 dom ka a (aA kb (RF f b) (ad.map (RF f)))
    have m2:=d2 dom kb b (ad.map (RF f))
    have m3:=ia dom ad
    have m4:=gt dom (nb o a b)
    omega
def bC (u:Bool) (Z:List aF) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fn u (eP s.1 s.2.2.1) c.2).map (cF u s.1))
theorem ej {u d} {f:aP → aP} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cF u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cF
  dsimp only
  split
  · rename_i hn
    rw [fD dom]
    simp only [Bool.and_eq_true] at hn
    exact bv hn.1 (hP x hx)
  · exact hP x hx
theorem aT {u R T} {Z:List aF} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cE u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bC u Z),gR u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ac,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ac.map ab) (eP (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dF dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=gc q.2 (Reach.start (u:=u) (ac:=ac.map ab)) ps
  exact ⟨f,ac,O,dom,nc,by simpa only [bC,Nat.zero_add] using b1,
    by simpa only [bC] using ej dom b2,lo⟩
def bq (f:aP → aP) (a:aD):=bL fun r=>bit (f r) a
theorem aV (f:aP → aP) (a:aD) (r:aP):bit r (bq f a) = bit (f r) a:=bg _ _
theorem fB (f:aP → aP) (d:Nat) (a b:aD):bq f (bw d a b) = bw d (bq f a) (bq f b):=by
  apply aU;intro r;simp only [aV,bX]
theorem fC (f:aP → aP) (onto:Function.Surjective f):Function.Injective (bq f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aV,aV,hr] at he
  exact he
theorem dn (f:aP → aP):bq f zero = zero ∧ bq f df = df:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aV f zero ⟨j,hj⟩).trans ((aW _).trans (aW ⟨j,hj⟩).symm)
  · exact (aV f df ⟨j,hj⟩).trans ((bk _).trans (bk ⟨j,hj⟩).symm)
theorem eR {u T k S} (h:Live u T k S) (f:aP → aP) (onto:Function.Surjective f) :
    Live u (bq f T) k (S.image (bq f)):=by
  have inj:=fC f onto
  obtain ⟨fz,fo⟩:=dn f
  have pp (v) (p:aB v):aB (bq f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bq f (bw d a b) ∉ (insert a (insert b U)).image (bq f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fB] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gU:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gV:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def i5:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def de:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def co (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (i5 i)) (Nat.land v (gU i) <<< de i)) (Nat.land v (gV i) >>> de i)
def fR (i:Nat) (r:aP):aP :=
  if (gU i).testBit r.val then Fin.ofNat 64 (r.val + de i) else
    if (gV i).testBit r.val then Fin.ofNat 64 (r.val - de i) else r
def ec (i:Nat) (r:aP):Prop :=
  ((i5 i).testBit r.val = true ∧ (fR i r).val = r.val ∧ (decide (de i ≤ r.val) && (gU i).testBit (r.val - de i)) = false ∧ (gV i).testBit (de i + r.val) = false) ∨
  ((i5 i).testBit r.val = false ∧ de i ≤ r.val ∧ (fR i r).val = r.val - de i ∧ (gU i).testBit (r.val - de i) = true ∧ (gV i).testBit (de i + r.val) = false) ∨
  ((i5 i).testBit r.val = false ∧ (fR i r).val = de i + r.val ∧ (decide (de i ≤ r.val) && (gU i).testBit (r.val - de i)) = false ∧ (gV i).testBit (de i + r.val) = true)
theorem cU : ∀ (i:Fin 5) (r:aP),ec i.val r ∧ fR i.val (fR i.val r) = r:=by
  unfold ec;decide +kernel
theorem dG (i:Nat) (hi:i < 5) (v:Nat):W (co i v) = bq (fR i) (W v):=by
  apply aU;intro r;rw [ao,aV,ao]
  have e:(co i v).testBit r.val = (((v.testBit r.val && (i5 i).testBit r.val) ||
      (decide (de i ≤ r.val) && (v.testBit (r.val - de i) && (gU i).testBit (r.val - de i)))) ||
      (v.testBit (de i + r.val) && (gV i).testBit (de i + r.val))):=by
    have s1:((Nat.land v (gU i) <<< de i).testBit r.val) =
        (decide (de i ≤ r.val) && (Nat.land v (gU i)).testBit (r.val - de i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gU i))
    have s2:((Nat.land v (gV i) >>> de i).testBit r.val) =
        (Nat.land v (gV i)).testBit (de i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gV i))
    unfold co;rw [bz,bz,s1,s2,au,au,au]
  rw [e]
  rcases (cU ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fR i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (de i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fR i r).val = r.val - de i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fR i r).val = de i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (de i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bG (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>co i v) v
theorem d6 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bG l a) = W (bG l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (co i a) = W (co i b):=d6 l hl' h
    rw [dG i hi a,dG i hi b] at e
    apply aU;intro r
    have e' := congrArg (bit (fR i r)) e
    rw [aV,aV,(cU ⟨i,hi⟩ r).2] at e'
    exact e'
def fa (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bG l T) T
theorem fw {u T k} (l:List Nat) (hT:fa T l = true) (s:List Nat)
    (h:ae u (W T) k ((s.map (bG l)).map W).toFinset):ae u (W T) k (s.map W).toFinset:=by
  simp only [fa,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ae u (W (bG l T)) k ((s.map (bG l)).map W).toFinset),
      ae u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bG [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ae u (W (co i T)) k ((s.map (co i)).map W).toFinset:=by
        apply ih hl' (co i T) (s.map (co i))
        have e1:(s.map (co i)).map (bG l) = s.map (bG (i :: l)):=by rw [List.map_map];rfl
        have e2:bG l (co i T) = bG (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fR i):=fun r=>⟨fR i r,(cU ⟨i,hi⟩ r).2⟩
      have r2:=eR run (fR i) onto
      rw [← dG i hi T] at r2
      apply hs' k' hk
      have e:((s.map (co i)).map W).toFinset = (s.map W).toFinset.image (bq (fR i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dG i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev kp:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gm:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bD (q:kp):gm :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def i6 (T:Nat) (q:kp):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  eH T q.1 && eH T q.2.2.2.1 && eH T q.2.2.2.2.2 &&
  !(eH T q.2.1) && !(eH T q.2.2.1) && !(eH T q.2.2.2.2.1)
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
theorem dH (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bH (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dH b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dw {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem ef {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [au,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dx {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← ef hv]
  rw [bH,Nat.testBit_two_pow_sub_one]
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
def aR (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aR N m) (Nat.pow 2 N))
theorem da (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aR N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aR,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=da N m x hx
    change x * (1 + aR N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aR N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aR N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aR N m * x * 2 ^ N < 2 ^ N + aR N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aR N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aR N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aR N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem db (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aR N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aR N (m + 1)) = 2 ^ N * Nat.mul x (aR N m) + x:=by
      change x * (1 + aR N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aR N m)]
      rw [Nat.mul_comm (aR N m) x,Nat.mul_comm (x * aR N m) (2 ^ N)]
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
def bo (bV aY:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eI w m then bV else 0) (Nat.mul (bo bV aY w ms) aY)
theorem eX (N w:Nat) : ∀ P:List Nat,
    bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bo,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eX N w ps
    simp only [List.map_cons,bo,List.length_cons,Nat.succ_mul,cd]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eY (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bo,bz,cd]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have gx:i' * N + N + j - N = i' * N + j:=by omega
      rw [gx]
      exact eY N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ap (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif eI w m then 1 else 0) (Nat.mul (ap w ms) 2)
theorem cB (w:Nat) : ∀ Q:List Nat,ap w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ap,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cB w qs
    simp only [List.map_cons,ap,List.length_cons,Nat.pow_succ,cd]
    change ((bif w.testBit q then 1 else 0) ||| (ap w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dv (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ap w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ap,bz,cd]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ap w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (ap w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ap w (qs.map (Nat.pow 2)) * 2 = ap w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (ap w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ap w (qs.map (Nat.pow 2)) * 2 = ap w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dv w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dL {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ae uB (W T) k (l.map W).toFinset:=by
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
      (by rw [ao];exact hpi.2) (by rw [ao];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ao] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ao,ao,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [ao,ao];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dl:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dl fuel mid (xs.take mid)) (dl fuel (Nat.sub n mid) (xs.drop mid))
def bu (l:List α):Index α:=dl 16 l.length l
def cZ:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>km xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cZ l i else cZ r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cN {eJ:Index α} {i:Nat} {x:α} (h:cZ eJ i = some x) :
    x ∈ Index.flatten eJ:=by
  induction eJ generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eC h
    | inr mid =>
      simp only [cZ] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List kp × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List kp:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def el (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ad:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cZ cuts i with
    | some c=>ei u k ad a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match km perms (Nat.div d nl),cZ nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aZ ad a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bG l w) s))
    | _,_=>false
def aK:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aK ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cX (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bR) (aJ:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H ay:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aw) then some hs
  else match hs with
    | h :: hs' => if el u k n0 n1 nl cuts aJ perms nx (H ++ ay) a b z ka kb h then some hs' else none
    | []=>none
def aL (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bR) (aJ:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cO dE aj kz:Nat) (H ay hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aj kz
  match cX u aw k rlen n0 n1 nl cuts aJ perms nx H ay a b z true true (Nat.lor m0 (Nat.lor cO dE)) hs with
  | none=>none
  | some hs1 =>
  match cX u aw k rlen n0 n1 nl cuts aJ perms nx H ay a b z true false (Nat.lor m0 cO) hs1 with
  | none=>none
  | some hs2 =>
  match cX u aw k rlen n0 n1 nl cuts aJ perms nx H ay a b z false true (Nat.lor m0 dE) hs2 with
  | none=>none
  | some hs3 =>
  cX u aw k rlen n0 n1 nl cuts aJ perms nx H ay a b z false false m0 hs3
def bF (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bR) (aJ:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cO b ub vb dE aj:Nat) (H ay hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bx || mem1 z0 s then some hs
      else aL true aw k rlen n0 n1 nl cuts aJ perms nx a b z0 cO dE aj (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H ay hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bx || mem1 z1 s then some hs1
      else aL true aw k rlen n0 n1 nl cuts aJ perms nx a b z1 cO dE aj (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H ay hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bx || mem1 z2 s then some hs2
      else aL true aw k rlen n0 n1 nl cuts aJ perms nx a b z2 cO dE aj (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H ay hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bx || mem1 z3 s then some hs3
    else aL true aw k rlen n0 n1 nl cuts aJ perms nx a b z3 cO dE aj (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H ay hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bx || mem1 z0 s then some hs
      else aL false aw k rlen n0 n1 nl cuts aJ perms nx a b z0 cO dE aj (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H ay hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bx || mem1 z1 s then some hs1
    else aL false aw k rlen n0 n1 nl cuts aJ perms nx a b z1 cO dE aj (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H ay hs1
def fi (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bR) (aJ:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cO:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dE) :: bs,_ :: ay,_ :: sfs,aN,hs =>
    let h8:=match sfs with | x :: _=>x | []=>0
    let aj:=Nat.lor aN h8
    match bF u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO b ub vb dE aj H ay hs with
    | none=>none
    | some hs' => fi u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO (b :: H) bs ay sfs (Nat.lor aN dE) hs'
  | _,_,_,_,hs=>some hs
def fZ (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bR) (aJ:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cO) :: as,_ :: asWs,_ :: sfs,aN,hs =>
    match fi u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO H as asWs sfs aN hs with
    | none=>none
    | some hs' => fZ u aw k rlen n0 n1 nl cuts aJ perms nx s (a :: H) as asWs sfs (Nat.lor aN cO) hs'
  | _,_,_,_,hs=>some hs
def i8 (u:Bool) (bV aY cv aw:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bo bV aY w PM
  let vw:=Nat.mul (ap w QM) cv
  let vw' := bif u then vw else Nat.sub aw vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def h9 (u:Bool) (T:Nat) (k n0 n1 nl bV aY cv aw:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aJ:Index gm)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(iz s && !(mem1 T s)) then none
  else
    let cR:=s.map (i8 u bV aY cv aw PM QM)
    fZ u aw k (s.length - 2) n0 n1 nl cuts aJ perms nx s [] cR s (aK cR) 0 hs
def ck (u:Bool) (T k n0 n1 nl bV aY cv aw:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aJ:Index gm) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match h9 u T k n0 n1 nl bV aY cv aw PM QM cuts aJ perms nx s hs with
    | none=>false
    | some hs' => ck u T k n0 n1 nl bV aY cv aw PM QM cuts aJ perms nx ss hs'
abbrev bd (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gR u R T c) ∧ t.kws.all (i6 T) = true ∧ t.perms.all (fa T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dT (T:Nat) (t:Tabs):Bool :=
  t.kws.all (i6 T) && t.perms.all (fa T) &&
  t.mts.all (fun p=>Nat.blt p 64 && eH T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(eH T n))
theorem bf {u R T t} (hc : ∀ c ∈ t.cuts,gR u R T c) (h:dT T t = true):bd u R T t:=by
  simp only [dT,fE,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fj {u R T t k al o ad a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:bd u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al)
    (hn : ∀ s ∈ al,ae u (W T) k (s.map W).toFinset)
    (ho4:eD u o = true) (nk:(bB ad a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aZ ad a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:el u k t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx ad a b (nb o a b) ja jb i = true) :
    ae u (W T) k (bB ad a b (nb o a b) ja jb).toFinset:=by
  unfold el at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:km t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) al.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cZ nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) al.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dz,hall0⟩:=hi
        have hall : ∀ x ∈ aZ ad a b (nb o a b) ja jb,mem1 (bG l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eC hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fa,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dK]
        apply fw l hsym
        have gx:(((aZ ad a b (nb o a b) ja jb).map (bG l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aZ ad a b (nb o a b) ja jb).map (bG l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bG l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d6 l hlt5 he⟩
          exact hgen _ (ga nk)
        have hcard:(s.map W).toFinset.card ≤ (((aZ ad a b (nb o a b) ja jb).map (bG l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dz]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gx hcard]
        exact hn s (hnx ▸ cN hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cZ ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fV (ht.1 q (hct ▸ cN hg)) ho4 nk hi
def cV (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ah (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dM (u:Bool) (P Q:List Nat):ah u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aI {u P Q m1 m2 l1 l2} (h1:ah u P Q m1 l1) (h2:ah u P Q m2 l2) :
    ah u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bz,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bn {u P Q x} (hx:cV u P Q x):ah u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem ic (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ap w (Q.map (Nat.pow 2))) (aR Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cV u P Q (w,bo (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bo (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bo (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ap w (Q.map (Nat.pow 2))) (aR N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eX N w P
  have hvw:vw < 2 ^ (M * N):=da N M (ap w (Q.map (Nat.pow 2))) (cB w Q)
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
  have etu:=eY N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [db N M (ap w (Q.map (Nat.pow 2))) (cB w Q) i j hi hj,dv w Q j hj]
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
    rw [Bool.cond_false,au,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cD,etu,etv']
    simp only [↓reduceIte]
theorem ea (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cV u P Q x) →
    ah u P Q ((aK ws).headD 0) (ws.map Prod.fst)
  | [],_=>dM u P Q
  | x :: xs,hxs=>by
    have ih:=ea u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bn (hxs x (List.mem_cons_self ..))
    unfold aK
    cases hs:aK xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bz,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aI hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aI hx ih
theorem dN {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ah u P Q kz [z]:=by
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
    ah u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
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
  · rw [au,dx hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cD,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem be (ad:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ad ++ z :: aA ja a (aA jb b [])).map W).toFinset = (bB ad a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bB,aA,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cY {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {al:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H ay hs hs' : List Nat} {extra:List Nat}
    (ht:bd u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al) (hn : ∀ sx ∈ al,ae u (W T0) k (sx.map W).toFinset)
    (ho4:eD u o = true) (nk:(bB (H ++ ay) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aZ (H ++ ay) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ ay).length) (hfit:(H ++ ay).length + (bl ja + bl jb) ≤ k)
    (hmc:ah u t.mts t.xts m ((H ++ ay) ++ extra))
    (hefin:(((H ++ ay) ++ extra).map W).toFinset = (bB (H ++ ay) a b (nb o a b) ja jb).toFinset)
    (hbr:cX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
      H ay a b (nb o a b) ja jb m hs = some hs') :
    ae u (W T0) k (bB (H ++ ay) a b (nb o a b) ja jb).toFinset:=by
  unfold cX at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:el u k t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx (H ++ ay) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fj ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dL ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eg {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {al:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cO dE aj kz:Nat} {H ay hs hs' : List Nat}
    (ht:bd u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al) (hn : ∀ sx ∈ al,ae u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aG u o)
    (hperm:(a :: b :: (H ++ ay)).Perm s)
    (hfit:(H ++ ay).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ah u t.mts t.xts aj (H ++ ay))
    (hka:ah u t.mts t.xts cO [a]) (hkb:ah u t.mts t.xts dE [b])
    (hkz:ah u t.mts t.xts kz [nb o a b])
    (hchk:aL u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
      a b (nb o a b) cO dE aj kz H ay hs = some hs') :
    ae u (W T0) k (bB (H ++ ay) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eD u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eD,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ ay)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bB (H ++ ay) a b z ja jb).Nodup:=by
    have n1:=cG jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aA jb (W b) ((H ++ ay).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aA,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cG ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ ay)).map W:=by
      rcases c9 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c9 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aZ (H ++ ay) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fm hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aL at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ ay).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aw:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=al.length
  set cuts:=ct
  set aJ:=bu (t.kws.map bD)
  set m0:=Nat.lor aj kz
  cases h1:cX u aw k (s.length - 2) n0 n1 nl cuts aJ t.perms nx H ay a b z true true (Nat.lor m0 (Nat.lor cO dE)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cX u aw k (s.length - 2) n0 n1 nl cuts aJ t.perms nx H ay a b z true false (Nat.lor m0 cO) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cX u aw k (s.length - 2) n0 n1 nl cuts aJ t.perms nx H ay a b z false true (Nat.lor m0 dE) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (aI hkR hkz) (be (H ++ ay) a b z false false) hchk
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aI (aI hkR hkz) hkb;rwa [List.append_assoc] at h) (be (H ++ ay) a b z false true) h3
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aI (aI hkR hkz) hka;rwa [List.append_assoc] at h) (be (H ++ ay) a b z true false) h2
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aI (aI hkR hkz) (aI hka hkb);rwa [List.append_assoc] at h) (be (H ++ ay) a b z true true) h1
theorem eZ {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {al:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cO b ub vb dE aj o:Nat} {ja jb:Bool}
    {H ay hs hs_out:List Nat}
    (ht:bd u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al) (hn : ∀ sx ∈ al,ae u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aG u o)
    (hperm:(a :: b :: (H ++ ay)).Perm s) (hfit:(H ++ ay).length + (bl ja + bl jb) ≤ k)
    (ha:cV u t.mts t.xts (a,ua,va,cO)) (hb:cV u t.mts t.xts (b,ub,vb,dE))
    (hkR:ah u t.mts t.xts aj (H ++ ay))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ df)
    (hpk:bF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
      s a ua va cO b ub vb dE aj H ay hs = some hs_out) :
    ae u (W T) k (bB (H ++ ay) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eg ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bn ha) (bn hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bF at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s then some hs
        else aL false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cO dE aj (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H ay hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bh hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dN (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [au,au,bz,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [au,au];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bh hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bx || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dN (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [au,bz,au,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bz,bz];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s then some hs
        else aL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
          a b (Nat.land a b) cO dE aj (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H ay hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bx || mem1 (Nat.lor a b) s then some hs1
          else aL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
            a b (Nat.lor a b) cO dE aj (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H ay hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bx || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cO dE aj (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H ay hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bh hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=em (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [au,au];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bh hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bx || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=em (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bz,bz];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bh hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bx || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=em (u:=true) (z:=nb 2 a b) (@cc ua ub _ ha.1) (@cc va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bH,bH,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cD,au,cD,au]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bh hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bx || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=em (u:=true) (z:=nb 3 a b) (@cc ub ua _ hb.1) (@cc vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bH,bH,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cD,au,cD,au]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fH {u:Bool} {aw k rlen n0 n1 nl:Nat} {cuts:Index bR} {aJ:Index gm}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cO:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aN:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ah u P Q aN H →
    fi u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO H ws wsWs (aK ws) aN hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aj:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      ah u P Q aj (pW ++ bW) ∧
      bF u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO w.1 w.2.1 w.2.2.1 w.2.2.2 aj pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aN hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cV u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=ea u P Q tl htl
      unfold fi at hgo
      cases hst:aK tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aK l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aK;cases aK tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aK (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aK;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ah u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aI hkP hsf_cov
        cases hpk_eq:bF u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aN sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aN sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ah u P Q (Nat.lor aN hd.2.2.2) (hd.1 :: H):=by
              have hc:=aI (bn hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aN = Nat.lor aN hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fi u aw k rlen n0 n1 nl cuts aJ perms nx s a ua va cO (hd.1 :: H) tl tlWs (aK tl) (Nat.lor aN hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aj,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aN hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aj,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gT {u:Bool} {aw k rlen n0 n1 nl:Nat} {cuts:Index bR} {aJ:Index gm}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aN:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ah u P Q aN H →
    fZ u aw k rlen n0 n1 nl cuts aJ perms nx s H ws wsWs (aK ws) aN hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (aj:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ah u P Q aj (pW ++ bW) ∧
        bF u aw k rlen n0 n1 nl cuts aJ perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aj pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (aj:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ah u P Q aj (pW ++ bW) ∧
        bF u aw k rlen n0 n1 nl cuts aJ perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aj pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aN hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cV u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fZ at hgo
      cases hst:aK tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aK l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aK;cases aK tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aK (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aK;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:fi u aw k rlen n0 n1 nl cuts aJ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aN hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fi u aw k rlen n0 n1 nl cuts aJ perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aK tl) aN hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aj,hs',hs_r,hp',hk',hpk'⟩:=fH tl tlWs H aN hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aj,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aj,hs',hs_r,hp',hk',hpk'⟩:=fH tl tlWs H aN hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aj,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ah u P Q (Nat.lor aN hd.2.2.2) (hd.1 :: H):=by
              have hc:=aI (bn hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aN = Nat.lor aN hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fZ u aw k rlen n0 n1 nl cuts aJ perms nx s (hd.1 :: H) tl tlWs (aK tl) (Nat.lor aN hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aN hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aj,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aj,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aj,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aj,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem i0 {u R T E t k al s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bj T R E = true) (ht:bd u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al)
    (hn : ∀ sx ∈ al,ae u (W T) k (sx.map W).toFinset)
    (h:h9 u T k t.cuts.length (t.cuts.length + t.kws.length) al.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bu (t.kws.map bD)) t.perms nx s hs = some hs_out) :
    ae u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold h9 at h
  dsimp only at h
  cases hpre:iz s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fU ha
    have lt:=(go ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ig (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cR:=s.map (i8 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aR t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cR.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cR,cV u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact ic u t.mts t.xts (lt w hw)
    apply fW ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dz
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
    have hgo' : fZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
        s [] cR s (aK cR) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gT cR s [] 0 hs hs_out hfst.symm hwinfo (dM u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aj hs' hs_r o ja jb},
        cV u t.mts t.xts (p1,u1,v1,k1) → cV u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ah u t.mts t.xts aj (pW ++ bW) →
        bF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bD)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aj pW bW hs' = some hs_r →
        aG u o → W (nb o p1 p2) = bw d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ae u (W T) k (bB (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aj hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eZ ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aj,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aj,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dz;unfold aX at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gn d a c) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bB (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aX bB;rw [gn];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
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
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fX hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gn];exact (eL hd _ _).symm) fits
      have e:(aX (s.map W) (W a) (W c) d ka kb).toFinset = (bB (pW ++ bW) c a (nb (dj d) c a) kb ka).toFinset:=by
        unfold aX bB;rw [gn,eL hd];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c8 {u R T E t k al} {ct:Index bR} {nx:Index (List Nat)} (hB:bj T R E = true) (ht:bd u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al)
    (hn : ∀ sx ∈ al,ae u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ck u T k t.cuts.length (t.cuts.length + t.kws.length) al.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bu (t.kws.map bD)) t.perms nx Ws hs = true →
    cp u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ck at hl
    cases h1:h9 u T k t.cuts.length (t.cuts.length + t.kws.length) al.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bu (t.kws.map bD)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact i0 hB ht hct hnx hn h1
      · exact c8 hB ht hct hnx hn ss hs' hl st hst
def gr (t:Tabs) (n0 n1 bV M N aY cv aw:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aY (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cv (aR t.xts.length t.mts.length) &&
  Nat.beq aw (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ee (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N aY cv aw:Nat) (PM QM:List Nat) (cuts:Index bR) (aJ:Index gm):Prop :=
  bj T R E = true ∧ bd u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aY = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cv = aR t.xts.length t.mts.length ∧
  aw = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aJ = bu (t.kws.map bD)
theorem aC {u R T E t n0 n1 bV M N aY cv aw PM QM cuts} (hB:bj T R E = true) (ht:bd u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gr t n0 n1 bV M N aY cv aw PM QM = true) :
    ee u R T E t n0 n1 bV M N aY cv aw PM QM cuts (bu (t.kws.map bD)):=by
  simp only [gr,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dA {u R T E t k al Wpart n0 n1 nl bV M N aY cv aw PM QM cuts aJ} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ee u R T E t n0 n1 bV M N aY cv aw PM QM cuts aJ)
    (hI:cp u T k al) (hnl:nl = al.length) (hnx:(Index.flatten nx) = al)
    (h:ck u T k n0 n1 nl bV aY cv aw PM QM cuts aJ t.perms nx Wpart hs = true) :
    cp u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c8 hB ht ecuts hnx hI Wpart hs h
def ii (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def hX (T:Nat):Nat:=if T.testBit 0 then T ^^^ bx else T
def ak:List aD:=bc [0,1,2,3,4,5]
def ch (r:aP) (i:Fin 6):Bool:=bit r (ak.getD i.val zero)
theorem ib:List.ofFn (fun i:Fin 6=>ak.getD i.val zero) = ak:=rfl
theorem h7 (r:aP):List.ofFn (ch r) = ak.map (bit r):=by rw [← ib,List.map_ofFn];rfl
theorem gQ : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem d9 (r:aP) (i:Fin 6):ch r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (ao r (xN 0)).trans (ed 0 r)
  | ⟨1,_⟩=>exact (ao r (xN 1)).trans (ed 1 r)
  | ⟨2,_⟩=>exact (ao r (xN 2)).trans (ed 2 r)
  | ⟨3,_⟩=>exact (ao r (xN 3)).trans (ed 3 r)
  | ⟨4,_⟩=>exact (ao r (xN 4)).trans (ed 4 r)
  | ⟨5,_⟩=>exact (ao r (xN 5)).trans (ed 5 r)
theorem gk (r:aP):PEqualNP.MetaComplexity.tableIndex (ch r) = r.val:=by
  have he:ch r = fun i:Fin 6=>r.val.testBit i.val:=funext (d9 r)
  rw [he];exact gQ r
theorem fc (T:Nat) : ∀ r:aP,bit r (W T) = ii T (ch r):=by
  intro r;rw [ao];simp only [ii,gk]
theorem fS (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aP) :
    bit r ((bN C.gates ak).getD i zero) = (C.wires (List.ofFn (ch r))).getD i false:=by
  rw [← gp,ek _ _ _ (fun g hg=>(h g hg).1),h7];rfl
def fQ (b0 b1 b2 b3 b4 b5:Bool):aP :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eG (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ch (fQ b0 b1 b2 b3 b4 b5) i =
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
theorem e8 (x:Fin 6 → Bool) :
    ch (fQ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eG]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fd {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates ak).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ii T x:=by
  have heq' : (bN C.gates ak).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← e8 x]
  change (C.wires (List.ofFn (ch (fQ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fS C h C.output (fQ (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fc]
theorem gN {T_raw:Nat} {E} (hB:bj (if T_raw.testBit 0 then T_raw ^^^ bx else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aQ g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ii T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aQ g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bx else T_raw)) k ak.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bx else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates ak).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aP:=⟨j,hj⟩
    exact (fS C legal C.output r).trans ((computes (ch r)).trans (fc T_raw r).symm)
  have hnorm:cw u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(ao 0 T_raw).trans hb0
      rw [ht,fv hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bx:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(ao 0 T_raw).trans hb0
      rw [ht];unfold cw;simp only [hbw,Bool.true_and,ite_true]
      apply aU;intro r;rw [cq,ao,ao]
      have hfr:bx.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c6 (u:=u) (bN C.gates ak) C.output
  unfold cK at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gS (u:=u) C.gates ak legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ak at sub
  rw [fN b.2.2.2.1] at sub
  have eq:S = ak.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dd run ak a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gu {u:Bool} {T L:Nat} {E} (hB:bj T [0,1,2,3,4,5] E = true) (low:fT u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ak.toFinset:=by
  intro k small run
  have nd:ak.Nodup:=(bP hB).2.2.1
  have steps:=eQ run ak nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dq (bS (bP hB).2.2.2.2.2) steps (ak.map ab) Reach.start (fun _ h=>Or.inl h)
  have cW:=low q O built hit
  omega
theorem fY (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bA (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact fY g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cm (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aQ g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aQ,h,Bool.true_eq_false] at this
private lemma dy (gs:List Gate) (h:gs.countP aQ = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aQ g = true ∧
      (∀ x ∈ pre,aQ x = false) ∧ (∀ x ∈ post,aQ x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aQ g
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
      have hz0:gs.countP aQ = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aQ x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cI (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cH (p q:Nat) (hle:p &&& q = p) :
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
private lemma dO {wa wb:List Bool} {va vb:Bool} (dz:wa.length = wb.length)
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
private lemma cg (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
    gs.countP aQ + gs.countP (fun q => !aQ q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aQ g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def ix (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dp {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (hX T) Tp = true)
    (hnm:ix T p0 p1 p2 p3 = true)
    (hB:bj Tp [0,1,2,3,4,5] E = true)
    (hf:fT true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ii T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bx else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bj (if T.testBit 0 then T ^^^ bx else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [ix,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aQ:=by
    by_contra hlt2
    have hle1:C.gates.countP aQ ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold ii;have:=gQ ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aQ) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aQ g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bA C.gates (cm C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cH p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aQ = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dy C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aQ,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bA pre (cm pre lgpre hpre) (x p0) (x p1) rfl (cH p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bA pre (cm pre lgpre hpre) (x p1) (x p2) rfl (cH p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bA pre (cm pre lgpre hpre) (x p2) (x p3) rfl (cH p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cI,cI];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cI,cI];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=cg g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=cg g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dO l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bA post (cm post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cg g hgop hpre01 hv1
        have hstep01:=dO l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bA post (cm post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eh C.gates
  have lt:C.gates.countP (fun q => !aQ q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gN hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gu hB hf k (by omega) (hTpEq ▸ run)
def dJ (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dJ base n (Nat.div w base)
def f0 (base kn:Nat) (ko:List Nat):List Nat :=
  ko.flatMap (dJ base kn)
def en (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cA (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else eH (xN (Nat.sub (Nat.div c 2) 1)) r ^^ eH c 0
def eo (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cA (en m i) r then Nat.pow 2 i else 0)) 0) 64

def dt (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=en m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>eH (xN i) (eo m r) == cA c r)) &&
  (List.range 64).all (fun r=>let q:=eo m r;eH d q && ((eH T q ^^ fl) == eH G r))
theorem bE {R T R' E' G d k vs m fl} (b:bj G R' E' = true) (lo:fT true R' G k)
    (h:dt R T R' G d vs m fl = true):cE true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dt,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fE] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aP → aP:=fun r=>⟨eo m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aP):bit (f r) (W d) = true:=(ao _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bc R,D true ((bc R').map ab) (X f (ab a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=en m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cA c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [ao]
      exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bc R').map ab) (ab (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:X f (ab (W (xN i))) = fun r=>bit r (W (xN j)) ^^ eH c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ eH c 0)
        rw [ao,ao]
        exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_false,j,fE])
      rw [e]
      cases hp:eH c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bv rfl av
  have e:X f (ab (W T)) = if fl then eK (ab (W G)) else ab (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [ao]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (ao _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eo m r.val) = !(bit r (W G))
      rw [ao,← hr,Bool.not_not]
  refine ⟨⟨f,bc R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bS bp.2.2.2.2.2
    · intro hc
      apply bS bp.2.2.2.2.2
      rw [← cj (ab (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change D true O (eK (ab (W G))) at ha
      have hh:=bv rfl ha
      rw [cj] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=f0 b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bu ((U b n ws).take len)
def fh (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ad:=Nat.div w base
    let gates:=(dJ 256 count ad).map fh
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ad (Nat.pow 256 count))
def dU (dict:Index Nat) (cW:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cW then dU dict cW xs ((cZ dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dU dict cW xs ((row.take (Nat.sub x cW)).reverse)
def F (dict:Index Nat) (cW:Nat) (ws:List Nat):List (List Nat) :=
  dU dict cW ws []
abbrev L:=cp true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=ff true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=dV hd he
theorem S {T R E t n0 n1 bV M N aY cv aw PM QM cuts aJ k iZ nl} {nx:Index (List Nat)}
    (hc:ee true R T E t n0 n1 bV M N aY cv aw PM QM cuts aJ)
    (hp:L T k iZ) (hn:nl = iZ.length) (hx:Index.flatten nx = iZ)
    (d:List (List Nat)) (hs:List Nat)
    (h:ck true T k n0 n1 nl bV aY cv aw PM QM cuts aJ t.perms nx d hs = true) :
    L T (k + 1) d :=
  dA hs hc hp hn hx h
abbrev ce:=BinaryTree (Option Nat)
abbrev V (value:Nat):ce := .node (some value) .nil .nil
abbrev J (left right:ce):ce := .node none left right
def dh:Nat → Nat → List Nat → List ce → ce
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ad:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dh fuel ad more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dh fuel ad xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):ce :=
  dh len shape (U b n ws) []
def dR:ce → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dR l (Nat.div w 2) else dR r (Nat.div w 2)
def dm (eJ:ce) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ad):=dR eJ w
      if Nat.beq v escape then Nat.mod ad b :: dm eJ escape b fuel (Nat.div ad b)
      else v :: dm eJ escape b fuel ad
def Y (eJ:ce) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dm eJ escape b 512)
abbrev af R T (ss:List aF) := ∀ s ∈ ss,cE true R T s
theorem dD {R T}:af R T []:=fun _ h=>by cases h
theorem bI {R T s ss} (h:cE true R T s) (hs:af R T ss) :
    af R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bj T R E = true
abbrev Lo R T k:=fT true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ee true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aR n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aE (z:List aF):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bC true z))
  | .node (.inr k) l r=>Index.branch k (aE z l) (aE z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ai (z b):Index.flatten (aE z b) = (Index.flatten b).map (bC true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aE,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 180 18446744073709551616 32 [0xf0f00000f0f00000f0c0f0c0f0c0f0c0f0affaa0f0affaa0f0a0f0a0f0a0f0a0f000f000f000f000e0eeeee0e0eeeee0e0e0e0e0e0e0e0e0a0a0a0a0a0a0a0a00ff00f000ff00f000ff00aa00ff00aa00ff000000ff000000fe00fe00fe00fe00fa00fa00fa00fa00fa00aa00fa00aa00f000f000f000f000ee00fe00ee00fe00ee00ee00ee00ee00bb00aa00bb00aa00ba00ba00ba00ba00af00aa00af00aa00aa00fa00aa00fa00550000005500000033ffcc0033ffcc003300300033003000330022003300220033000000330000003200320032003200300030003000300000ffaa0000ffaa0000fefe0000fefe0000f0f00000f0f00000eeee0000eeee,0x333330303333303033332222333322223333000033330000333033303330333033303300333033003322332233223322331133003311330033103310331033103303330033033300330033303300333033003300330033003232323232323232323222223232222230ff303030ff30303033303030333030303030303030303023232222232322222233222222332222223222322232223222223232222232321f1f00001f1f00001e1e1e1e1e1e1e1e1111eeee1111eeee111111001111110011111010111110101111000011110000111011101110111010101010101010100f3f00000f3f00000f3c0f3c0f3c0f3c0f0f0f0a0f0f0f0a0f0f0f000f0f0f00,0xccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0bbbbbbaabbbbbbaabbbbbababbbbbababbbbaaaabbbbaaaabbbabbbabbbabbbababababababababaafafafaaafafafaaafafaf00afafaf00afafaaaaafafaaaaafaf8c8cafaf8c8caf8caf8caf8caf8caaffaafaaaffaafaaaffaaeeaaffaaeeaaffaaaaaaffaaaaaafeaafeaafeaafeaafaaafaaafaaafaaaaafafaaaaafafaaaaaaaaaaaaaaaaaaaa0fff0aaa0fff0aa88ffccaa88ffcca8a8fcfca8a8fcfc8888888888888888737350507373505055555500555555005555505055555050555500005555000055505550555055505050505050505050444444444444444433f300f033f300f03333330033333300,0xf0f0f0f0f0f0f0f0f0f0f0a0f0f0f0a0f0f0f000f0f0f000f0f01010f0f01010f0f00000f0f00000f0a0ffaaf0a0ffaaf0a0f0a0f0a0f0a0f000f0f0f000f0f0efefeeeeefefeeeeeeffeeeeeeffeeeeeefeeefeeefeeefeeeeefefeeeeefefeeeeeeeeeeeeeeeeeeeeeee00eeeeee00eeeee0e0eeeee0e0eeee0e0eeeee0e0eeeee0000eeee0000eee0eee0eee0eee0ee0eee0eee0eee0eee00eeeeee00eeeee0e0eeeee0e0eeeee0e0e0e0e0e0e0e0ddddccccddddccccddccddccddccddccdcdcdcdcdcdcdcdccfcfcfcccfcfcfcccfcfcccccfcfccccccffccccccffccccccfcccfcccfcccfcccddccccccddccccccccfcfcccccfcfccccccccccccccccc,0xffaafffaffaafffaffaaffaaffaaffaaffaaf0a0ffaaf0a0ffaacc88ffaacc88ffaa0f0affaa0f0affaa0000ffaa0000ff33ff30ff33ff30ff33ff22ff33ff22ff33ff00ff33ff00ff32ff32ff32ff32ff30ff30ff30ff30ff11ff00ff11ff00ff0fff00ff0fff00ff0faa0aff0faa0aff00fff0ff00fff0ff00ff00ff00ff00fefefefefefefefefefeeeeefefeeeeefefe0000fefe0000fcfcfcfcfcfcfcfcfcfcccccfcfcccccfafafafafafafafafafafaaafafafaaafafafa00fafafa00fafac8c8fafac8c8fafaaaaafafaaaaafac8fac8fac8fac8faaafafafaaafafafa00fafafa00fafaf8f8f8f8f8f8f8f8f0fff0f0f0fff0f0f0f0fefef0f0fefe,0xffffffff00000000ffffffaaffffffaaffffff00ffffff00fffff0f0fffff0f0fffff0a0fffff0a0ffffeeeeffffeeeeffffe0e0ffffe0e0ffffccccffffccccffffaaaaffffaaaaffff0000ffff0000fffafffafffafffafffaffaafffaffaafff0fff0fff0fff0fff0ff00fff0ff00fff0aaa0fff0aaa0ffeeffeeffeeffeeffccffccffccffccffbbffaaffbbffaaffbaffbaffbaffbaffafffaaffafffaa]
def ep:=0x7676767676767676
def gy:List Nat:=[0,1,2]
def jc:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem gW:Bp ep gy jc:=by decide +kernel
def iA:List aF:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gX:af gy ep iA :=
  dD
def i9:=(BC [])
def kq:=aE iA i9
def je:Tabs:=((Index.flatten i9).map (bC true iA),[],[[],[0]],[1,2,4,5,6],[0,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:bd true gy ep je :=
  bf (aT gX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf gy ep jc je 0 5 3 kq:=aC gW jf (ai _ _) (by decide +kernel)
def kW:ce:=K 15 0x7914 256 512 [0x8a7f67304d60c4b4]
def gY:=F Wd 180 ((U 128 73 [0x33cd]).take 2)
def ks:=(B gY)
def gZ:=F Wd 180 (Y kW 196 256 [0xfc893])
def kt:=(B gZ)
def jg:=F Wd 180 ((U 128 73 [0x1ff04d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:Lo gy ep 4:=by
  have f1:=S fp (nx:=B []) (nl:=0) (Z ep 0) rfl rfl
  have q1:L ep 1 gY:=(f1 gY (U 2 512 []) (by decide +kernel))
  have e1:1 = gY.length:=by decide +kernel
  have f2:=S fp (nx:=ks) q1 e1 rfl
  have q2:L ep 2 gZ:=(f2 gZ (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gZ.length:=by decide +kernel
  have f3:=S fp (nx:=kt) q2 e2 rfl
  have q3:L ep 3 jg:=(f3 jg (U 4 256 [0x39]) (by decide +kernel))
  exact aM gW q3 (by decide +kernel)
def fq:=0xcacacacacacacaca
def gG:List Nat:=[0,1,2]
def js:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem gF:Bp fq gG js:=by decide +kernel
def iF:List aF:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g1:af gG fq iF :=
  dD
def jr:=(BC [])
def kv:=aE iF jr
def jt:Tabs:=((Index.flatten jr).map (bC true iF),[],[],[1,3,6,7],[0,2,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:bd true gG fq jt :=
  bf (aT g1 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iG:Cf gG fq js jt 0 4 4 kv:=aC gF ju (ai _ _) (by decide +kernel)
def jv:=F Wd 180 ((U 128 73 [0x1ff04d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iE:Lo gG fq 3:=by
  have f2:=S iG (nx:=B []) (nl:=0) (Z fq 1) rfl rfl
  have q2:L fq 2 jv:=(f2 jv (U 2 512 []) (by decide +kernel))
  exact aM gF q2 (by decide +kernel)
def eA:=0x4a4a4a4a4a4a4a4a
def gH:List Nat:=[0,1,2]
def jx:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5)]
theorem g2:Bp eA gH jx:=by decide +kernel
def iH:List aF:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g3:af gH eA iH :=
  dD
def jw:=(BC [])
def kx:=aE iH jw
def jz:Tabs:=((Index.flatten jw).map (bC true iH),[],[[]],[1,3,6],[0,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:bd true gH eA jz :=
  bf (aT g3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fr:Cf gH eA jx jz 0 3 5 kx:=aC g2 jA (ai _ _) (by decide +kernel)
def kV:ce:=K 23 0x7c9868 256 512 [0x6a605e594230c47fb4b5734d]
def g4:=F Wd 180 (Y kV 196 256 [0x29f7c])
def ky:=(B g4)
def g5:=F Wd 180 (Y kV 196 256 [0xa54dcc9bc8b])
def kA:=(B g5)
def jB:=F Wd 180 ((U 128 73 [0x1ff04d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jy:Lo gH eA 4:=by
  have f1:=S fr (nx:=B []) (nl:=0) (Z eA 0) rfl rfl
  have q1:L eA 1 g4:=(f1 g4 (U 2 512 []) (by decide +kernel))
  have e1:2 = g4.length:=by decide +kernel
  have f2:=S fr (nx:=ky) q1 e1 rfl
  have q2:L eA 2 g5:=(f2 g5 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = g5.length:=by decide +kernel
  have f3:=S fr (nx:=kA) q2 e2 rfl
  have q3:L eA 3 jB:=(f3 jB (U 4 256 [0x27]) (by decide +kernel))
  exact aM g2 q3 (by decide +kernel)
def dY:=0x4c4a4c4a4c4a4c4a
def gd:List Nat:=[0,1,2,3]
def jD:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,1,9)]
theorem g6:Bp dY gd jD:=by decide +kernel
def jI:List aF:=[(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,1,2],false)]
def iI:List aF:=jI
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:af gd dY iI :=
  (show af gd dY jI from bI (bE (m:=0x6412) gW jd (by decide +kernel)) (bI (bE (m:=0x6042) gF iE (by decide +kernel)) (bI (bE (m:=0x642) g2 jy (by decide +kernel)) (dD))))
def jC:=(BC (JC 32 5 0x104011c28a1))
def kB:=aE iI jC
def jF:Tabs:=((Index.flatten jC).map (bC true iI),[],[[]],[1,3,6,10,11,14],[0,2,4,5,7,8,9,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jG:bd true gd dY jF :=
  bf (aT g7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fs:Cf gd dY jD jF 5 6 10 kB:=aC g6 jG (ai _ _) (by decide +kernel)
def kC:ce:=K 21 0x1f2498 256 512 [0xc4b78a5fb4187f60a7904d]
def g8:=F Wd 180 (Y kC 196 256 [0x3a9cbc43])
def kD:=(B g8)
def g9:=F Wd 180 (Y kC 196 256 [0xe7abd25aa43])
def kE:=(B g9)
def jH:=F Wd 180 (Y kC 196 256 [0xaa4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jE:Lo gd dY 6:=by
  have f3:=S fs (nx:=B []) (nl:=0) (Z dY 2) rfl rfl
  have q3:L dY 3 g8:=(f3 g8 (U 2 512 []) (by decide +kernel))
  have e3:2 = g8.length:=by decide +kernel
  have f4:=S fs (nx:=kD) q3 e3 rfl
  have q4:L dY 4 g9:=(f4 g9 (U 8 170 [0x423015d]) (by decide +kernel))
  have e4:3 = g9.length:=by decide +kernel
  have f5:=S fs (nx:=kE) q4 e4 rfl
  have q5:L dY 5 jH:=(f5 jH (U 8 170 [0x249e4492492924773492]) (by decide +kernel))
  exact aM g6 q5 (by decide +kernel)
def ft:=0x8e8e8e8e8e8e8e8e
def gI:List Nat:=[0,1,2]
def jK:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem hA:Bp ft gI jK:=by decide +kernel
def iJ:List aF:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hD:af gI ft iJ :=
  dD
def jJ:=(BC [])
def kF:=aE iJ jJ
def jM:Tabs:=((Index.flatten jJ).map (bC true iJ),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:bd true gI ft jM :=
  bf (aT hD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:Cf gI ft jK jM 0 4 4 kF:=aC hA jN (ai _ _) (by decide +kernel)
def jO:=F Wd 180 ((U 128 73 [0x1ff04d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jL:Lo gI ft 4:=by
  have f3:=S iK (nx:=B []) (nl:=0) (Z ft 2) rfl rfl
  have q3:L ft 3 jO:=(f3 jO (U 2 512 []) (by decide +kernel))
  exact aM hA q3 (by decide +kernel)
def eU:=0x80e080e080e080e
def ge:List Nat:=[0,1,2,3]
def jQ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem iL:Bp eU ge jQ:=by decide +kernel
def jU:List aF:=[(0xf0f,4,[0,1,3],false)]
def iM:List aF:=jU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hF:af ge eU iM :=
  (show af ge eU jU from bI (bE (m:=0x6042) hA jL (by decide +kernel)) (dD))
def jP:=(BC (JC 16 1 0x0))
def kH:=aE iM jP
def jR:Tabs:=((Index.flatten jP).map (bC true iM),[],[],[1,2,3,11],[0,4,5,6,7,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:bd true ge eU jR :=
  bf (aT hF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:Cf ge eU jQ jR 1 4 12 kH:=aC iL jS (ai _ _) (by decide +kernel)
def kX:ce:=K 9 0x1c4 256 512 [0x604dc4907f]
def jT:=F Wd 180 (Y kX 196 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Lo ge eU 5:=by
  have f4:=S iN (nx:=B []) (nl:=0) (Z eU 3) rfl rfl
  have q4:L eU 4 jT:=(f4 jT (U 2 512 [0x0]) (by decide +kernel))
  exact aM iL q4 (by decide +kernel)
def eV:=0x1f1e1f1e1f1e1f1e
def gf:List Nat:=[0,1,2,3]
def jW:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem iO:Bp eV gf jW:=by decide +kernel
def j0:List aF:=[(0x5555,4,[1,2,3],false)]
def iP:List aF:=j0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hG:af gf eV iP :=
  (show af gf eV j0 from bI (bE (m:=0x6420) gW jd (by decide +kernel)) (dD))
def jV:=(BC (JC 16 5 0x4714514314110))
def kJ:=aE iP jV
def jX:Tabs:=((Index.flatten jV).map (bC true iP),[],[],[1,2,3,4,8,9,10,11,12],[0,5,6,7,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:bd true gf eV jX :=
  bf (aT hG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:Cf gf eV jW jX 5 9 7 kJ:=aC iO jY (ai _ _) (by decide +kernel)
def kY:ce:=K 9 0x1c4 256 512 [0x604dc4907f]
def jZ:=F Wd 180 (Y kY 196 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:Lo gf eV 5:=by
  have f4:=S iQ (nx:=B []) (nl:=0) (Z eV 3) rfl rfl
  have q4:L eV 4 jZ:=(f4 jZ (U 8 170 [0x11a200000]) (by decide +kernel))
  exact aM iO q4 (by decide +kernel)
def dP:=0xf8eef8eef8eef8ee
def gg:List Nat:=[0,1,2,3]
def j2:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
theorem iR:Bp dP gg j2:=by decide +kernel
def j6:List aF:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def iS:List aF:=j6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:af gg dP iS :=
  (show af gg dP j6 from bI (bE (m:=0x6420) gF iE (by decide +kernel)) (bI (bE (m:=0x6402) gF iE (by decide +kernel)) (bI (bE (m:=0x6042) hA jL (by decide +kernel)) (dD))))
def j1:=(BC (JC 32 3 0x2010))
def kL:=aE iS j1
def j3:Tabs:=((Index.flatten j1).map (bC true iS),[],[[],[0]],[1,2,3,5,6,7,11,12,13,14,15],[0,4,8,9,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j4:bd true gg dP j3 :=
  bf (aT hH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eB:Cf gg dP j2 j3 3 11 5 kL:=aC iR j4 (ai _ _) (by decide +kernel)
def kM:ce:=K 27 0x7c2c6c8 256 512 [0x9e68b4906035c41b7fb6b5731c4d]
def kZ:ce:=K 7 0x68 4 2048 [0x1b]
def hJ:=F Wd 180 ((U 128 73 [0x1a269b]).take 3)
def kN:=(B hJ)
def hK:=F Wd 180 (Y kM 196 256 [0xbcf1dd04ffa2a991])
def kO:=(B hK)
def hL:=F Wd 180 (Y kM 196 256 [0x1fbda7a5477a997741])
def kP:=(B hL)
def j5:=F Wd 180 (Y kM 196 256 [0xbd4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Lo gg dP 6:=by
  have f2:=S eB (nx:=B []) (nl:=0) (Z dP 1) rfl rfl
  have q2:L dP 2 hJ:=(f2 hJ (U 2 512 []) (by decide +kernel))
  have e2:1 = hJ.length:=by decide +kernel
  have f3:=S eB (nx:=kN) q2 e2 rfl
  have q3:L dP 3 hK:=(f3 hK (U 8 170 [0x1c]) (by decide +kernel))
  have e3:4 = hK.length:=by decide +kernel
  have f4:=S eB (nx:=kO) q3 e3 rfl
  have q4:L dP 4 hL:=(f4 hL (U 16 128 [0x504131a387400]) (by decide +kernel))
  have e4:4 = hL.length:=by decide +kernel
  have f5:=S eB (nx:=kP) q4 e4 rfl
  have q5:L dP 5 j5:=(f5 j5 (Y kZ 3 16 [0x26ffd0687fe1597fcd55]) (by decide +kernel))
  exact aM iR q5 (by decide +kernel)
def eW:=0x10ee10ee10ee10ee
def gh:List Nat:=[0,1,2,3]
def j8:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9)]
theorem iT:Bp eW gh j8:=by decide +kernel
def kg:List aF:=[(0x5555,4,[1,2,3],false)]
def iU:List aF:=kg
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hO:af gh eW iU :=
  (show af gh eW kg from bI (bE (m:=0x6420) g2 jy (by decide +kernel)) (dD))
def j7:=(BC (JC 16 5 0x4714412312110))
def kR:=aE iU j7
def j9:Tabs:=((Index.flatten j7).map (bC true iU),[],[],[1,2,3,5,6,7,12],[0,4,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kc:bd true gh eW j9 :=
  bf (aT hO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:Cf gh eW j8 j9 5 7 9 kR:=aC iT kc (ai _ _) (by decide +kernel)
def k0:ce:=K 9 0x1c4 256 512 [0x604dc4907f]
def kf:=F Wd 180 (Y k0 196 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:Lo gh eW 5:=by
  have f4:=S iV (nx:=B []) (nl:=0) (Z eW 3) rfl rfl
  have q4:L eW 4 kf:=(f4 kf (U 8 170 [0x11a200000]) (by decide +kernel))
  exact aM iT q4 (by decide +kernel)
def fu:=0x10f810f810f810f8
def gJ:List Nat:=[0,1,2,3]
def ki:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem iW:Bp fu gJ ki:=by decide +kernel
def iX:List aF:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:af gJ fu iX :=
  dD
def kh:=(BC [])
def kT:=aE iX kh
def kj:Tabs:=((Index.flatten kh).map (bC true iX),[],[],[3,4,5,6,7,12],[0,1,2,8,9,10,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kk:bd true gJ fu kj :=
  bf (aT hR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iY:Cf gJ fu ki kj 0 6 10 kT:=aC iW kk (ai _ _) (by decide +kernel)
def k3:ce:=K 9 0x1c4 256 512 [0x604dc4907f]
def kl:=F Wd 180 (Y k3 196 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:Lo gJ fu 5:=by
  have f4:=S iY (nx:=B []) (nl:=0) (Z fu 3) rfl rfl
  have q4:L fu 4 kl:=(f4 kl (U 2 512 []) (by decide +kernel))
  exact aM iW q4 (by decide +kernel)
def bZ:=0x10f810ee10f810ee
def d4:List Nat:=[0,1,2,3,4]
def ik:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,1,17)]
theorem gz:Bp bZ d4 ik:=by decide +kernel
def iq:List aF:=[(0x55555555,6,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,5,[0,1,2,3],false),(0xffff0000,5,[0,1,2,3],false)]
def gA:List aF:=iq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:af d4 bZ gA :=
  (show af d4 bZ iq from bI (bE (m:=0x86420) g6 jE (by decide +kernel)) (bI (bE (m:=0x86402) g6 jE (by decide +kernel)) (bI (bE (m:=0x86042) iL kG (by decide +kernel)) (bI (bE (m:=0x86142) iO kI (by decide +kernel)) (bI (bE (m:=0x80642) iR kK (by decide +kernel)) (bI (bE (m:=0x8642) iT kQ (by decide +kernel)) (bI (bE (m:=0x18642) iW kS (by decide +kernel)) (dD))))))))
def ij:=(IC 64 (IC 32 (IC 16 (BC (JC 16 16 0x44163162161160143142141140123122121120106b1691)) (BC (JC 64 16 0x8562088692165842021a8168059c1660594164051c14605141))) (IC 16 (BC (JC 64 16 0xa10c921263c8428c210a2c8422326388028d200a258c24544861216b69a485a8b2128859da)) (BC (JC 64 16 0x8d430a350026926099c281670a190028540098498662098c96ba5a508a4225a508240690b0)))) (IC 32 (IC 16 (BC (JC 64 16 0x2225ad16b65ac98e400a09ac28e430a05ac26b85a596945a5ac2876909a29688611a42)) (BC (JC 64 16 0x8e440a15ada85688911a428d4409a509269460a259c242450a167650616566051c247a5069))) (IC 16 (BC (JC 64 16 0x22848e14126391ca8d47099c96426259ca87692994944851c9414518945251e1)) (IC 16 (BC (JC 64 16 0x6485a8966259e18167898a1616b888a9622585961859616385161438605aca)) (BC (JC 64 11 0x1a1ae26b6889a5aca6b6929ada4284692a059ca6985aa18168899dae2))))))
def ji:=aE gA ij
def il:Tabs:=((Index.flatten ij).map (bC true gA),[],[[],[0]],[1,2,3,5,6,7,12,19,20,21,22,23,28],[0,4,8,9,10,11,13,14,15,16,17,18,24,27,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:bd true d4 bZ il :=
  bf (aT gB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cu:Cf d4 bZ ik il 139 13 16 ji:=aC gz iB (ai _ _) (by decide +kernel)
def eT:ce:=K 129 0x1e7c0bf9264e306d9c9925f9326478968 256 512 [0x604db0408ab9b5c490462b281293868059341f15117d0f94acb1b4aab6a38c8f89836a645b565173b87f4f3f3e2617161300a7977b20b7a46cab3d309e475d4aba]
def iC:ce:=K 279 0x7fb932724d23d34875ac88dd5c9929fc993931c993c9939327c4c9c3d2991fe490f460 256 512 [0x1d806f5d58423b312770170f0c6d624d387d61161c135125088868690b3d19410e0a057f7b7a786647001b024e150777747372716e6c6b462d10655a57564f4b3c3a3936342e29238a89878684817e79645f5e5c5b59524a493e3733322c2b2822200d6353483f2a211f18125085607c75116a558382241e2f4435260314040667011a4376094540544c308b]
def fJ:=F Wd 180 ((U 256 64 [0xb1826c]).take 3)
def jj:=(B fJ)
def fK:=F Wd 180 ((U 256 64 [0x9480604db4b17f6c49b47f4740b54d40200f]).take 18)
def jk:=(B fK)
def fL:=F Wd 180 (Y eT 196 256 [0x175d922b31bbdaec9e82efbdf2302b13df702b02bccf75c0a64bd6959f75a7dc84e05310959f73e474f7103148b2cfbad22d1ded69f718cc8d9ee1262999ee38,0xd552fc0a69535565c8f498e1ee3ac92598eb24401b2580f63773275d92c05d92fe680d552d5e57bbf23afb9518d9ee5263773ee781d7dc88c6b2bf57e81abe8a,0x1d551e57ac29c90e])
def jl:=(B fL)
def es:=F Wd 180 (Y eT 196 256 [0x11270b7844264bdd7a7bb67323acf70e31d67b8698eb3dc30c759ee1663acf70831d67b8398eb3dc14c75f71e30431b3dc28c0cc6c97b8118d927a0bb3dcf038,0x175d9eef85d9ef785d9ef395d9ee646bb3dcc4d75d8933dc82ecf72e3ec8e92f71431d64bd691274f75ebee42703acf73e475552d6589eebd7de72d91daa4b49,0x2db0bee40723acf71d31d05f4331c31d67b8d18ebee486326367bd0dc0d9ef41767b8e570355496aaa98ad25d8ac218ad2a22c7634264916387eacf5ceacf4e3,0x1d65fa4df58375d159eef6bbef4169bee406075f5cbaecf77b5d9ef785ed5509])
def et:=F Wd 180 (Y eT 196 256 [0x3ad79a84d77fad7e14ebd7dd10c80eb3dcbcc759ee5c63acf72d31d67b9618d92f77e452deb3def91d67b9398eb3dc94c7559ee4663a0bee426356509b2f718,0x5767be02ecf7fe680eb3dcecc74164963385bc2c73a31d67b9c98eb3dce0c759ee6e63acf7363119c2daacd26c46b31ef391d67b9998eb3dcc8c76aaef5ac693,0x3f6d8cd1581388b315e0a5eb3d40d7aaaffc38eb3dd30c759ee9663acf7200eb3dd20c759ee826296f59275d9ef80f63b559ad649df03a0a8d5dc92d2dfdd927,0x14d9eb06b4b7acf5735a5b19b3e14bd67aa9af59ea86bd67a99af59ea46b])
def ew:=F Wd 180 (Y eT 196 256 [0x6aca357c39692deb1c8f5ac713d6b1c0f55c76379eb58dc7ad6369eb58e1ad6359eb5e512bd696f59f405eb3d70d696feecf452f59eb46bdaacd6d8a84d9eb97,0x1aca425bd620d1ac39a134f28d614d1ad2a6b415f8f49aed09aca59d26bb98d6b1e8f5aa4ebc9eb58ee7ad63b1eb58ea7ad63a1eb5dca326455a745634e212de,0xe953aef5aaa3ceb5418b5298b5118b5098b5018b4f98abce0169d3169c3169b31591cd18b4c98b4c18bedb60b02d2c62617916923a8d638d09])
def ex:=F Wd 180 (Y eT 196 256 [0x1daabb921cb1509aa91ac59cd6aaa624bd554894bdaac6535eaaa629633acd6b24c66bd058c46bd64984d7a98ebbf7])
def im:=((es ++ et) ++ (ew ++ ex))
def jm:=(I 128 (I 64 (B es) (B et)) (I 64 (B ew) (B ex)))
def ey:=F Wd 180 (Y eT 196 256 [0x6c97eacf053af00b3dc8764759ef381d5da186b11ac97baf59ef41b23ac46b25ef991daacf70631daacf70431d059ee0663a0b11ac97baecf7ec8098eb25ee38,0x514c80eb25ee781d64bdc90c522d509b3dc6052db06f41623592f75ebee40723a0b3dc70c7592f71931d67bee0759eeb8148bedb6145805762b0271163c1a300,0x1d67a71b8a5bd67bbd8eb3ddf03acf7bc0eb25a4b7f6db06f6c37a0a2d5dcf7a03acf73c31cde82cf73a31d67bce476ab35b62a357684b6900c337a0b3dd7acf7])
def ez:=F Wd 180 (Y eT 196 256 [0xbb46a799a48b5426c59d6aed096f4164c6b4163c9e92da407d80ae3cded86f78516bca88d64c4b5ac9379eb592257af59e8a5eb3d72bd67c297acf052f59ff87,0x1daaa355524b61b605a98c5bc0564603ec00ce6f549b7bc20168268c59605a54c5af22d2275096d2006737b55])
def io:=(ey ++ ez)
def jn:=(I 64 (B ey) (B ez))
def fM:=F Wd 180 (Y eT 196 256 [0x29125bfb6d8616d81682a357735ac98d6b25ee3acf7a03acf7203acf71c8e6ecf7ec8eb3ddb23acf7013])
def jo:=(B fM)
def ip:=F Wd 180 ((U 256 64 [0xaa907f604d]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:Lo d4 bZ 9:=by
  have f2:=S cu (nx:=B []) (nl:=0) (Z bZ 1) rfl rfl
  have q2:L bZ 2 fJ:=(f2 fJ (U 2 512 []) (by decide +kernel))
  have e2:1 = fJ.length:=by decide +kernel
  have f3:=S cu (nx:=jj) q2 e2 rfl
  have q3:L bZ 3 fK:=(f3 fK (U 256 64 [0x8b]) (by decide +kernel))
  have e3:4 = fK.length:=by decide +kernel
  have f4:=S cu (nx:=jk) q3 e3 rfl
  have q4:L bZ 4 fL:=(f4 fL (U 256 64 [0x1e028d02021f8c00008e8b35228b8c8b8f358e]) (by decide +kernel))
  have e4:41 = fL.length:=by decide +kernel
  have f5:=S cu (nx:=jl) q4 e4 rfl
  have q5:L bZ 5 im:=(A (A (f5 es (U 256 64 [0x1b04844ae2f4e4d014c4aae4c702a97211d19469695465a595997462f582f95219481b1688d918f34b8322f2f908eb7262f0232312a7070a2b52caa198ba3a4,0x35309cc5434543c66780679e806767309ba0679d4567453d3d679c80676735359f67554555451b3d3d471b37a59a99980101235d5eb02f]) (by decide +kernel)) (f5 et (U 256 64 [0x1ed62020d51d9ca90000a8a900a83f0748023f263f6849533b526c19513b5168679584701ba6a7d0289b312f3f26258a8a45ca45a1898940439b308d479ec743,0x434543456b43025201010101010148302f2ab102ad02ac021f029e8fab00008ed20202ab001ad10202]) (by decide +kernel))) (A (f5 ew (U 256 64 [0xa1415fcb3b4948302f2a2c921aa330aad31f8b2f26272b30af914140304290414037af2f313e27a42f303902193aae4b1b1c02194a281f1e021e193ca6a5a09f,0xb34002435b3eb59a9998432b945ca1402f5c46405b46402794762f3002b2b05f0296419341]) (by decide +kernel)) (f5 ex (U 256 64 [0xb21d191e1e0226c00000220202dcb3a7191a5e5d5d02da0202025040]) (by decide +kernel))))
  have e5:205 = im.length:=by decide +kernel
  have f6:=S cu (nx:=jm) q5 e5 rfl
  have q6:L bZ 6 io:=(A (f6 ey (Y iC 139 1024 [0x3a747d56c15d7635dbc3411e1cfcf91a91c137e9f86a186436a8d0692867530d864523d7ab2952ddf52baaf614eea570ed3d48b088c1591e2a3c2480dc6fba7,0xeea6e191896c3812e31bc9f16c2ca2e1a4c19d4e361b189e0484cf70e4c926c268924b92692d253a3a1221db9321bde735dd3ad3a3ad260924c84e0b487535,0x58a28aeaeea578e5ca72efd7a89547554a8a30a2152a7c8b229423ecd9be5b364a40488455f5feed939203941f6cd9d54a9989d1e766cad8214c54ebf3e53724,0x161029c539ce7165885802590224a12e738e5dd77f7fa94530590538e5cc19dfb85c72227f827f0e7385ce29cbbf51ea5d5e6626f07e7c95e4a2ba95d4a81bcf9,0x3be52ec3b7dda47aa9ebbfd445cc04ff14a9652a5bbebd4a6042bab8b41ca47a8f5ebd74962091089284b9c8b02938224e275a4c96ebbfbfd4a92516e39ce92e,0x4a2285cdfc4d96375742e69ba5a9be5be3be854bc7bc5e7b0e8ca9532a54e715615be51506ff5775739ce6102cb50b337f7c77d0ae60c6d3a5b4e9dfaca90a,0x4888ab72adca72b7608adcbfc5fe5d0ff16a7fab7ff1627f8b730888b65116cb59446b2e96d2dbf595a15be52f43b7ddbea748998b9c0a02398e5b7faeff52b0,0x1ffffa6cfdb4d9f74e922d3d7ae97974130e137ea7ae973b4e97d7f5e9b272487403eabe2066b8e488e4b808b909ce739bfd76b9ce2c8def3392239e1f5ced222,0x6faeae9d337449e6c70950f5107ec3c091bc4ff89ff1f4547a503ffcfffb77300999999304bb97e19ddcebae64ccc426e6f36c39de6c836f570797a57fac5d8f,0x7d55f5db4d5d6da6aaf55d7172eaa141635d666475d661846015590098d2af755abadb4d55eaba82e5d541c2cb8088ee8e32c6530822fcba11f1f1ff7baba4e0,0x9ef554c93d575d75d7598c3f8f111eacf5679931fde88bd57eabf47bd1947a7bebaebaebaebacf3de7bd3dfe8ab26aa9981355d75d663846287aa9e6502648,0x9891bdc5744351437176eef339b80909b8a19160db929185f97f5f2ec3bc7c7d2a55d664047888f567ab3cca85e88bd57eabf47bd1967aeccc0abaebacf55658,0x2fbb9423e54dd0e73bd7a550a66a507ede53e3d3dbc538518a35e7cafe575da5da368758689a6f3e5975d768b690b0b29c7998034ea86462d134f32fc74832,0xbef5e122162404e463f6ede3e7edebdbe7c9ce608776283b9dcefe7c9dcdd19bc9dd9bc9dd8e73ba1a3eefe7c98fe7cef3cff93607ff2865669f334302a0368,0x1f33ef69478910cd47f3f9b3f0659fbd3efd33c438d6fedfe7e7493f6ff9bcd8910cd777366f79edce837379bd9f9d01d44d5b4ab0e11e7004e8f9538c9538895,0x965d0323332739d80c8d9dc0c97c53b0cc6c450f0b9086466be7238dbb76c6fc6a29d175745f8ee8c8cb903de224788e382a302323232780e30f78bcfcf99f,0x1637bccbf2db76f449de093b81246024489136eddbb67896cf00f6c6e712ab1ffffbb6c4eeedb13a2518c10c8c91ce7684b9de64da656b95d9aab55a5c4b1440,0x299575d7b735297cd9bde6b969a2224695a13eee3643679836f6e421b3c81b97c6edb12427a31fa646ef0dbf4d011134ac08c20abe41376eddb1beedb62444f0,0x36b7dac498a18defbb6a73504943da91dadac321da95c990118e112eb92ebdc9e812e7b0baebdcaebb556ab4b9166908985dcae6184bae4baf72dd04b9ea0dd7,0x2570485333d]) (by decide +kernel)) (f6 ez (Y iC 139 1024 [0x9c47c7e1e07de5947de3ee39140414006ff5dae73b5c5e9bde6735849c38b9ce71cba1d3bf70b952a33f01221db22bb5feed939aa24c1ecc385954766cc361d9,0x2c6f79edb2ff46da4ddb6a4b76ebe36caf10b0c40cd0c2550d254c488589514518fdbb7b6f1f69debd2a77850705060d91fefba3ec4a0a20da3f7da735c4a0,0xc9cd972edc8d1210a524de7a285ece53e2137997826c1aa61d5422036213dc5191e289d1b893e8dcd140d312229b548a6f61f34e7e1440143c1beedb6258518,0x97110b96b96596596219423e1a211238091093431ea1cef17708d6f02cb3407bd1b048f20e770df9add97d6c9192db7297e678f7a301bcfffffbfffe2b9b264,0x1ada6efb652d34fc0d2eff0bb4958d169885bccbe0d480dc534a466c508615c56d2c471962401a41123a31364926092cd25aab55a3d85d792baaa165b86165c9,0x13d47a817523e6a2eccc09a689aefbefbada6efb652d340afd00ad2f010bb5a92d35345a6a16854ac42bfbec7ccd4b2d4ce01e70b07efbbef1003dbc9a6bbefb,0x1f78842efbaccc0bbefbec814817b05ec15a057e4052d45abbd5dea6b52586a05d4901abbefbefbeccfbefbefbefbef3f82902f60bd82982982e7fd45abbd5dea,0x25965c4416a3c9e99954aa894433ceaa563c9e99162d8af3b14e30ef2407a601bce20e6e8ab829883fbbeec500a40c67b6bbee6f874d839a920fbe65f73f73f7,0x45381b2354434bf97f6a07b9ca54e9df6fd4a922526a4cd85ec5549a93903c201db1354334b51d54aaa6831462aaaa9995554b454a8b2ce117aab9b45568b68b,0x14e86d0d518dbf5f975581221f3e4c7ec29c54e7e67cea7e6b3f3ed99aa29a6a51db5c2965d7588d75d6fada6abaebb3a6bafebadf58c0a1ca1e110e5b96e6d8f,0xb6a6ddc49f0e3344b8a3557c7bd41049c0355e08940048e90f66cbd2930d4e8e8e827e86a29f1c29d7e14b2d7388dcaf72250a763cde64f172baeb9d2f355d71,0x16f43e3e890ffdd3ed3e3effff3e39f3c9ea3975755d5e14b2fbec47befb3eccfb61548af7df7d9f7d9d61e150e70c0dc1aa41a6a5824432649321d3cde67419b,0x44899324e75fffedbbb7d6270692773bb7c6ddb73776fbb793b755c3edcb71553fc4ae27fffaa613e7f9e9b3dd3ed3ff3548]) (by decide +kernel)))
  have e6:106 = io.length:=by decide +kernel
  have f7:=S cu (nx:=jn) q6 e6 rfl
  have q7:L bZ 7 fM:=(f7 fM (Y iC 139 512 [0x76c99b2c3db28c054912913333335266a44be45f525f7c05f32f997c6d4ad54daa38b53b53b52fdaa34b5799b29337306ca4ccce5f339a0672feda99b283db5,0x16520c9e053e0943050a70a6c73333331999b331b332501fc001fb0fd87e663f80863f7f1652c596b2d64ceca5c3b23fb2952c89999199b1b3331c7e67350ce3f,0x11128a8602514c53149a0a858508b9ca205ce6733a08394238a7274733330b18bc5e262728466c09cad708b301d73333314c52642a1414ce6740c7280714e4e0e,0x666b998a932a90e65ef99111f56023f58faac1f89863ef78fcc8faa81f3336adef738f6adef79e65ef9b8f3cce8fbdecd1fa3eccca405999845180a8c1116666,0x4fc9ce739ce75d0739ce7339ceb32f2d4bde6f2d0bc6779701de3de3de133323336f266e80dbc9ce7399f6f19b383dbc235ab41ac4cdef33aeb37d7588ccc581,0x2c12e4e7389ce739ce739ce711b6c206ddcdb6016e3a5b5f96ce7b6c50f6ce73b5c88ba416b93178bc4c4e27db622cf076da644d1e56e2d8f2a90ccccfc99ae4,0x49ac0b44692931243c06a0d24d623d4e3da61b40628739ce739cef40e739cef30e7ddd979bbbbbbbb5e377776ba6e9f74fbbbbbba2372c406e44458608dca50,0x133319b8cdfb9bd149b99cde8e1cdcccf37a58679b8fb8fbf7eedb3dccfddba1fb99efbb843df79bfbb48f74e09d24b646c125542346b8d224a546a924564122c,0xaa7bcdedd0d525c37bd56eeafc957192aaa55c44aaec79e55ef3caae03957be5777777774f74f777777776ba6e88f6dc07b3333133efb33efb799b7666f10dbb,0xbd501be87bb036d0ccccc027eed27ebd1781e7ef01d61e7ed3f69fad09fd309feeeeb6eb6eeeeec90ddddddddaf1baa01422a728e4153de4f7bc5eca9303def6,0xb31b3333049fae13ebe1e79f7bcf3ed3ed3eb90e7def9f9582af2056503f455efd1561561591862af78acf8ab541517d848f09de0ba8666666ddd5588e1dc36c,0x9ca88139223979193c8c958091109ca5879072c608f5f223d7d840d7c8abe735fab95f5a95fa695f1dd1dddddddddddddddddd7bc9ef78bd999998d99e6f3666,0x5ef6d2a307491697bdef799899e937e9638f38dbde71b6182364437a46eb00d98dbc6e623f6f9efdbe96837c457da6f9dc5f1df3ef86ef9ae5f6eea942639226,0x166666665784f2327937c23256824444dc0599999011d7223aec40575c8975d9765d6c2f4e179905a5916972e04b2c88b2d8b62e4016e40b5cb6c05999a987b69,0x2a4199602b822700de19999922e4bb2ecbadc5e9e2f330b22d8b62e4216e50b5cb6c85b330b32901]) (by decide +kernel))
  have e7:16 = fM.length:=by decide +kernel
  have f8:=S cu (nx:=jo) q7 e7 rfl
  have q8:L bZ 8 ip:=(f8 ip (U 256 64 [0x8d8e1a9a991a8f8b98931a8c961a9119a7191a19a5199019a419a10297021a029502a002940219029202]) (by decide +kernel))
  exact aM gz q8 (by decide +kernel)
def dc:=0xfefefeee10f810ee
def d5:List Nat:=[0,1,2,3,4,5]
def it:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,1,17),(5,9,41)]
theorem gC:Bp dc d5 it:=by decide +kernel
def iw:List aF:=[(0xffffffff,9,[0,1,2,3,4],false)]
def gD:List aF:=iw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:af d5 dc gD :=
  (show af d5 dc iw from bI (bE (m:=0xa8642) gz jh (by decide +kernel)) (dD))
def ir:=(IC 16 (BC (JC 16 16 0x8016316216116014314214114012312212112018f18d10)) (IC 16 (BC (JC 16 16 0x681871861851841671661651641471461451441831821811)) (BC (JC 16 9 0x8e18c18b18a18918816b16a1691))))
def jq:=aE gD ir
def iu:Tabs:=((Index.flatten ir).map (bC true gD),[],[],[1,2,5,6,12,19,20,21,22,28,41,42,44,49,50,52],[0,4,8,9,10,11,13,14,17,18,29,30,36,40,48,56])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:bd true d5 dc iu :=
  bf (aT gE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g0:Cf d5 dc it iu 41 16 16 jq:=aC gC iD (ai _ _) (by decide +kernel)
def ku:ce:=K 13 0x1c98 256 512 [0xb3aa907f604dc4]
def iv:=F Wd 180 (Y ku 196 256 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jp:Lo d5 dc 10:=by
  have f9:=S g0 (nx:=B []) (nl:=0) (Z dc 8) rfl rfl
  have q9:L dc 9 iv:=(f9 iv (U 64 85 [0x82a010670000000009a59238a181f00000079d71b69961759551300000049140f38d30b289207185103]) (by decide +kernel))
  exact aM gC q9 (by decide +kernel)

def raw:Nat:=18374403828158566638
def wit:Circuit:=⟨[⟨.or,[4,3]⟩,⟨.and,[1,0]⟩,⟨.not,[6]⟩,⟨.or,[1,0]⟩,⟨.or,[2,7]⟩,⟨.and,[10,6]⟩,⟨.or,[8,5]⟩,⟨.and,[9,3]⟩,⟨.not,[13]⟩,⟨.and,[12,9]⟩,⟨.and,[14,11]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (ii raw) 12 :=
  ⟨wit,legal,by decide,fd legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ii raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dp (T:=raw) (Tp:=dc) (V:=12) (p0:=1) (p1:=17) (p2:=19) (p3:=27)
    (by decide +kernel) (by decide +kernel) gC jp h hlt
end PEqualNP.Outside.V_meta_129053__k12

theorem PEqualNP.Outside.V_meta_129053__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403828158566638 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374403828158566638 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129053__k12.upper, PEqualNP.Outside.V_meta_129053__k12.lower⟩
