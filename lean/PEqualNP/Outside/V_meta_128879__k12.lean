import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128879__k12
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dq:aK:=BitVec.allOnes 64
def gp (a:aK):aK := ~~~a
def bA (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dq
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dv (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fI {u d} (h:aL u d) (a b:aK):bA d a b = bA (dv d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dv,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem ii {u d} (h:aL u d):aL u (dv d) ∧ dv (dv d) = d:=by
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
private lemma dD {u aD k S} (h:Live u aD k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma io {u aD k S} (h:Live u aD k S):S.card ≤ k + 1:=by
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
private lemma bq (i):bit i dq = true:=by simp only [bit,dq,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cq (i) (a:aK):bit i (gp a) = !(bit i a):=by simp only [bit,gp,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aK):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aY {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cw (u:Bool) (a:aK):aK:=if u && bit 0 a then gp a else a
theorem iw (a:aK):cw false a = a:=rfl
theorem kZ (a:aK):bit 0 (cw true a) = false:=by
  cases h:bit 0 a <;> simp only [cw,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cq,Bool.not_true]
theorem gJ {u} {a:aK} (h:bit 0 a = false):cw u a = a:=by simp only [cw,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem j6 (a:aK):gp (gp a) = a:=by simp only [gp,BitVec.not_not]
theorem h6 (a:aK):cw true (gp a) = cw true a:=by
  cases h:bit 0 a <;> simp only [cw,cq,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,j6]
theorem gL {a:aK} (h:aJ (gp a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gM {u} {a:aK} (h:aJ (cw u a)):aJ a:=by
  unfold cw at h
  split at h
  · exact gL h
  · exact h
def bT (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aK):bit i (bT d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bT,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bT,bit,ite_true,BitVec.getLsbD_or]]
theorem ix (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cw true (bT d a b) = bA e (cw true a) (cw true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aY
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cw,bQ,ha,hb,bX,cq,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bT false) dq
  | .or=>xs.foldr (bT true) zero
  | .not=>gp (xs.headD zero)
  | _=>zero
def bN:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cM (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cw u v)
private lemma fJ (a:aK) :
    bA 0 a dq = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dq = dq ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dq a = a ∧ bA 1 dq a = dq:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aY <;> intro i <;>
    simp only [bX,ba,bq,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma j5:gp zero = dq ∧ gp dq = zero:=by decide
private lemma cV {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dq ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dq
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cL (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bA d a b
private lemma gS {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dq ∧ b ≠ dq) :
    aS w (bA d a b) ∨ cL u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dq:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fJ a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fJ b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cV ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cV hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dT (a:aK):cw true a ≠ dq:=by
  intro h
  have:=kZ a
  rw [h,bq] at this
  exact Bool.noConfusion this
theorem eU {u w a b} (d:Bool) (ha:cM u w a) (hb:cM u w b) :
    cM u w (bT d a b) ∨ cL u w (cw u (bT d a b)):=by
  cases u
  · have e:bT d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gS (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cM
    simp only [iw] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=ix d a b
    unfold cM
    rw [eq]
    exact gS e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dT a,dT b⟩)
theorem bU {u w} {v:aK} (h:v = zero ∨ v = dq):cM u w v:=by
  refine Or.inr fun hp => ?_
  have:=gM hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma dc {u} (w:List aK) (i:Nat):cM u (w.map (cw u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bU (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem j9 {w a} (h:cM true w a):cM true w (gp a):=by
  unfold cM
  rwa [h6]
def aU (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iI (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aU g = false) :
    cM u (w.map (cw u)) (gv w g) ∨ (aU g = false ∧ cL u (w.map (cw u)) (cw u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cM u (w.map (cw u)) ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dq)) ∨
      cL u (w.map (cw u)) (cw u ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dq))):=by
    have unit (v:aK):bT d v (if d then zero else dq) = v:=by
      apply aY
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bq,Bool.and_true];simp only [ite_true,bQ,ba,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bU (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (dc w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eU d (dc w i) (dc w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bU (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,j5]))
    | cons i l=>exact j9 (dc w i)
private lemma eV {u aD} {w:List aK} {z:aK} {k S c} (h:Live u aD k S)
    (hz:aS w z ∨ (c = 1 ∧ cL u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aD k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dD h z hm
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
private lemma kh {u aD} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aU g = false)
    (hp:aJ aD) (hout:aD ∈ (bN gs w).map (cw u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aU g) ∧ Live u aD k S ∧ ∀ a ∈ S,a ∈ w.map (cw u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aD},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iI u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cw u)) (cw u (gv w g)) ∨
        ((if aU g then 0 else 1) = 1 ∧ cL u (w.map (cw u)) (cw u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eV ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aU g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma iD (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma k5 (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,iD]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bq _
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
      change bit i (gp zero) = !false
      rw [cq,ba]
    | cons a l=>exact cq _ _
private lemma ff (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,k5 i g w (hg g (List.mem_cons_self ..))]
abbrev az (R:Type):=R → Bool
def fH {R} (a:az R):az R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:az R):az R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def du {R} (d:Nat) (a b:az R):az R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fH b) else aH false (fH a) b
def ao {R} (a:az R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:az R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def d0 {R} (xs:List (az R)):Nat:=(xs.map bM).sum
def H {R} (u:Bool) (k4:List (az R)) (v:az R):Prop :=
  v ∈ k4 ∨ ao v ∨ (u = true ∧ fH v ∈ k4)
def ek {R} (u:Bool) (k4 xs:List (az R)) := ∀ a ∈ xs,H u k4 a
def Reach {R} (u:Bool) (ai:List (az R)):Nat → List (az R) → Prop
  | 0,b=>b = ai
  | p + 1,c => ∃ (op:Bool) (ae:List (az R)) (a b:az R),Reach u ai p ae ∧ H u ae a ∧
      H u ae b ∧ c = aH op a b :: ae
theorem Reach.start {R u} {ai:List (az R)}:Reach u ai 0 ai:=rfl
theorem Reach.two {R u} {ai:List (az R)} {p ae a b} (op:Bool) (h:Reach u ai p ae)
    (ha:H u ae a) (hb:H u ae b):Reach u ai (p + 1) (aH op a b :: ae) :=
  ⟨op,ae,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ai:List (az R)} {bf : ∀ p ae,Reach u ai p ae → Prop}
    (start:bf 0 ai Reach.start)
    (two : ∀ {p ae a b} (op:Bool) (h:Reach u ai p ae) (ha:H u ae a)
      (hb:H u ae b),bf p ae h →
      bf (p + 1) (aH op a b :: ae) (Reach.two op h ha hb))
    {p ae} (h:Reach u ai p ae):bf p ae h:=by
  induction p generalizing ae with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ae,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (rG:Bool) (x:α) (xs:List α):=if rG then x :: xs else xs
def Run {R} (u:Bool) (bw:az R):Nat → List (az R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:az R) (ak:List (az R)),aL u op ∧ (a :: b :: ak).Perm zs ∧
      Run u bw s (du op a b :: aI ka a (aI kb b ak))
theorem Run.stop {R u} {bw:az R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:az R} {s:Nat} {xs zs:List (az R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ak,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ak,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:az R} {s:Nat} {a b:az R} {ak:List (az R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bw s (du op a b :: aI ka a (aI kb b ak))):Run u bw (s + 1) (a :: b :: ak) :=
  ⟨op,ka,kb,a,b,ak,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:az R} {bf : ∀ s ws,Run u bw s ws → Prop}
    (stop:bf 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bf s xs h → bf s zs (Run.perm p h))
    (two : ∀ {s a b ak} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bw s (du op a b :: aI ka a (aI kb b ak))),
      bf s _ h → bf (s + 1) (a :: b :: ak) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bf s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ak,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cl {R} (a:az R) (xs):d0 (a :: xs) = bM a + d0 xs:=by simp only [d0,List.map_cons,List.sum_cons]
theorem ex {R} (a:az R) (xs) (k:Bool):d0 xs ≤ d0 (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:az R} (h:ao a):ao (fH a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cj {R} (a:az R):fH (fH a) = a:=by funext r;simp only [fH,Bool.not_not]
theorem fK {R} (a:az R):bM (fH a) = bM a:=by
  have:ao (fH a) ↔ ao a:=⟨fun h=>cj a ▸ bO h,bO⟩
  by_cases h:ao a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ao (fH a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {ae:List (az R)} {a} (hu:u = true) (h:H u ae a):H u ae (fH a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cj a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem en {R} {a b:az R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem eo {R u} (op) {a b:az R} {ae}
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
theorem bn {R u} {ae v} (w:az R) (h:H u ae v):H u (w :: ae) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gr {R u} (ai:List (az R)) {p ae a b} (op) (hp:Reach u ai p ae)
    (ha:H u ae a) (hb:H u ae b) :
    ∃ q ay,Reach u ai q ay ∧ H u ay (aH op a b) ∧
      (∀ v,H u ae v → H u ay v) ∧ q + bM a + bM b ≤ p + 1 + bM (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ae,hp,eo op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bM,ca,cb,en op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bn _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem d7 {R u} {ae:List (az R)} {d a b} (hd:aL u d) (ha:H u ae a) (hb:H u ae b) :
    ∃ op x y,du d a b = aH op x y ∧ H u ae x ∧ H u ae y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fH b,rfl,ha,bz hu hb,rfl,fK b⟩
  · exact ⟨false,fH a,b,rfl,bz hu ha,hb,fK a,rfl⟩
theorem fL {R u} (ai:List (az R)) {p ae a b} (d) (hd:aL u d) (hp:Reach u ai p ae)
    (ha:H u ae a) (hb:H u ae b) :
    ∃ q ay,Reach u ai q ay ∧ H u ay (du d a b) ∧
      (∀ v,H u ae v → H u ay v) ∧ q + bM a + bM b ≤ p + 1 + bM (du d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d7 hd ha hb
  rw [e,← cx,← cy]
  exact gr ai op hp hx hy
theorem df {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dB {R u} {bw:az R} (nc : ¬ao bw) {s ws}
    (h:Run u bw s ws) (ai:List (az R)) {p ae}
    (hp:Reach u ai p ae) (hs:ek u ae ws) :
    ∃ q ay,Reach u ai q ay ∧ H u ay bw ∧ q + d0 ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ae with
  | stop=>exact ⟨p,ae,hp,hs _ (List.mem_cons_self ..),by simp only [d0,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iJ:ek u ae _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iJ
    exact ⟨q,W,hW,hv,by simpa only [d0,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b ak op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fL ai op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:ek u T (du op a b :: aI ka a (aI kb b ak)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases df hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (df hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dY:=ex a (aI kb b ak) ka
    have hlen' := ex b ak kb
    rw [cl] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cl,cl]
    omega
def ah (a:aK):az aT:=fun r=>bit r a
def bL (f:az aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bj (f:az aT) (r:aT):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ci (v:aK):bL (ah v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bj (ah v) ⟨j,hj⟩
theorem ep (f:az aT):ah (bL f) = f:=by funext r;exact bj f r
theorem k0 (a:aK):ah (gp a) = fH (ah a):=by funext r;exact cq _ _
theorem h7 (d:Nat) (a b:aK):ah (bA d a b) = du d (ah a) (ah b):=by
  funext r;simp only [ah,bX,du];split_ifs <;> rfl
theorem fP {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cH {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aI k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem dd (k:Bool) (a:aK) (l:List aK) :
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
theorem fN {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ah T) k (v.map ah):=by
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
    have bm:=cH kb b ak hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cH ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b ak)).toFinset = U
      rw [dd,dd,er]
      exact bY a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aI ka a (aI kb b ak)).map ah) at progress
    rw [List.map_cons,fP,fP,h7] at progress
    have perm:(a :: b :: ak).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem iz (f:az aT):bL (fH f) = gp (bL f):=by
  rw [← ci (gp (bL f)),k0,ep]
theorem gm (d:Bool) (f g:az aT):bL (aH d f g) = bT d (bL f) (bL g):=by
  apply aY;intro r;rw [bj,bQ,bj,bj];cases d <;> rfl
theorem cf {u} {ae:List (az aT)} {a} (h:H u ae a) :
    cM u ((ae.map bL).map (cw u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bU
    cases b
    · exact Or.inl (aY fun i=>(bj _ i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(bj _ i).trans (bq i).symm)
  · have:=iz a
    refine Or.inl ?_
    rw [← h6,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ei {u} {ai:List (az aT)} {p ae}
    (h:Reach u ai p ae) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ae.map bL).map (cw u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ai.map bL).map (cw u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ae a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,gm] at sub
    have rep:=eU d (cf ha) (cf hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eV (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aK):Bool := !(bit 0 a)
theorem hY {u} {w:List aK} (h:w.all aW = true):w.map (cw u) = w:=by
  have e:w.map (cw u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gJ (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gN {u} {ai:List aK} {p ae T} (hp:aJ T) (nT:aW T = true) (nR:ai.all aW = true)
    (h:Reach u (ai.map ah) p ae) (hit:H u ae (ah T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ai:=by
  have hm:=cf hit
  rw [ci] at hm
  unfold cM at hm
  rw [gJ (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ei h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ai.map ah).map bL = ai:=by simp only [List.map_map,Function.comp_def,ci,List.map_id']
  rw [e,hY nR] at hs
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
theorem dn {u T k S} (h:Live u T k S) (ai:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ai) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ai,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bK h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cO {u T k S} (h:Live u T k S) (none:u = false) {r s:aT}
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
def ld (u:Bool) (ai:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ae,Reach u (ai.map ah) p ae → H u ae (ah T) → L ≤ p
def al (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dr (T:aK) (ai:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ai,v ≠ a → bit r v = bit s v
theorem dw {u ai T L} (hp:aJ T) (nT:aW T = true) (nR:ai.all aW = true)
    (essential : ∀ a ∈ ai,dr T ai a)
    (noRun:al u T L ai.toFinset):ld u ai T (L + 1):=by
  intro p ae h ha
  obtain ⟨k,S,hk,run,hs⟩:=gN hp nT nR h ha
  have he:ai.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dn run ai a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bS {v:aK} (hv:aJ v) : ¬ao (ah v):=by
  rintro ⟨b,h⟩
  have hr:cM false [] v:=by
    apply bU
    cases b
    · exact Or.inl (aY fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(congrFun h i).trans (bq i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def fD (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gR (w p:Nat):fD w p = w.testBit p:=by
  unfold fD
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fE (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem cE (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem kY {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem ce (w p:Nat):fE w (Nat.pow 2 p) = w.testBit p:=by
  unfold fE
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
    rw [kY hnz];rfl
theorem iB (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aY;intro r;rw [bX,aA,aA,aA]
  by_cases h0:o = 0
  · subst h0;exact aE a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cE,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [kY h0,kY h1,kY h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cE,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iE (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem nH:W bB = dq:=by
  apply aY;intro r;rw [aA,bq];revert r;decide +kernel
theorem lf {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bg (R:List Nat):List aK:=R.map fun i=>W (xN i)
def ib (u:Bool) (R:List Nat) (T L:Nat):Prop:=ld u (bg R) (W T) L
def bo (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bg R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev oH (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bg R).Nodup ∧ (bg R).all aW = true ∧
  (∀ a ∈ bg R,dr (W T) (bg R) a) ∧ aJ (W T)
theorem bP {T R E} (h:bo T R E = true):oH T R:=by
  simp only [bo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bg R,dr (W T) (bg R) a:=by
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
      · intro hh;rw [hh,bq,bq] at hd;exact hd rfl
theorem oL {u T R E K} (hB:bo T R E = true) (h:al u (W T) K (bg R).toFinset) :
    ib u R T (K + 1):=by
  have b:=bP hB
  exact dw b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eZ : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bA d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem et {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem ig {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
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
    have hz:=dD tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ak:=(ws.erase a).erase b
    have er:ak.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ak = (ws.erase a).erase b by rfl,et (hn.erase _) b,et hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aI ka a (aI kb b ak)).toFinset = U:=by
      rw [dd,dd,er,he,her]
      exact bY a b U
    have rn:ak.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ak:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ak:=(hn.erase a).not_mem_erase
    have nk:=cH kb b ak rn br
    have ax:a ∉ aI kb b ak:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cH ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aI ka a (aI kb b ak)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=io tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fy (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (ak:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (ak.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def be (ak:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ak else ak) else bif kb then b :: ak else ak)
theorem d9 (ak:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((be ak a b z ka kb).map W).toFinset = (bE ak a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gx (ak:List Nat) (a b z:Nat) (ka kb:Bool) :
    (be ak a b z ka kb).length = (bE ak a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [be,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gy {ak:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ be ak a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ak:=by
  cases ka <;> cases kb <;> simp only [be,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem im {ak:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE ak a b z ka kb).Nodup) :
    ((be ak a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((be ak a b z ka kb).map W).toFinset.card = (bE ak a b z ka kb).length:=by
    rw [d9,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gx]
def qT:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>qT xs n
theorem fx : ∀ {l:List α} {n:Nat} {x:α},qT l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fx h)
def nI:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && nI (y :: l)
theorem iC {l:List Nat} (h:nI l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [nI,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [nI,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem ic {l:List Nat} (h:nI l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=iC h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>lf (h2 x hx) (h2 y hy) e⟩
def ds (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,al u (W T) k (s.map W).toFinset
theorem gq (u T k):ds u T k []:=fun _ h=>by cases h
private lemma bk {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dq) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact nH))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ad {u R T E K W'} (hB:bo T R E = true) (hI:ds u T K W')
    (h:W'.contains (R.map xN) = true):ib u R T (K + 1):=by
  apply oL hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bg,List.map_map,Function.comp_def] using this
def ag {R S:Type} (rows:S → R) (a:az R):az S:=fun r=>a (rows r)
theorem es {R S:Type} (rows:S → R) (k:Bool) (a:az R) (ws) :
    (aI k a ws).map (ag rows) = aI k (ag rows a) (ws.map (ag rows)):=by cases k <;> rfl
theorem cW {R S:Type} (rows:S → R) (d) (a b:az R) :
    ag rows (du d a b) = du d (ag rows a) (ag rows b):=by unfold du;split_ifs <;> rfl
theorem fA {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (ag rows bw) s (ws.map (ag rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,es,cW] at ih ⊢;exact Run.two op hd ka kb ih
theorem d1 {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ao (ag rows bw)) {ai:List (az S)} {p ae L}
    (hp:Reach u ai p ae) (hs:ek u ae (ws.map (ag rows)))
    (hl : ∀ q bs,Reach u ai q bs → H u bs (ag rows bw) → L ≤ q) :
    L + d0 (ws.map (ag rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dB nc (fA rows h) ai hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ac:=Nat × Nat × List Nat × Bool
def cF (u:Bool) (R:List Nat) (T:Nat) (s:ac):Prop :=
  (∃ (f:aT → aT) (ai:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bg R,H u (ai.map ah) (ag f (ah a))) ∧
    ¬ao (ag f (ah (W T))) ∧
    ∀ p ae,Reach u (ai.map ah) p ae → H u ae (ag f (ah (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def gk (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (gk d l)
def gz (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gz u (bif fy u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fM (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):az aT:=ag f (ah (W v))
def PS (u:Bool) (f:aT → aT) (ae:List (az aT)) (P:List Nat):Prop := ∀ v ∈ P,H u ae (RF f v)
theorem cD (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aA _ _
theorem d4 {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aA] at h;rw [cD,cD]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fB {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cD];exact Nat.zero_testBit _
theorem kc {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gQ {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fH (RF f m):=by
  funext r;have h:=dom r;rw [aA] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cD,cD]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iG {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← d4 dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fB];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,kc dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem oI {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P v} (hP:PS u f ae P)
    (h:av u d P v = true):H u ae (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← d4 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fB];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,kc dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gQ dom] at e
    have e' := bz hu e;rwa [cj] at e'
theorem j7 {u} {f:aT → aT} {ai ae p P} (o a b:Nat) (ho:fy u o = true) (hr:Reach u ai p ae) (hP:PS u f ae P)
    (ha:H u ae (RF f a)) (hb:H u ae (RF f b)) :
    ∃ ay,Reach u ai (p + 1) ay ∧ PS u f ay P ∧ H u ay (RF f (nb o a b)) ∧ ∀ v,H u ae v → H u ay v:=by
  obtain ⟨e,he,heq⟩:=iE u o ho
  have hn:RF f (nb o a b) = du e (RF f a) (RF f b):=by unfold RF;rw [iB,heq,h7,cW]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d7 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bn _ (hP v hv),?_,fun v hv=>bn _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gT {u} {f:aT → aT} {ae P} (hP:PS u f ae P) (i:Nat):H u ae (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fB⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem ip {u} {f:aT → aT} {ai} (cs:List (Nat × Nat × Nat)) {ae p P} (hr:Reach u ai p ae)
    (hP:PS u f ae P) : ∃ ay,Reach u ai (p + cs.length) ay ∧ PS u f ay (gz u P cs):=by
  induction cs generalizing ae p P with
  | nil=>exact ⟨ae,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ay,Reach u ai (p + 1) ay ∧ PS u f ay (bif fy u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fy u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bn _ (hP v hv)⟩
      · obtain ⟨ay,h1,h2,h3,_⟩:=j7 c.1 _ _ ho hr hP (gT hP c.2.1) (gT hP c.2.2)
        refine ⟨ay,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ay,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cG (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cG u d m)
def cr (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cr u d P vs (Nat.add acc 1)
    else if avD u d P m then cr u d P vs acc
    else none
def dC (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def fd (u:Bool) (k:Nat) (ak:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match cr u c.1 c.2.2.2 ak 0 with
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
theorem cY {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P} (hP:PS u f ae P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ae (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact oI dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cG u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← d4 dom v]
    unfold cG at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gQ dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [cj] at out
    · exact got
theorem cZ {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ae P} (hP:PS u f ae P) :
    ∀ (l:List Nat) (acc s0:Nat),cr u d P l acc = some s0 →
      (∀ v ∈ l,H u ae (RF f v)) ∧ acc + gk d l = s0
  | [],acc,s0,h=>by
    simp only [cr,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [gk,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cr at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cZ dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cY dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gk d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cZ dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cY dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gk d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem k9 {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    gk d l ≤ d0 (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cl];exact Nat.add_le_add (iG dom v) ih
theorem ew {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (az aT)) :
    dC d ka a + d0 l ≤ d0 (aI ka (RF f a) l):=by
  cases ka
  · simp only [dC,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iG dom a) _
theorem gV (f:aT → aT) (ak:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE ak a b z ka kb).map ah).map (ag f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (ak.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def kg (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aT → aT) (ai:List aK) (ae:List (az aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (ag f (ah (W T))) ∧ Reach u (ai.map ah) c.2.2.1 ae ∧ PS u f ae c.2.2.2 ∧
    ∀ p ae,Reach u (ai.map ah) p ae → H u ae (ag f (ah (W T))) → c.2.1 ≤ p
theorem ie {u R T c k ak a b o ka kb} (hc:kg u R T c) (ho:fy u o = true)
    (nd:(bE ak a b (nb o a b) ka kb).Nodup)
    (h:fd u k ak a b (nb o a b) ka kb c = true) :
    al u (W T) k (bE ak a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ai,ae,dom,nc,hr,hP,lo⟩:=hc
  unfold fd at h
  cases hr0:cr u c.1 c.2.2.2 ak 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cZ dom hP ak 0 s0 hr0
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
        (gk c.1 ak + cn c.1 (nb o a b)) + (dC c.1 ka a + dC c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dC c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ai.map ah) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ae v → H u bank' v) ∧
        k + q < c.2.1 + ((gk c.1 ak + cn c.1 (nb o a b)) + (dC c.1 ka a + dC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ay,n1,n2,n3,n4⟩:=j7 o a b ho hr hP (cY dom hP ha') (cY dom hP hb')
        refine ⟨_,ay,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ae,hr,hP,cY dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:ek u bank' (((bE ak a b (nb o a b) ka kb).map ah).map (ag f)):=by
      rw [gV]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (ak.map (RF f)),H u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cY dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cY dom r2 (hka rfl)
        · exact kb' v hv
    have c8:=d1 f (fN run _ nd rfl) nc r1 supp lo
    rw [gV,cl] at c8
    have m1:=ew dom ka a (aI kb (RF f b) (ak.map (RF f)))
    have m2:=ew dom kb b (ak.map (RF f))
    have m3:=k9 dom ak
    have m4:=iG dom (nb o a b)
    omega
def aB (u:Bool) (Z:List ac) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gz u (fM s.1 s.2.2.1) c.2).map (cG u s.1))
theorem fe {u d} {f:aT → aT} {ae P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ae P):PS u f ae (P.map (cG u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cG
  dsimp only
  split
  · rename_i hn
    rw [gQ dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem aj {u R T} {Z:List ac} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cF u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aB u Z),kg u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ai,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ai.map ah) (fM (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [d4 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ae,b1,b2⟩:=ip q.2 (Reach.start (u:=u) (ai:=ai.map ah)) ps
  exact ⟨f,ai,ae,dom,nc,by simpa only [aB,Nat.zero_add] using b1,
    by simpa only [aB] using fe dom b2,lo⟩
def bv (f:aT → aT) (a:aK):=bL fun r=>bit (f r) a
theorem aZ (f:aT → aT) (a:aK) (r:aT):bit r (bv f a) = bit (f r) a:=bj _ _
theorem gO (f:aT → aT) (d:Nat) (a b:aK):bv f (bA d a b) = bA d (bv f a) (bv f b):=by
  apply aY;intro r;simp only [aZ,bX]
theorem gP (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bv f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem dz (f:aT → aT):bv f zero = zero ∧ bv f dq = dq:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dq ⟨j,hj⟩).trans ((bq _).trans (bq ⟨j,hj⟩).symm)
theorem fO {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bv f T) k (S.image (bv f)):=by
  have inj:=gP f onto
  obtain ⟨fz,fo⟩:=dz f
  have pp (v) (p:aJ v):aJ (bv f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bv f (bA d a b) ∉ (insert a (insert b U)).image (bv f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gO] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def kj:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def kk:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def oJ:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dp:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cp (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (oJ i)) (Nat.land v (kj i) <<< dp i)) (Nat.land v (kk i) >>> dp i)
def h9 (i:Nat) (r:aT):aT :=
  if (kj i).testBit r.val then Fin.ofNat 64 (r.val + dp i) else
    if (kk i).testBit r.val then Fin.ofNat 64 (r.val - dp i) else r
def eY (i:Nat) (r:aT):Prop :=
  ((oJ i).testBit r.val = true ∧ (h9 i r).val = r.val ∧ (decide (dp i ≤ r.val) && (kj i).testBit (r.val - dp i)) = false ∧ (kk i).testBit (dp i + r.val) = false) ∨
  ((oJ i).testBit r.val = false ∧ dp i ≤ r.val ∧ (h9 i r).val = r.val - dp i ∧ (kj i).testBit (r.val - dp i) = true ∧ (kk i).testBit (dp i + r.val) = false) ∨
  ((oJ i).testBit r.val = false ∧ (h9 i r).val = dp i + r.val ∧ (decide (dp i ≤ r.val) && (kj i).testBit (r.val - dp i)) = false ∧ (kk i).testBit (dp i + r.val) = true)
theorem c6 : ∀ (i:Fin 5) (r:aT),eY i.val r ∧ h9 i.val (h9 i.val r) = r:=by
  unfold eY;decide +kernel
theorem d5 (i:Nat) (hi:i < 5) (v:Nat):W (cp i v) = bv (h9 i) (W v):=by
  apply aY;intro r;rw [aA,aZ,aA]
  have e:(cp i v).testBit r.val = (((v.testBit r.val && (oJ i).testBit r.val) ||
      (decide (dp i ≤ r.val) && (v.testBit (r.val - dp i) && (kj i).testBit (r.val - dp i)))) ||
      (v.testBit (dp i + r.val) && (kk i).testBit (dp i + r.val))):=by
    have s1:((Nat.land v (kj i) <<< dp i).testBit r.val) =
        (decide (dp i ≤ r.val) && (Nat.land v (kj i)).testBit (r.val - dp i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (kj i))
    have s2:((Nat.land v (kk i) >>> dp i).testBit r.val) =
        (Nat.land v (kk i)).testBit (dp i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (kk i))
    unfold cp;rw [bC,bC,s1,s2,aE,aE,aE]
  rw [e]
  rcases (c6 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (h9 i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dp i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (h9 i r).val = r.val - dp i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (h9 i r).val = dp i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dp i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cp i v) v
theorem eT : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cp i a) = W (cp i b):=eT l hl' h
    rw [d5 i hi a,d5 i hi b] at e
    apply aY;intro r
    have e' := congrArg (bit (h9 i r)) e
    rw [aZ,aZ,(c6 ⟨i,hi⟩ r).2] at e'
    exact e'
def gl (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem gK {u T k} (l:List Nat) (hT:gl T l = true) (s:List Nat)
    (h:al u (W T) k ((s.map (bH l)).map W).toFinset):al u (W T) k (s.map W).toFinset:=by
  simp only [gl,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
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
      have hs' : al u (W (cp i T)) k ((s.map (cp i)).map W).toFinset:=by
        apply ih hl' (cp i T) (s.map (cp i))
        have e1:(s.map (cp i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (cp i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (h9 i):=fun r=>⟨h9 i r,(c6 ⟨i,hi⟩ r).2⟩
      have r2:=fO run (h9 i) onto
      rw [← d5 i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cp i)).map W).toFinset = (s.map W).toFinset.image (bv (h9 i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,d5 i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev qW:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev iA:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:qW):iA :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def oK (T:Nat) (q:qW):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fD T q.1 && fD T q.2.2.2.1 && fD T q.2.2.2.2.2 &&
  !(fD T q.2.1) && !(fD T q.2.2.1) && !(fD T q.2.2.2.2.1)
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
theorem d6 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem cd {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=d6 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dV {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem fa {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aE,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dW {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← fa hv]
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
theorem dg (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aV N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aV,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dg N m x hx
    change x * (1 + aV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aV N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aV N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aV N m * x * 2 ^ N < 2 ^ N + aV N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aV N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aV N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aV N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem dh (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact dh N m x hx i' j (by omega) hj
def bu (bV bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fE w m then bV else 0) (Nat.mul (bu bV bd w ms) bd)
theorem gg (N w:Nat) : ∀ P:List Nat,
    bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bu,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=gg N w ps
    simp only [List.map_cons,bu,List.length_cons,Nat.succ_mul,ce]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem gh (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bu,bC,ce]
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
      have iJ:i' * N + N + j - N = i' * N + j:=by omega
      rw [iJ]
      exact gh N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aC (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fE w m then 1 else 0) (Nat.mul (aC w ms) 2)
theorem cC (w:Nat) : ∀ Q:List Nat,aC w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aC,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cC w qs
    simp only [List.map_cons,aC,List.length_cons,Nat.pow_succ,ce]
    change ((bif w.testBit q then 1 else 0) ||| (aC w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dU (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aC w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aC,bC,ce]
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
      exact dU w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem ea {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cO run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def dx:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dx fuel mid (xs.take mid)) (dx fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dx 16 l.length l
def db:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>qT xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then db l i else db r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cP {fF:Index α} {i:Nat} {x:α} (h:db fF i = some x) :
    x ∈ Index.flatten fF:=by
  induction fF generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fx h
    | inr mid =>
      simp only [db] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List qW × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List qW:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def fg (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ak:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match db cuts i with
    | some c=>fd u k ak a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match qT perms (Nat.div d nl),db nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=be ak a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c9 (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aG:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aF) then some hs
  else match hs with
    | h :: hs' => if fg u k n0 n1 nl cuts aO perms nx (I ++ aG) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cQ d2 aq kz:Nat) (I aG hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aq kz
  match c9 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cQ d2)) hs with
  | none=>none
  | some hs1 =>
  match c9 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true false (Nat.lor m0 cQ) hs1 with
  | none=>none
  | some hs2 =>
  match c9 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false true (Nat.lor m0 d2) hs2 with
  | none=>none
  | some hs3 =>
  c9 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false false m0 hs3
def bG (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ b ub vb d2 aq:Nat) (I aG hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z0 cQ d2 aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z1 cQ d2 aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z2 cQ d2 aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z3 cQ d2 aq (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aG hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z0 cQ d2 aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z1 cQ d2 aq (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aG hs1
def gu (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cQ:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,d2) :: bs,_ :: aG,_ :: sfs,aR,hs =>
    let k7:=match sfs with | x :: _=>x | []=>0
    let aq:=Nat.lor aR k7
    match bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ b ub vb d2 aq I aG hs with
    | none=>none
    | some hs' => gu u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ (b :: I) bs aG sfs (Nat.lor aR d2) hs'
  | _,_,_,_,hs=>some hs
def ik (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cQ) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match gu u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ I as asWs sfs aR hs with
    | none=>none
    | some hs' => ik u aF k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cQ) hs'
  | _,_,_,_,hs=>some hs
def oM (u:Bool) (bV bd cu aF:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bu bV bd w PM
  let vw:=Nat.mul (aC w QM) cu
  let vw' := bif u then vw else Nat.sub aF vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def k8 (u:Bool) (T:Nat) (k n0 n1 nl bV bd cu aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index iA)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(nI s && !(mem1 T s)) then none
  else
    let cX:=s.map (oM u bV bd cu aF PM QM)
    ik u aF k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cX s (aP cX) 0 hs
def ck (u:Bool) (T k n0 n1 nl bV bd cu aF:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index iA) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match k8 u T k n0 n1 nl bV bd cu aF PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => ck u T k n0 n1 nl bV bd cu aF PM QM cuts aO perms nx ss hs'
abbrev au (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,kg u R T c) ∧ t.kws.all (oK T) = true ∧ t.perms.all (gl T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def el (T:Nat) (t:Tabs):Bool :=
  t.kws.all (oK T) && t.perms.all (gl T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fD T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fD T n))
theorem an {u R T t} (hc : ∀ c ∈ t.cuts,kg u R T c) (h:el T t = true):au u R T t:=by
  simp only [el,gR,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gw {u R T t k ay o ak a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:au u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay)
    (hn : ∀ s ∈ ay,al u (W T) k (s.map W).toFinset)
    (ho4:fy u o = true) (nk:(bE ak a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ be ak a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:fg u k t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx ak a b (nb o a b) ja jb i = true) :
    al u (W T) k (bE ak a b (nb o a b) ja jb).toFinset:=by
  unfold fg at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:qT t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ay.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:db nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ay.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dY,hall0⟩:=hi
        have hall : ∀ x ∈ be ak a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fx hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gl,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d9]
        apply gK l hsym
        have iJ:(((be ak a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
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
              exact hd.1 ⟨y,hy,eT l hlt5 he⟩
          exact hgen _ (im nk)
        have hcard:(s.map W).toFinset.card ≤ (((be ak a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dY]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iJ hcard]
        exact hn s (hnx ▸ cP hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:db ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact ie (ht.1 q (hct ▸ cP hg)) ho4 nk hi
def c7 (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem ec (u:Bool) (P Q:List Nat):ap u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:ap u P Q m1 l1) (h2:ap u P Q m2 l2) :
    ap u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bC,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bt {u P Q x} (hx:c7 u P Q x):ap u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem lc (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    c7 u P Q (w,bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=gg N w P
  have hvw:vw < 2 ^ (M * N):=dg N M (aC w (Q.map (Nat.pow 2))) (cC w Q)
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
  have etu:=gh N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [dh N M (aC w (Q.map (Nat.pow 2))) (cC w Q) i j hi hj,dU w Q j hj]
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
    rw [Bool.cond_false,aE,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cE,etu,etv']
    simp only [↓reduceIte]
theorem eX (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,c7 u P Q x) →
    ap u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>ec u P Q
  | x :: xs,hxs=>by
    have ih:=eX u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem ed {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem fh {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ap u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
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
  · rw [aE,dW hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cE,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bh (ak:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ak ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bE ak a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem da {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ay:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aG hs hs' : List Nat} {extra:List Nat}
    (ht:au u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay) (hn : ∀ sx ∈ ay,al u (W T0) k (sx.map W).toFinset)
    (ho4:fy u o = true) (nk:(bE (I ++ aG) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ be (I ++ aG) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aG).length) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (hmc:ap u t.mts t.xts m ((I ++ aG) ++ extra))
    (hefin:(((I ++ aG) ++ extra).map W).toFinset = (bE (I ++ aG) a b (nb o a b) ja jb).toFinset)
    (hbr:c9 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
      I aG a b (nb o a b) ja jb m hs = some hs') :
    al u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  unfold c9 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:fg u k t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx (I ++ aG) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gw ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact ea ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem fb {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ay:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cQ d2 aq kz:Nat} {I aG hs hs' : List Nat}
    (ht:au u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay) (hn : ∀ sx ∈ ay,al u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s)
    (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ap u t.mts t.xts aq (I ++ aG))
    (hka:ap u t.mts t.xts cQ [a]) (hkb:ap u t.mts t.xts d2 [b])
    (hkz:ap u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cQ d2 aq kz I aG hs = some hs') :
    al u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fy u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fy,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (I ++ aG)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (I ++ aG) a b z ja jb).Nodup:=by
    have n1:=cH jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aI jb (W b) ((I ++ aG).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aI,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cH ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (I ++ aG)).map W:=by
      rcases df hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases df h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ be (I ++ aG) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gy hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
  cases h1:c9 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cQ d2)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c9 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true false (Nat.lor m0 cQ) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c9 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z false true (Nat.lor m0 d2) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact da ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bh (I ++ aG) a b z false false) hchk
        · exact da ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z false true) h3
        · exact da ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true false) h2
        · exact da ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true true) h1
theorem gi {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ay:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cQ b ub vb d2 aq o:Nat} {ja jb:Bool}
    {I aG hs hs_out:List Nat}
    (ht:au u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay) (hn : ∀ sx ∈ ay,al u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha:c7 u t.mts t.xts (a,ua,va,cQ)) (hb:c7 u t.mts t.xts (b,ub,vb,d2))
    (hkR:ap u t.mts t.xts aq (I ++ aG))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dq)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cQ b ub vb d2 aq I aG hs = some hs_out) :
    al u (W T) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    fb ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bt ha) (bt hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          a b (Nat.land a b) cQ d2 aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=ed (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aE,aE,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aE,aE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=ed (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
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
          a b (Nat.land a b) cQ d2 aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cQ d2 aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cQ d2 aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=fh (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aE,aE];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=fh (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=fh (u:=true) (z:=nb 2 a b) (@cd ua ub _ ha.1) (@cd va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cE,aE,cE,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=fh (u:=true) (z:=nb 3 a b) (@cd ub ua _ hb.1) (@cd vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cE,aE,cE,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gU {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index iA}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cQ:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,c7 u P Q x) → ap u P Q aR I →
    gu u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      ap u P Q aq (pW ++ bW) ∧
      bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ w.1 w.2.1 w.2.2.1 w.2.2.2 aq pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:c7 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,c7 u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eX u P Q tl htl
      unfold gu at hgo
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
        cases hpk_eq:bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) I tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨I,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gu u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cQ (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aq,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem ki {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index iA}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,c7 u P Q x) → ap u P Q aR I →
    ik u aF k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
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
      have hhd:c7 u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,c7 u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold ik at hgo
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
        cases hbk0:gu u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gu u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gU tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gU tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ik u aF k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem oG {u R T E t k ay s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:au u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay)
    (hn : ∀ sx ∈ ay,al u (W T) k (sx.map W).toFinset)
    (h:k8 u T k t.cuts.length (t.cuts.length + t.kws.length) ay.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    al u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold k8 at h
  dsimp only at h
  cases hpre:nI s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=ic ha
    have lt:=(iC ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=lf (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cX:=s.map (oM u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cX.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cX,c7 u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact lc u t.mts t.xts (lt w hw)
    apply ig ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dY
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cX,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cX,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : ik u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cX s (aP cX) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=ki cX s [] 0 hs hs_out hfst.symm hwinfo (ec u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb},
        c7 u t.mts t.xts (p1,u1,v1,k1) → c7 u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ap u t.mts t.xts aq (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ay.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aq pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        al u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact gi ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dY;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (iB d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bE;rw [iB];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dY;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=ii hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [iB];exact (fI hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dv d) c a) kb ka).toFinset:=by
        unfold bc bE;rw [iB,fI hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem de {u R T E t k ay} {ct:Index bR} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:au u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ay)
    (hn : ∀ sx ∈ ay,al u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ck u T k t.cuts.length (t.cuts.length + t.kws.length) ay.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    ds u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ck at hl
    cases h1:k8 u T k t.cuts.length (t.cuts.length + t.kws.length) ay.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact oG hB ht hct hnx hn h1
      · exact de hB ht hct hnx hn ss hs' hl st hst
def iF (t:Tabs) (n0 n1 bV M N bd cu aF:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cu (aV t.xts.length t.mts.length) &&
  Nat.beq aF (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def e9 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N bd cu aF:Nat) (PM QM:List Nat) (cuts:Index bR) (aO:Index iA):Prop :=
  bo T R E = true ∧ au u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cu = aV t.xts.length t.mts.length ∧
  aF = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bx (t.kws.map bF)
theorem ab {u R T E t n0 n1 bV M N bd cu aF PM QM cuts} (hB:bo T R E = true) (ht:au u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iF t n0 n1 bV M N bd cu aF PM QM = true) :
    e9 u R T E t n0 n1 bV M N bd cu aF PM QM cuts (bx (t.kws.map bF)):=by
  simp only [iF,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dZ {u R T E t k ay Wpart n0 n1 nl bV M N bd cu aF PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:e9 u R T E t n0 n1 bV M N bd cu aF PM QM cuts aO)
    (hI:ds u T k ay) (hnl:nl = ay.length) (hnx:(Index.flatten nx) = ay)
    (h:ck u T k n0 n1 nl bV bd cu aF PM QM cuts aO t.perms nx Wpart hs = true) :
    ds u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact de hB ht ecuts hnx hI Wpart hs h
def lg (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def k3 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def aw:List aK:=bg [0,1,2,3,4,5]
def ch (r:aT) (i:Fin 6):Bool:=bit r (aw.getD i.val zero)
theorem lb:List.ofFn (fun i:Fin 6=>aw.getD i.val zero) = aw:=rfl
theorem k6 (r:aT):List.ofFn (ch r) = aw.map (bit r):=by rw [← lb,List.map_ofFn];rfl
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
theorem eW (r:aT) (i:Fin 6):ch r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aA r (xN 0)).trans (eZ 0 r)
  | ⟨1,_⟩=>exact (aA r (xN 1)).trans (eZ 1 r)
  | ⟨2,_⟩=>exact (aA r (xN 2)).trans (eZ 2 r)
  | ⟨3,_⟩=>exact (aA r (xN 3)).trans (eZ 3 r)
  | ⟨4,_⟩=>exact (aA r (xN 4)).trans (eZ 4 r)
  | ⟨5,_⟩=>exact (aA r (xN 5)).trans (eZ 5 r)
theorem iy (r:aT):PEqualNP.MetaComplexity.tableIndex (ch r) = r.val:=by
  have he:ch r = fun i:Fin 6=>r.val.testBit i.val:=funext (eW r)
  rw [he];exact kf r
theorem gn (T:Nat) : ∀ r:aT,bit r (W T) = lg T (ch r):=by
  intro r;rw [aA];simp only [lg,iy]
theorem ia (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bN C.gates aw).getD i zero) = (C.wires (List.ofFn (ch r))).getD i false:=by
  rw [← iD,ff _ _ _ (fun g hg=>(h g hg).1),k6];rfl
def h8 (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fC (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    ch (h8 b0 b1 b2 b3 b4 b5) i =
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
theorem gj (x:Fin 6 → Bool) :
    ch (h8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fC]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem go {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates aw).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lg T x:=by
  have heq' : (bN C.gates aw).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gj x]
  change (C.wires (List.ofFn (ch (h8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ia C h C.output (h8 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gn]
theorem j8 {T_raw:Nat} {E} (hB:bo (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aU g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lg T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aU g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k aw.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates aw).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (ia C legal C.output r).trans ((computes (ch r)).trans (gn T_raw r).symm)
  have hnorm:cw u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aA 0 T_raw).trans hb0
      rw [ht,gJ hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aA 0 T_raw).trans hb0
      rw [ht];unfold cw;simp only [hbw,Bool.true_and,ite_true]
      apply aY;intro r;rw [cq,aA,aA]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=dc (u:=u) (bN C.gates aw) C.output
  unfold cM at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=kh (u:=u) C.gates aw legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold aw at sub
  rw [hY b.2.2.2.1] at sub
  have eq:S = aw.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dn run aw a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem iH {u:Bool} {T L:Nat} {E} (hB:bo T [0,1,2,3,4,5] E = true) (low:ib u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k aw.toFinset:=by
  intro k small run
  have nd:aw.Nodup:=(bP hB).2.2.1
  have steps:=fN run aw nd rfl
  obtain ⟨q,ae,built,hit,_⟩:=dB (bS (bP hB).2.2.2.2.2) steps (aw.map ah) Reach.start (fun _ h=>Or.inl h)
  have c8:=low q ae built hit
  omega
theorem ij (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact ij g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cm (gs:List Gate)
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
private lemma dX (gs:List Gate) (h:gs.countP aU = 1) :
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
private lemma ee {wa wb:List Bool} {va vb:Bool} (dY:wa.length = wb.length)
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
private lemma fc (gs:List Gate) :
    gs.countP aU + gs.countP (fun q => !aU q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aU g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nG (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dA {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (k3 T) Tp = true)
    (hnm:nG T p0 p1 p2 p3 = true)
    (hB:bo Tp [0,1,2,3,4,5] E = true)
    (hf:ib true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lg T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bo (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nG,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold lg;have:=kf ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aU) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aU g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cm C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cI p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aU = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dX C.gates h1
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
        bD pre (cm pre lgpre hpre) (x p0) (x p1) rfl (cI p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cm pre lgpre hpre) (x p1) (x p2) rfl (cI p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cm pre lgpre hpre) (x p2) (x p3) rfl (cI p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cK,cK];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cK,cK];simp only [x,List.length_ofFn]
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
        have hstep23:=ee l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cm post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cg g hgop hpre01 hv1
        have hstep01:=ee l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cm post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fc C.gates
  have lt:C.gates.countP (fun q => !aU q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=j8 hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact iH hB hf k (by omega) (hTpEq ▸ run)
def d8 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d8 base n (Nat.div w base)
def il (base qU:Nat) (qV:List Nat):List Nat :=
  qV.flatMap (d8 base qU)
def fi (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cA (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fD (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fD c 0
def fj (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cA (fi m i) r then Nat.pow 2 i else 0)) 0) 64

def dE (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fi m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fD (xN i) (fj m r) == cA c r)) &&
  (List.range 64).all (fun r=>let q:=fj m r;fD d q && ((fD T q ^^ fl) == fD G r))
theorem O {R T R' E' G d k vs m fl} (b:bo G R' E' = true) (lo:ib true R' G k)
    (h:dE R T R' G d vs m fl = true):cF true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dE,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gR] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨fj m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aA _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bg R,H true ((bg R').map ah) (ag f (ah a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fi m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cA c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aA]
      exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bg R').map ah) (ah (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ag f (ah (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fD c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fD c 0)
        rw [aA,aA]
        exact (he r.val r.isLt).trans (by simp only [cA,hc,Bool.cond_false,j,gR])
      rw [e]
      cases hp:fD c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:ag f (ah (W T)) = if fl then fH (ah (W G)) else ah (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aA]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aA _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fj m r.val) = !(bit r (W G))
      rw [aA,← hr,Bool.not_not]
  refine ⟨⟨f,bg R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bS bp.2.2.2.2.2
    · intro hc
      apply bS bp.2.2.2.2.2
      rw [← cj (ah (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ae hp ha
      change H true ae (fH (ah (W G))) at ha
      have hh:=bz rfl ha
      rw [cj] at hh
      exact lo p ae hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=il b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def gt (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ak:=Nat.div w base
    let gates:=(d8 256 count ak).map gt
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ak (Nat.pow 256 count))
def em (dict:Index Nat) (c8:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x c8 then em dict c8 xs ((db dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: em dict c8 xs ((row.take (Nat.sub x c8)).reverse)
def F (dict:Index Nat) (c8:Nat) (ws:List Nat):List (List Nat) :=
  em dict c8 ws []
abbrev L:=ds true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gq true
theorem S {T R E t n0 n1 bV M N bd cu aF PM QM cuts aO k oF nl} {nx:Index (List Nat)}
    (hc:e9 true R T E t n0 n1 bV M N bd cu aF PM QM cuts aO)
    (hp:L T k oF) (hn:nl = oF.length) (hx:Index.flatten nx = oF)
    (d:List (List Nat)) (hs:List Nat)
    (h:ck true T k n0 n1 nl bV bd cu aF PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dZ hs hc hp hn hx h
abbrev bi:=BinaryTree (Option Nat)
abbrev V (value:Nat):bi := .node (some value) .nil .nil
abbrev J (left right:bi):bi := .node none left right
def dt:Nat → Nat → List Nat → List bi → bi
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ak:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dt fuel ak more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dt fuel ak xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bi :=
  dt len shape (U b n ws) []
def ej:bi → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then ej l (Nat.div w 2) else ej r (Nat.div w 2)
def dy (fF:bi) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ak):=ej fF w
      if Nat.beq v escape then Nat.mod ak b :: dy fF escape b fuel (Nat.div ak b)
      else v :: dy fF escape b fuel ak
def Y (fF:bi) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dy fF escape b 512)
abbrev A R T (ss:List ac) := ∀ s ∈ ss,cF true R T s
theorem aX {R T}:A R T []:=fun _ h=>by cases h
theorem X {R T s ss} (h:cF true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem fG {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bo T R E = true
abbrev Lo R T k:=ib true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  e9 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def af (z:List ac):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aB true z))
  | .node (.inr k) l r=>Index.branch k (af z l) (af z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem D (z b):Index.flatten (af z b) = (Index.flatten b).map (aB true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [af,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 62 18446744073709551616 32 [0xaa00aa00aa00aa00a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0a000a000a000a0008888888888888888808080808080808070707070707070705500550055005500505050505050505044444444444444443f3f3f003f3f3f003f003f003f003f0033333333000000003333000033330000330033003300330030f030f030f030f030303030303030302a2a2a2a2a2a2a2a22aa22aa22aa22aa22222222222222220f0f0f0f000000000f000f000f000f000cae0cae0cae0cae0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a00ff00cc00ff00cc00ff000000ff000000f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa0000ffcc0000ffcc,0xffffffff00000000ffffff00ffffff00ffffccccffffccccffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccffaaffaaffaaffaaff33ff00ff33ff00ff00ff00ff00ff00fcccfcccfcccfcccf8f8f8f8f8f8f8f8f2f2f2f2f2f2f2f2f0faf0faf0faf0faf0f0f0f0f0f0f0f0f0f0f0f000000000f0f0f000f0f0f000f030f030f030f030f000f000f000f000eeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeaeac0eac0eac0eac0e0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdccccccccccccccccccccccccc00000000cc00cc00cc00cc00c0c0c0c0c0c0c0c0b300b300b300b300b0b0b0b0b0b0b0b0aaaaaaaaaaaaaaaa]
def gB:=0xacacacacacacacac
def iL:List Nat:=[0,1,2]
def oO:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem gA:Bp gB iL oO:=by decide +kernel
def nJ:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kl:A iL gB nJ :=
  aX
def oN:=(BC [])
def qX:=af nJ oN
def oP:Tabs:=((Index.flatten oN).map (aB true nJ),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oQ:au true iL gB oP :=
  an (aj kl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nK:Cf iL gB oO oP 0 4 4 qX:=ab gA oQ (D _ _) (by decide +kernel)
def oR:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:Lo iL gB 3:=by
  have f2:=S nK (nx:=B []) (nl:=0) (Z gB 1) rfl rfl
  have q2:L gB 2 oR:=(f2 oR (U 2 512 []) (by decide +kernel))
  exact ad gA q2 (by decide +kernel)
def gC:=0xeefaeefaeefaeefa
def jf:List Nat:=[0,1,2,3]
def pj:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem ks:Bp gC jf pj:=by decide +kernel
def nX:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:A jf gC nX :=
  aX
def pi:=(BC [])
def rf:=af nX pi
def pl:Tabs:=((Index.flatten pi).map (aB true nX),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pm:au true jf gC pl :=
  an (aj kt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nY:Cf jf gC pj pl 0 12 4 rf:=ab ks pm (D _ _) (by decide +kernel)
def pn:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pk:Lo jf gC 4:=by
  have f3:=S nY (nx:=B []) (nl:=0) (Z gC 2) rfl rfl
  have q3:L gC 3 pn:=(f3 pn (U 2 512 []) (by decide +kernel))
  exact ad ks q3 (by decide +kernel)
def gc:=0xaac0aac0aac0aac0
def iq:List Nat:=[0,1,2,3]
def pN:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem kD:Bp gc iq pN:=by decide +kernel
def pS:List ac:=[(0xcccc,3,[0,2,3],false)]
def og:List ac:=pS
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kE:A iq gc og :=
  (show A iq gc pS from X (O (m:=0x6412) gA iK (by decide +kernel)) (aX))
def pM:=(BC (JC 16 1 0x0))
def rl:=af og pM
def pP:Tabs:=((Index.flatten pM).map (aB true og),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pQ:au true iq gc pP :=
  an (aj kE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oh:Cf iq gc pN pP 1 6 10 rl:=ab kD pQ (D _ _) (by decide +kernel)
def pR:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pO:Lo iq gc 4:=by
  have f3:=S oh (nx:=B []) (nl:=0) (Z gc 2) rfl rfl
  have q3:L gc 3 pR:=(f3 pR (U 2 512 [0x0]) (by decide +kernel))
  exact ad kD q3 (by decide +kernel)
def gD:=0xeacaeacaeacaeaca
def jX:List Nat:=[0,1,2,3]
def qh:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem kI:Bp gD jX qh:=by decide +kernel
def oq:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:A jX gD oq :=
  aX
def qg:=(BC [])
def rq:=af oq qg
def qj:Tabs:=((Index.flatten qg).map (aB true oq),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qk:au true jX gD qj :=
  an (aj kJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem os:Cf jX gD qh qj 0 9 7 rq:=ab kI qk (D _ _) (by decide +kernel)
def ql:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qi:Lo jX gD 4:=by
  have f3:=S os (nx:=B []) (nl:=0) (Z gD 2) rfl rfl
  have q3:L gD 3 ql:=(f3 ql (U 2 512 []) (by decide +kernel))
  exact ad kI q3 (by decide +kernel)
def gE:=0xeacaeac0eacaeac0
def jY:List Nat:=[0,1,2,3,4]
def qn:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem ot:Bp gE jY qn:=by decide +kernel
def ou:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:A jY gE ou :=
  aX
def qm:=(BC [])
def rs:=af ou qm
def qo:Tabs:=((Index.flatten qm).map (aB true ou),[],[],[6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qp:au true jY gE qo :=
  an (aj kK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ov:Cf jY gE qn qo 0 16 16 rs:=ab ot qp (D _ _) (by decide +kernel)
def qq:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rr:Lo jY gE 5:=by
  have f4:=S ov (nx:=B []) (nl:=0) (Z gE 3) rfl rfl
  have q4:L gE 4 qq:=(f4 qq (U 2 512 []) (by decide +kernel))
  exact ad ot q4 (by decide +kernel)
def fu:=0x1a1a1a1a1a1a1a1a
def jZ:List Nat:=[0,1,2]
def qt:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem ir:Bp fu jZ qt:=by decide +kernel
def ow:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:A jZ fu ow :=
  aX
def qr:=(BC [])
def rt:=af ow qr
def qu:Tabs:=((Index.flatten qr).map (aB true ow),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qv:au true jZ fu qu :=
  an (aj kM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gF:Cf jZ fu qt qu 0 3 5 rt:=ab ir qv (D _ _) (by decide +kernel)
def rH:bi:=K 23 0x7c9868 128 585 [0x54991a12c3e7307cfd5a0]
def kN:=F Wd 62 ((U 64 85 [0x30abe860]).take 5)
def ru:=(B kN)
def kO:=F Wd 62 (Y rH 78 64 [0xa54dcc9bc8b])
def rv:=(B kO)
def qw:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Lo jZ fu 4:=by
  have f1:=S gF (nx:=B []) (nl:=0) (Z fu 0) rfl rfl
  have q1:L fu 1 kN:=(f1 kN (U 2 512 []) (by decide +kernel))
  have e1:2 = kN.length:=by decide +kernel
  have f2:=S gF (nx:=ru) q1 e1 rfl
  have q2:L fu 2 kO:=(f2 kO (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = kO.length:=by decide +kernel
  have f3:=S gF (nx:=rv) q2 e2 rfl
  have q3:L fu 3 qw:=(f3 qw (U 4 256 [0x27]) (by decide +kernel))
  exact ad ir q3 (by decide +kernel)
def fv:=0x6a6a6a6a6a6a6a6a
def j1:List Nat:=[0,1,2]
def qy:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem gG:Bp fv j1 qy:=by decide +kernel
def ox:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:A j1 fv ox :=
  aX
def qx:=(BC [])
def rx:=af ox qx
def qz:Tabs:=((Index.flatten qx).map (aB true ox),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qA:au true j1 fv qz :=
  an (aj kP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gH:Cf j1 fv qy qz 0 4 4 rx:=ab gG qA (D _ _) (by decide +kernel)
def rI:bi:=K 15 0x7918 128 585 [0x80f9808408e726]
def kQ:=F Wd 62 ((U 64 85 [0x8e0]).take 2)
def ry:=(B kQ)
def kR:=F Wd 62 (Y rI 78 128 [0x9f9713])
def rA:=(B kR)
def qB:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:Lo j1 fv 4:=by
  have f1:=S gH (nx:=B []) (nl:=0) (Z fv 0) rfl rfl
  have q1:L fv 1 kQ:=(f1 kQ (U 2 512 []) (by decide +kernel))
  have e1:1 = kQ.length:=by decide +kernel
  have f2:=S gH (nx:=ry) q1 e1 rfl
  have q2:L fv 2 kR:=(f2 kR (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = kR.length:=by decide +kernel
  have f3:=S gH (nx:=rA) q2 e2 rfl
  have q3:L fv 3 qB:=(f3 qB (U 8 170 [0x306a]) (by decide +kernel))
  exact ad gG q3 (by decide +kernel)
def ge:=0x788078807880788
def it:List Nat:=[0,1,2,3]
def qD:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem j2:Bp ge it qD:=by decide +kernel
def qH:List ac:=[(0xaaaa,4,[1,2,3],false)]
def oz:List ac:=qH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:A it ge oz :=
  (show A it ge qH from X (O (m:=0x6421) ir kL (by decide +kernel)) (aX))
def qC:=(BC (JC 16 3 0x4714410))
def rB:=af oz qC
def qE:Tabs:=((Index.flatten qC).map (aB true oz),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qF:au true it ge qE :=
  an (aj kS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oA:Cf it ge qD qE 3 5 11 rB:=ab j2 qF (D _ _) (by decide +kernel)
def qG:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oy:Lo it ge 5:=by
  have f4:=S oA (nx:=B []) (nl:=0) (Z ge 3) rfl rfl
  have q4:L ge 4 qG:=(f4 qG (U 4 256 [0x2400]) (by decide +kernel))
  exact ad j2 q4 (by decide +kernel)
def fw:=0x1e1e1e1e1e1e1e1e
def j3:List Nat:=[0,1,2]
def qJ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem iu:Bp fw j3 qJ:=by decide +kernel
def oB:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kU:A j3 fw oB :=
  aX
def qI:=(BC [])
def rC:=af oB qI
def qK:Tabs:=((Index.flatten qI).map (aB true oB),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qL:au true j3 fw qK :=
  an (aj kU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gI:Cf j3 fw qJ qK 0 4 4 rC:=ab iu qL (D _ _) (by decide +kernel)
def rJ:bi:=K 13 0x1b18 128 585 [0xc270c7c9902b]
def kV:=F Wd 62 ((U 64 85 [0xc2b]).take 2)
def rD:=(B kV)
def kW:=F Wd 62 (Y rJ 78 64 [0x70e23e5])
def rE:=(B kW)
def qM:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Lo j3 fw 4:=by
  have f1:=S gI (nx:=B []) (nl:=0) (Z fw 0) rfl rfl
  have q1:L fw 1 kV:=(f1 kV (U 2 512 []) (by decide +kernel))
  have e1:1 = kV.length:=by decide +kernel
  have f2:=S gI (nx:=rD) q1 e1 rfl
  have q2:L fw 2 kW:=(f2 kW (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = kW.length:=by decide +kernel
  have f3:=S gI (nx:=rE) q2 e2 rfl
  have q3:L fw 3 qM:=(f3 qM (U 8 170 [0x30a1]) (by decide +kernel))
  exact ad iu q3 (by decide +kernel)
def gf:=0x7f807f807f807f8
def iv:List Nat:=[0,1,2,3]
def qO:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem j4:Bp gf iv qO:=by decide +kernel
def qS:List ac:=[(0xaaaa,4,[1,2,3],false)]
def oD:List ac:=qS
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kX:A iv gf oD :=
  (show A iv gf qS from X (O (m:=0x6421) iu kT (by decide +kernel)) (aX))
def qN:=(BC (JC 16 3 0x2212110))
def rF:=af oD qN
def qP:Tabs:=((Index.flatten qN).map (aB true oD),[],[],[3,4,5,6,7,8,9,10],[0,1,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qQ:au true iv gf qP :=
  an (aj kX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oE:Cf iv gf qO qP 3 8 8 rF:=ab j4 qQ (D _ _) (by decide +kernel)
def qR:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oC:Lo iv gf 5:=by
  have f4:=S oE (nx:=B []) (nl:=0) (Z gf 3) rfl rfl
  have q4:L gf 4 qR:=(f4 qR (U 4 256 [0x24000]) (by decide +kernel))
  exact ad j4 q4 (by decide +kernel)
def di:=0x2c2c2c2c2c2c2c2c
def fR:List Nat:=[0,1,2]
def li:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem ef:Bp di fR li:=by decide +kernel
def iM:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:A fR di iM :=
  aX
def lh:=(BC [])
def oS:=af iM lh
def lj:Tabs:=((Index.flatten lh).map (aB true iM),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nL:au true fR di lj :=
  an (aj iN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Cf fR di li lj 0 3 5 oS:=ab ef nL (D _ _) (by decide +kernel)
def qY:bi:=K 21 0x1f2164 128 585 [0x80e9718f98269cad427]
def gW:=F Wd 62 ((U 64 85 [0x309fea26]).take 5)
def oT:=(B gW)
def gX:=F Wd 62 (Y qY 78 64 [0x1526cf6d76c7])
def oU:=(B gX)
def lk:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fQ:Lo fR di 4:=by
  have f1:=S fk (nx:=B []) (nl:=0) (Z di 0) rfl rfl
  have q1:L di 1 gW:=(f1 gW (U 2 512 []) (by decide +kernel))
  have e1:2 = gW.length:=by decide +kernel
  have f2:=S fk (nx:=oT) q1 e1 rfl
  have q2:L di 2 gX:=(f2 gX (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = gX.length:=by decide +kernel
  have f3:=S fk (nx:=oU) q2 e2 rfl
  have q3:L di 3 lk:=(f3 lk (U 4 256 [0x63]) (by decide +kernel))
  exact ad ef q3 (by decide +kernel)
def cR:=0x3ec03ec03ec03ec
def ey:List Nat:=[0,1,2,3]
def lm:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem dj:Bp cR ey lm:=by decide +kernel
def lq:List ac:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
def iO:List ac:=lq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:A ey cR iO :=
  (show A ey cR lq from X (O (m:=0x6420) ir kL (by decide +kernel)) (X (O (m:=0x6421) iu kT (by decide +kernel)) (X (O (m:=0x4602) ef fQ (by decide +kernel)) (aX))))
def ll:=(BC (JC 32 6 0x11c2c2882440c100))
def oV:=af iO ll
def ln:Tabs:=((Index.flatten ll).map (aB true iO),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nM:au true ey cR ln :=
  an (aj iP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf ey cR lm ln 6 7 9 oV:=ab dj nM (D _ _) (by decide +kernel)
def q0:bi:=K 23 0x7c8e44 128 585 [0x7d3a03940d160a0699ab0]
def qZ:bi:=K 13 0x1ec0 8 1365 [0x1a3a50]
def gY:=F Wd 62 ((U 64 85 [0xd74c20]).take 4)
def oW:=(B gY)
def gZ:=F Wd 62 (Y q0 78 128 [0x278bc34bfc175fc165])
def oX:=(B gZ)
def lp:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eg:Lo ey cR 6:=by
  have f3:=S fm (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 gY:=(f3 gY (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = gY.length:=by decide +kernel
  have f4:=S fm (nx:=oW) q3 e3 rfl
  have q4:L cR 4 gZ:=(f4 gZ (U 8 170 [0x21660d048]) (by decide +kernel))
  have e4:4 = gZ.length:=by decide +kernel
  have f5:=S fm (nx:=oX) q4 e4 rfl
  have q5:L cR 5 lp:=(f5 lp (Y qZ 6 16 [0x17f6f9f8f555550c600c]) (by decide +kernel))
  exact ad dj q5 (by decide +kernel)
def dF:=0x3feac0003feac0
def ez:List Nat:=[0,1,2,3,4]
def ls:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem iQ:Bp dF ez ls:=by decide +kernel
def lw:List ac:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false)]
def iR:List ac:=lw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:A ez dF iR :=
  (show A ez dF lw from X (O (m:=0x86420) j2 oy (by decide +kernel)) (X (O (m:=0x86421) j4 oC (by decide +kernel)) (X (O (m:=0x86412) dj eg (by decide +kernel)) (aX))))
def lr:=(BC (JC 32 15 0x35c5aa2d31688b3c59a2cb1648a3c51a28b1448c100))
def oZ:=af iR lr
def lu:Tabs:=((Index.flatten lr).map (aB true iR),[],[],[6,7,9,11,13,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nN:au true ez dF lu :=
  an (aj iS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem km:Cf ez dF ls lu 15 13 19 oZ:=ab iQ nN (D _ _) (by decide +kernel)
def ra:bi:=K 31 0x6f264e48 16 1024 [0x2edcba98765431f0]
def lv:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oY:Lo ez dF 7:=by
  have f6:=S km (nx:=B []) (nl:=0) (Z dF 5) rfl rfl
  have q6:L dF 6 lv:=(f6 lv (Y ra 15 16 [0x7d76d37556517966927ffffffff1122000]) (by decide +kernel))
  exact ad iQ q6 (by decide +kernel)
def dk:=0x6e6e6e6e6e6e6e6e
def fS:List Nat:=[0,1,2]
def ly:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem bZ:Bp dk fS ly:=by decide +kernel
def iT:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:A fS dk iT :=
  aX
def lx:=(BC [])
def o0:=af iT lx
def lz:Tabs:=((Index.flatten lx).map (aB true iT),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nO:au true fS dk lz :=
  an (aj iU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf fS dk ly lz 0 5 3 o0:=ab bZ nO (D _ _) (by decide +kernel)
def rb:bi:=K 15 0x7914 128 585 [0x6078e864c8273e]
def g0:=F Wd 62 ((U 64 85 [0x99e]).take 2)
def o3:=(B g0)
def g1:=F Wd 62 (Y rb 78 64 [0xb5863])
def o4:=(B g1)
def lA:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cv:Lo fS dk 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z dk 0) rfl rfl
  have q1:L dk 1 g0:=(f1 g0 (U 2 512 []) (by decide +kernel))
  have e1:1 = g0.length:=by decide +kernel
  have f2:=S fn (nx:=o3) q1 e1 rfl
  have q2:L dk 2 g1:=(f2 g1 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = g1.length:=by decide +kernel
  have f3:=S fn (nx:=o4) q2 e2 rfl
  have q3:L dk 3 lA:=(f3 lA (U 4 256 [0xb1]) (by decide +kernel))
  exact ad bZ q3 (by decide +kernel)
def dl:=0x3e3e3e3e3e3e3e3e
def fU:List Nat:=[0,1,2]
def lC:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem fT:Bp dl fU lC:=by decide +kernel
def iW:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:A fU dl iW :=
  aX
def lB:=(BC [])
def o5:=af iW lB
def lD:Tabs:=((Index.flatten lB).map (aB true iW),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nP:au true fU dl lD :=
  an (aj iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf fU dl lC lD 0 5 3 o5:=ab fT nP (D _ _) (by decide +kernel)
def rc:bi:=K 15 0x7914 128 585 [0x64ad0064cc273e]
def g2:=F Wd 62 ((U 64 85 [0xca6]).take 2)
def o6:=(B g2)
def g3:=F Wd 62 (Y rc 78 64 [0xce893])
def o7:=(B g3)
def lE:=F Wd 62 ((U 64 85 [0x309a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:Lo fU dl 4:=by
  have f1:=S fp (nx:=B []) (nl:=0) (Z dl 0) rfl rfl
  have q1:L dl 1 g2:=(f1 g2 (U 2 512 []) (by decide +kernel))
  have e1:1 = g2.length:=by decide +kernel
  have f2:=S fp (nx:=o6) q1 e1 rfl
  have q2:L dl 2 g3:=(f2 g3 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = g3.length:=by decide +kernel
  have f3:=S fp (nx:=o7) q2 e2 rfl
  have q3:L dl 3 lE:=(f3 lE (U 4 256 [0x39]) (by decide +kernel))
  exact ad fT q3 (by decide +kernel)
def cS:=0x3cec3cec3cec3cec
def eA:List Nat:=[0,1,2,3]
def lG:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem g4:Bp cS eA lG:=by decide +kernel
def lK:List ac:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false)]
def iY:List ac:=lK
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:A eA cS iY :=
  (show A eA cS lK from X (O (m:=0x6420) gG j0 (by decide +kernel)) (X (O (m:=0x6421) bZ cv (by decide +kernel)) (X (O (m:=0x6142) fT iV (by decide +kernel)) (aX))))
def lF:=(BC (JC 32 6 0x1092cc84a404c008))
def o8:=af iY lF
def lI:Tabs:=((Index.flatten lF).map (aB true iY),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nQ:au true eA cS lI :=
  an (aj iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fq:Cf eA cS lG lI 6 9 7 o8:=ab g4 nQ (D _ _) (by decide +kernel)
def re:bi:=K 23 0x7c8b24 128 585 [0x7d39fb860816a42209aa6]
def rd:bi:=K 13 0x1ec0 8 1365 [0x1a3a50]
def g5:=F Wd 62 ((U 64 85 [0xd6d9a0]).take 4)
def o9:=(B g5)
def g6:=F Wd 62 (Y re 78 64 [0x13ccbcc4dfccb1fcca1])
def pc:=(B g6)
def lJ:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lH:Lo eA cS 6:=by
  have f3:=S fq (nx:=B []) (nl:=0) (Z cS 2) rfl rfl
  have q3:L cS 3 g5:=(f3 g5 (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = g5.length:=by decide +kernel
  have f4:=S fq (nx:=o9) q3 e3 rfl
  have q4:L cS 4 g6:=(f4 g6 (U 8 170 [0x219045c88]) (by decide +kernel))
  have e4:4 = g6.length:=by decide +kernel
  have f5:=S fq (nx:=pc) q4 e4 rfl
  have q5:L cS 5 lJ:=(f5 lJ (Y rd 6 16 [0xaaabfb7cfc7aa980230]) (by decide +kernel))
  exact ad g4 q5 (by decide +kernel)
def dG:=0x2ac02ac02ac02ac0
def eC:List Nat:=[0,1,2,3]
def lM:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem eB:Bp dG eC lM:=by decide +kernel
def lP:List ac:=[(0xcccc,4,[0,2,3],false)]
def i0:List ac:=lP
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:A eC dG i0 :=
  (show A eC dG lP from X (O (m:=0x6412) ef fQ (by decide +kernel)) (aX))
def lL:=(BC (JC 16 3 0x4314010))
def pd:=af i0 lL
def lN:Tabs:=((Index.flatten lL).map (aB true i0),[],[],[6,7,9,11,13],[0,1,2,3,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nS:au true eC dG lN :=
  an (aj i3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kn:Cf eC dG lM lN 3 5 11 pd:=ab eB nS (D _ _) (by decide +kernel)
def lO:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:Lo eC dG 5:=by
  have f4:=S kn (nx:=B []) (nl:=0) (Z dG 3) rfl rfl
  have q4:L dG 4 lO:=(f4 lO (U 4 256 [0x9]) (by decide +kernel))
  exact ad eB q4 (by decide +kernel)
def dH:=0x2acc2acc2acc2acc
def eD:List Nat:=[0,1,2,3]
def lR:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem fV:Bp dH eD lR:=by decide +kernel
def lU:List ac:=[(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
def i5:List ac:=lU
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i6:A eD dH i5 :=
  (show A eD dH lU from X (O (m:=0x4621) bZ cv (by decide +kernel)) (X (O (m:=0x6042) gA iK (by decide +kernel)) (aX)))
def lQ:=(BC (JC 16 4 0x46142108))
def pe:=af i5 lQ
def lS:Tabs:=((Index.flatten lQ).map (aB true i5),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nU:au true eD dH lS :=
  an (aj i6 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ko:Cf eD dH lR lS 4 7 9 pe:=ab fV nU (D _ _) (by decide +kernel)
def lT:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i4:Lo eD dH 5:=by
  have f4:=S ko (nx:=B []) (nl:=0) (Z dH 3) rfl rfl
  have q4:L dH 4 lT:=(f4 lT (U 4 256 [0xc854]) (by decide +kernel))
  exact ad fV q4 (by decide +kernel)
def dI:=0xafc0afc0afc0afc
def eE:List Nat:=[0,1,2,3]
def lW:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem fW:Bp dI eE lW:=by decide +kernel
def lZ:List ac:=[(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def i8:List ac:=lZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:A eE dI i8 :=
  (show A eE dI lZ from X (O (m:=0x6421) fT iV (by decide +kernel)) (X (O (m:=0x6042) gA iK (by decide +kernel)) (aX)))
def lV:=(BC (JC 16 4 0x42141108))
def pf:=af i8 lV
def lX:Tabs:=((Index.flatten lV).map (aB true i8),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nV:au true eE dI lX :=
  an (aj i9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kp:Cf eE dI lW lX 4 8 8 pf:=ab fW nV (D _ _) (by decide +kernel)
def lY:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:Lo eE dI 5:=by
  have f4:=S kp (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 lY:=(f4 lY (U 4 256 [0xe050]) (by decide +kernel))
  exact ad fW q4 (by decide +kernel)
def dJ:=0xaaaf0c00aaaf0c0
def eF:List Nat:=[0,1,2,3,4]
def l3:List (Nat × Nat × Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,4,12),(4,1,17)]
theorem jc:Bp dJ eF l3:=by decide +kernel
def l6:List ac:=[(0xaaaaaaaa,6,[1,4,2,3],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0x33003300,4,[0,2,4],false)]
def jd:List ac:=l6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:A eF dJ jd :=
  (show A eF dJ l6 from X (O (m:=0x48621) g4 lH (by decide +kernel)) (X (O (m:=0x86402) eB g7 (by decide +kernel)) (X (O (m:=0x86412) fV i4 (by decide +kernel)) (X (O (m:=0x86142) fW i7 (by decide +kernel)) (X (O (m:=0x80642) kD pO (by decide +kernel)) (X (O (m:=0x61402) ef fQ (by decide +kernel)) (aX)))))))
def l0:=(BC (JC 64 6 0x400a18808))
def ph:=af jd l0
def l4:Tabs:=((Index.flatten l0).map (aB true jd),[],[],[6,7,12,13,14,15,17,19,21,23,25,27],[0,1,2,3,4,5,8,9,10,11,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nW:au true eF dJ l4 :=
  an (aj je (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kq:Cf eF dJ l3 l4 6 12 20 ph:=ab jc nW (D _ _) (by decide +kernel)
def l5:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pg:Lo eF dJ 7:=by
  have f6:=S kq (nx:=B []) (nl:=0) (Z dJ 5) rfl rfl
  have q6:L dJ 6 l5:=(f6 l5 (U 8 170 [0x1965248a4910050081414000249242d9492000]) (by decide +kernel))
  exact ad jc q6 (by decide +kernel)
def dK:=0x1aaa1aaa1aaa1aaa
def eG:List Nat:=[0,1,2,3]
def l8:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
theorem fX:Bp dK eG l8:=by decide +kernel
def md:List ac:=[(0xf0f0,4,[0,1,3],false)]
def jh:List ac:=md
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:A eG dK jh :=
  (show A eG dK md from X (O (m:=0x6142) ir kL (by decide +kernel)) (aX))
def l7:=(BC (JC 16 5 0x4714412312110))
def po:=af jh l7
def l9:Tabs:=((Index.flatten l7).map (aB true jh),[],[],[1,3,5,7,9,11,12],[0,2,4,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nZ:au true eG dK l9 :=
  an (aj ji (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ku:Cf eG dK l8 l9 5 7 9 po:=ab fX nZ (D _ _) (by decide +kernel)
def mc:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jg:Lo eG dK 5:=by
  have f4:=S ku (nx:=B []) (nl:=0) (Z dK 3) rfl rfl
  have q4:L dK 4 mc:=(f4 mc (U 8 170 [0x23011]) (by decide +kernel))
  exact ad fX q4 (by decide +kernel)
def dL:=0x1eee1eee1eee1eee
def eH:List Nat:=[0,1,2,3]
def mf:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem fY:Bp dL eH mf:=by decide +kernel
def mi:List ac:=[(0xf0f0,4,[0,1,3],false)]
def jk:List ac:=mi
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jl:A eH dL jk :=
  (show A eH dL mi from X (O (m:=0x6142) iu kT (by decide +kernel)) (aX))
def me:=(BC (JC 16 4 0x2312210211))
def pq:=af jk me
def mg:Tabs:=((Index.flatten me).map (aB true jk),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5:au true eH dL mg :=
  an (aj jl (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kv:Cf eH dL mf mg 4 10 6 pq:=ab fY n5 (D _ _) (by decide +kernel)
def mh:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jj:Lo eH dL 5:=by
  have f4:=S kv (nx:=B []) (nl:=0) (Z dL 3) rfl rfl
  have q4:L dL 4 mh:=(f4 mh (U 4 256 [0x55780]) (by decide +kernel))
  exact ad fY q4 (by decide +kernel)
def dM:=0x3ececec03ececec
def eI:List Nat:=[0,1,2,3,4]
def mk:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,16,24),(4,8,24)]
theorem jm:Bp dM eI mk:=by decide +kernel
def mn:List ac:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0xff00ff00,6,[0,1,2,4],false)]
def jn:List ac:=mn
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:A eI dM jn :=
  (show A eI dM mn from X (O (m:=0x86420) fX jg (by decide +kernel)) (X (O (m:=0x86421) fY jj (by decide +kernel)) (X (O (m:=0x64802) eB g7 (by decide +kernel)) (X (O (m:=0x81642) dj eg (by decide +kernel)) (aX)))))
def mj:=(BC (JC 32 8 0x6bcb565a72d19c4100))
def pu:=af jn mj
def ml:Tabs:=((Index.flatten mj).map (aB true jn),[],[],[2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,8,9,12,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6:au true eI dM ml :=
  an (aj jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:Cf eI dM mk ml 8 17 15 pu:=ab jm n6 (D _ _) (by decide +kernel)
def rg:bi:=K 17 0x19724 16 1024 [0x23765418]
def mm:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pt:Lo eI dM 7:=by
  have f6:=S kx (nx:=B []) (nl:=0) (Z dM 5) rfl rfl
  have q6:L dM 6 mm:=(f6 mm (Y rg 8 8 [0x6aaaae3284aa5555555ffff8ffff8f]) (by decide +kernel))
  exact ad jm q6 (by decide +kernel)
def cB:=0x6ac86ac86ac86ac8
def eJ:List Nat:=[0,1,2,3]
def mq:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem g8:Bp cB eJ mq:=by decide +kernel
def mv:List ac:=[(0xaaaa,4,[1,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f0,4,[1,0,3],false),(0xff00,4,[0,1,2],false)]
def jp:List ac:=mv
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jq:A eJ cB jp :=
  (show A eJ cB mv from X (O (m:=0x4621) bZ cv (by decide +kernel)) (X (O (m:=0x6412) bZ cv (by decide +kernel)) (X (O (m:=0x6124) gG j0 (by decide +kernel)) (X (O (m:=0x1642) gG j0 (by decide +kernel)) (aX)))))
def mo:=(BC (JC 32 14 0x11128d9424a2051a2899404a24710421050020))
def pv:=af jp mo
def mt:Tabs:=((Index.flatten mo).map (aB true jp),[],[[],[0,2]],[3,6,7,9,11,13,14],[0,1,2,4,5,8,10,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7:au true eJ cB mt :=
  an (aj jq (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem d3:Cf eJ cB mq mt 14 7 9 pv:=ab g8 n7 (D _ _) (by decide +kernel)
def n8:bi:=K 53 0x1cea5919b92724 128 585 [0x9981f7f3a0c04470d1940f9aa32840488587470d0e0611b]
def rh:bi:=K 29 0x1e705b84 16 1024 [0x54ba93e06dc2871]
def g9:=F Wd 62 (Y n8 78 128 [0x2fe5398dce833f5f9db56038cff58dcd4cff68])
def pw:=(B g9)
def hA:=F Wd 62 (Y n8 78 128 [0x2e4f570f87b97c2264f9b5f3d4b941fe8327eabe18b93e42e4fd57c3d327cb4c9faaf878c9f2c64f9a3387c36f2508])
def px:=(B hA)
def hD:=F Wd 62 (Y n8 78 128 [0x53939ca0f9ee4f91327c833e48])
def py:=(B hD)
def mu:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mr:Lo eJ cB 7:=by
  have f3:=S d3 (nx:=B []) (nl:=0) (Z cB 2) rfl rfl
  have q3:L cB 3 g9:=(f3 g9 (U 16 128 [0x60618766]) (by decide +kernel))
  have e3:9 = g9.length:=by decide +kernel
  have f4:=S d3 (nx:=pw) q3 e3 rfl
  have q4:L cB 4 hA:=(f4 hA (U 32 102 [0x538003183598046086870c83b38500c814ef14673d2a7d1cc6000a70e464410730ca212401f2380a489210ad0840501489894bd2c]) (by decide +kernel))
  have e4:21 = hA.length:=by decide +kernel
  have f5:=S d3 (nx:=px) q4 e4 rfl
  have q5:L cB 5 hD:=(f5 hD (Y rh 14 64 [0xe538d58bbbcd299dedf12391030b6555536d5b98eb4311737cefb53d54ffbcd4e99b4ce67838a74dae34756bff7ac2eed351f672becf506aaabfd7ebffefbfbe,0x5fdddddffa747dd3993cdf896db91679cfc898f8d195d9bfea]) (by decide +kernel))
  have e5:6 = hD.length:=by decide +kernel
  have f6:=S d3 (nx:=py) q5 e5 rfl
  have q6:L cB 6 mu:=(f6 mu (U 32 102 [0x21493194761d083be00e282320101000c0f]) (by decide +kernel))
  exact ad g8 q6 (by decide +kernel)
def dN:=0x1aba1aba1aba1aba
def eK:List Nat:=[0,1,2,3]
def mx:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
theorem fZ:Bp dN eK mx:=by decide +kernel
def mB:List ac:=[(0x3333,4,[0,2,3],false),(0xf0f0,3,[3,1,0],true)]
def js:List ac:=mB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:A eK dN js :=
  (show A eK dN mB from X (O (m:=0x6402) bZ cv (by decide +kernel)) (X (O (m:=0x2146) gA iK (by decide +kernel)) (aX)))
def mw:=(BC (JC 16 4 0x84214010))
def pz:=af js mw
def my:Tabs:=((Index.flatten mw).map (aB true js),[],[],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9:au true eK dN my :=
  an (aj jt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:Cf eK dN mx my 4 8 8 pz:=ab fZ n9 (D _ _) (by decide +kernel)
def mA:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:Lo eK dN 5:=by
  have f4:=S ky (nx:=B []) (nl:=0) (Z dN 3) rfl rfl
  have q4:L dN 4 mA:=(f4 mA (U 4 256 [0xff90]) (by decide +kernel))
  exact ad fZ q4 (by decide +kernel)
def cT:=0x78a078a078a078a
def eL:List Nat:=[0,1,2,3]
def mD:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem f0:Bp cT eL mD:=by decide +kernel
def mG:List ac:=[(0xaaaa,3,[3,2,1],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
def jv:List ac:=mG
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:A eL cT jv :=
  (show A eL cT mG from X (O (m:=0x2461) gA iK (by decide +kernel)) (X (O (m:=0x6412) ir kL (by decide +kernel)) (X (O (m:=0x4062) bZ cv (by decide +kernel)) (aX))))
def mC:=(BC (JC 32 4 0x8204500))
def pA:=af jv mC
def mE:Tabs:=((Index.flatten mC).map (aB true jv),[],[[]],[1,3,7,8,9,10],[0,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oa:au true eL cT mE :=
  an (aj jw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fr:Cf eL cT mD mE 4 6 10 pA:=ab f0 oa (D _ _) (by decide +kernel)
def pB:bi:=K 19 0x7a298 128 585 [0xdb33ec10019cf9335]
def hF:=F Wd 62 (Y pB 78 64 [0x4bdfc3f9])
def pC:=(B hF)
def hG:=F Wd 62 (Y pB 78 64 [0x2354f877f0d59])
def pD:=(B hG)
def mF:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:Lo eL cT 6:=by
  have f3:=S fr (nx:=B []) (nl:=0) (Z cT 2) rfl rfl
  have q3:L cT 3 hF:=(f3 hF (U 2 512 []) (by decide +kernel))
  have e3:2 = hF.length:=by decide +kernel
  have f4:=S fr (nx:=pC) q3 e3 rfl
  have q4:L cT 4 hG:=(f4 hG (U 8 170 [0x4082a0c]) (by decide +kernel))
  have e4:3 = hG.length:=by decide +kernel
  have f5:=S fr (nx:=pD) q4 e4 rfl
  have q5:L cT 5 mF:=(f5 mF (U 8 170 [0x1b6c925b6c41830c1229]) (by decide +kernel))
  exact ad f0 q5 (by decide +kernel)
def dO:=0x7888a8807888a88
def eM:List Nat:=[0,1,2,3,4]
def mI:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,9,13),(3,1,9),(4,8,24)]
theorem jx:Bp dO eM mI:=by decide +kernel
def mL:List ac:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,7,[0,3,4,1],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
def jy:List ac:=mL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:A eM dO jy :=
  (show A eM dO mL from X (O (m:=0x86421) fZ jr (by decide +kernel)) (X (O (m:=0x86412) fX jg (by decide +kernel)) (X (O (m:=0x64082) g8 mr (by decide +kernel)) (X (O (m:=0x81642) f0 ju (by decide +kernel)) (X (O (m:=0x18642) j2 oy (by decide +kernel)) (aX))))))
def mH:=(BC (JC 64 9 0x1a11404506245811620008))
def pF:=af jy mH
def mJ:Tabs:=((Index.flatten mH).map (aB true jy),[],[],[3,7,9,11,15,19,23,24,25,26],[0,1,2,4,5,6,8,10,12,13,14,16,17,18,20,21,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ob:au true eM dO mJ :=
  an (aj jz (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:Cf eM dO mI mJ 9 10 22 pF:=ab jx ob (D _ _) (by decide +kernel)
def ri:bi:=K 19 0x6b898 16 1024 [0x3275498610]
def mK:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pE:Lo eM dO 8:=by
  have f7:=S kA (nx:=B []) (nl:=0) (Z dO 6) rfl rfl
  have q7:L dO 7 mK:=(f7 mK (Y ri 9 16 [0x1fb7f5bbffca04ccc656f2b5acb264129]) (by decide +kernel))
  exact ad jx q7 (by decide +kernel)
def dP:=0x1efe1efe1efe1efe
def eN:List Nat:=[0,1,2,3]
def mN:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem ga:Bp dP eN mN:=by decide +kernel
def mQ:List ac:=[(0x5555,4,[1,2,3],false)]
def jB:List ac:=mQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jC:A eN dP jB :=
  (show A eN dP mQ from X (O (m:=0x6420) bZ cv (by decide +kernel)) (aX))
def mM:=(BC (JC 16 3 0x4614410))
def pG:=af jB mM
def mO:Tabs:=((Index.flatten mM).map (aB true jB),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oc:au true eN dP mO :=
  an (aj jC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:Cf eN dP mN mO 3 11 5 pG:=ab ga oc (D _ _) (by decide +kernel)
def mP:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:Lo eN dP 5:=by
  have f4:=S kB (nx:=B []) (nl:=0) (Z dP 3) rfl rfl
  have q4:L dP 4 mP:=(f4 mP (U 4 256 [0x2400]) (by decide +kernel))
  exact ad ga q4 (by decide +kernel)
def cU:=0x7fa07fa07fa07fa
def eO:List Nat:=[0,1,2,3]
def mS:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
theorem gb:Bp cU eO mS:=by decide +kernel
def mV:List ac:=[(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,3,1],false)]
def jE:List ac:=mV
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jF:A eO cU jE :=
  (show A eO cU mV from X (O (m:=0x6402) fT iV (by decide +kernel)) (X (O (m:=0x6412) iu kT (by decide +kernel)) (X (O (m:=0x4062) bZ cv (by decide +kernel)) (aX))))
def mR:=(BC (JC 32 6 0x1082ca842410a010))
def pH:=af jE mR
def mT:Tabs:=((Index.flatten mR).map (aB true jE),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem od:au true eO cU mT :=
  an (aj jF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fs:Cf eO cU mS mT 6 9 7 pH:=ab gb od (D _ _) (by decide +kernel)
def rk:bi:=K 21 0x1d4b24 128 585 [0x81f4e6ec189f3005aa6]
def rj:bi:=K 13 0x1ec0 8 1365 [0x1a3a88]
def hH:=F Wd 62 ((U 64 85 [0xd719a0]).take 4)
def pI:=(B hH)
def hJ:=F Wd 62 (Y rk 78 64 [0x11d4f753a6ea78dd4e1])
def pJ:=(B hJ)
def mU:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:Lo eO cU 6:=by
  have f3:=S fs (nx:=B []) (nl:=0) (Z cU 2) rfl rfl
  have q3:L cU 3 hH:=(f3 hH (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = hH.length:=by decide +kernel
  have f4:=S fs (nx:=pI) q3 e3 rfl
  have q4:L cU 4 hJ:=(f4 hJ (U 8 170 [0x45a25518a]) (by decide +kernel))
  have e4:4 = hJ.length:=by decide +kernel
  have f5:=S fs (nx:=pJ) q4 e4 rfl
  have q5:L cU 5 mU:=(f5 mU (Y rj 6 16 [0x41aaa03fb7cfc780b55]) (by decide +kernel))
  exact ad gb q5 (by decide +kernel)
def dQ:=0x7f8faf807f8faf8
def eP:List Nat:=[0,1,2,3,4]
def mX:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,8,24)]
theorem jG:Bp dQ eP mX:=by decide +kernel
def m5:List ac:=[(0x11111111,4,[2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,5,[0,2,3,4],false),(0xf0f0f0f,7,[0,3,4,1],false),(0xff00ff00,6,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
def jH:List ac:=m5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jI:A eP dQ jH :=
  (show A eP dQ m5 from X (O (m:=0x64200) gG j0 (by decide +kernel)) (X (O (m:=0x86421) ga jA (by decide +kernel)) (X (O (m:=0x86402) g4 lH (by decide +kernel)) (X (O (m:=0x86412) fY jj (by decide +kernel)) (X (O (m:=0x64082) g8 mr (by decide +kernel)) (X (O (m:=0x81642) gb jD (by decide +kernel)) (X (O (m:=0x18642) j4 oC (by decide +kernel)) (aX))))))))
def mW:=(BC (JC 64 8 0x818a1400c28608))
def pL:=af jH mW
def mY:Tabs:=((Index.flatten mW).map (aB true jH),[],[],[3,4,5,6,7,9,11,12,13,14,15,19,20,21,22,23,24,25,26],[0,1,2,8,10,16,17,18,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oe:au true eP dQ mY :=
  an (aj jI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:Cf eP dQ mX mY 8 19 13 pL:=ab jG oe (D _ _) (by decide +kernel)
def mZ:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pK:Lo eP dQ 8:=by
  have f7:=S kC (nx:=B []) (nl:=0) (Z dQ 6) rfl rfl
  have q7:L dQ 7 mZ:=(f7 mZ (U 8 170 [0x49b4bb7d248b30a28d9cc0c40821e710622c]) (by decide +kernel))
  exact ad jG q7 (by decide +kernel)
def eh:=0xa8aca8aca8aca8ac
def gd:List Nat:=[0,1,2,3]
def m7:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem hK:Bp eh gd m7:=by decide +kernel
def jJ:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:A gd eh jJ :=
  aX
def m6:=(BC [])
def pT:=af jJ m6
def m9:Tabs:=((Index.flatten m6).map (aB true jJ),[],[],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oi:au true gd eh m9 :=
  an (aj jK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Cf gd eh m7 m9 0 7 9 pT:=ab hK oi (D _ _) (by decide +kernel)
def na:=F Wd 62 ((U 64 85 [0xd709a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m8:Lo gd eh 4:=by
  have f3:=S kF (nx:=B []) (nl:=0) (Z eh 2) rfl rfl
  have q3:L eh 3 na:=(f3 na (U 2 512 []) (by decide +kernel))
  exact ad hK q3 (by decide +kernel)
def co:=0x3feacc003feacc
def eQ:List Nat:=[0,1,2,3,4]
def nf:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,0,16)]
theorem jL:Bp co eQ nf:=by decide +kernel
def ni:List ac:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x3030303,4,[0,4,3],false),(0xcccccccc,4,[4,3,2,0],true),(0xf0f0f0f,5,[0,1,4,3],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0x550055,4,[1,4,2],false),(0xffff,4,[1,0,3,2],false)]
def jM:List ac:=ni
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:A eQ co jM :=
  (show A eQ co ni from X (O (m:=0x86420) f0 ju (by decide +kernel)) (X (O (m:=0x86421) gb jD (by decide +kernel)) (X (O (m:=0x46002) ef fQ (by decide +kernel)) (X (O (m:=0x24618) hK m8 (by decide +kernel)) (X (O (m:=0x68042) fW i7 (by decide +kernel)) (X (O (m:=0x86142) dj eg (by decide +kernel)) (X (O (m:=0x40620) bZ cv (by decide +kernel)) (X (O (m:=0x6824) kI qi (by decide +kernel)) (aX)))))))))
def ne:=(IC 16 (BC (JC 64 16 0x4585066850480a658480120250310188922248e18c20)) (IC 16 (BC (JC 64 16 0x84692913169a5a4963258c18b61098496105169412686246c91a161202984802)) (BC (JC 64 2 0x6ba51b1))))
def pV:=af jM ne
def ng:Tabs:=((Index.flatten ne).map (aB true jM),[],[[]],[2,3,6,7,9,11,13,14,15,16,17,18,19,20,21],[0,1,4,5,8,10,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oj:au true eQ co ng :=
  an (aj jN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cJ:Cf eQ co nf ng 34 15 17 pV:=ab jL oj (D _ _) (by decide +kernel)
def ok:bi:=K 49 0x1dc98a7517264 128 585 [0x3a80fddb808002b57cc11bc9d0d3208505b2e527ca92]
def pX:bi:=K 69 0x1f720d9c9917e4c644 64 682 [0x840a1e13e20432c981f79b6995950024d234c18575c61745410e]
def hL:=F Wd 62 ((U 64 85 [0x3aa45]).take 3)
def pY:=(B hL)
def hO:=F Wd 62 ((U 64 85 [0xea37c5]).take 4)
def pZ:=(B hO)
def hR:=F Wd 62 (Y ok 78 64 [0xfaa413ef41cfbd13])
def p4:=(B hR)
def hS:=F Wd 62 (Y ok 78 128 [0xfa28f76f484dd7d8e5deedeae93e8a839f574ce7d1513])
def p5:=(B hS)
def hU:=F Wd 62 (Y ok 78 128 [0xd86aff1cba29bf5749f454027d1533])
def p6:=(B hU)
def nh:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pU:Lo eQ co 8:=by
  have f2:=S cJ (nx:=B []) (nl:=0) (Z co 1) rfl rfl
  have q2:L co 2 hL:=(f2 hL (U 2 512 []) (by decide +kernel))
  have e2:1 = hL.length:=by decide +kernel
  have f3:=S cJ (nx:=pY) q2 e2 rfl
  have q3:L co 3 hO:=(f3 hO (U 64 85 [0x22]) (by decide +kernel))
  have e3:1 = hO.length:=by decide +kernel
  have f4:=S cJ (nx:=pZ) q3 e3 rfl
  have q4:L co 4 hR:=(f4 hR (U 64 85 [0x4e2]) (by decide +kernel))
  have e4:3 = hR.length:=by decide +kernel
  have f5:=S cJ (nx:=p4) q4 e4 rfl
  have q5:L co 5 hS:=(f5 hS (U 64 85 [0x10181f7824a30823cf3d045140f3e20823422cb2c830208820b2ce0a400922364110e088262101]) (by decide +kernel))
  have e5:8 = hS.length:=by decide +kernel
  have f6:=S cJ (nx:=p5) q5 e5 rfl
  have q6:L co 6 hU:=(f6 hU (Y pX 34 64 [0x1d660b13a736dd1bfe57fc013bc1004cf7c92492495c2556ffaaafd5fffedff56be4924ed55ba4b8bb3a9789a448d375115af74be37dd6f75e9d4215adeec3dd,0x2deeebd68710a1a1cc101c95e3636db6f6376e48f4d24318d56c11f4ee7d14e62c593289ed9a4863170a1553b5a67]) (by decide +kernel))
  have e6:6 = hU.length:=by decide +kernel
  have f7:=S cJ (nx:=p6) q6 e6 rfl
  have q7:L co 7 nh:=(f7 nh (Y pX 34 64 [0x62773bb42859431b84ce0c2576511247315ee21c36ebd97061c3]) (by decide +kernel))
  exact ad jL q7 (by decide +kernel)
def dR:=0x3ecefec03ecefec
def eR:List Nat:=[0,1,2,3,4]
def nm:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
theorem jO:Bp dR eR nm:=by decide +kernel
def nq:List ac:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,3,4,2],false),(0x5050505,4,[1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff,4,[1,0,3,2],false),(0xffff0000,6,[0,1,2,3],false)]
def jP:List ac:=nq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jQ:A eR dR jP :=
  (show A eR dR nq from X (O (m:=0x86420) fZ jr (by decide +kernel)) (X (O (m:=0x86421) ga jA (by decide +kernel)) (X (O (m:=0x64802) fV i4 (by decide +kernel)) (X (O (m:=0x64020) bZ cv (by decide +kernel)) (X (O (m:=0x21468) hK m8 (by decide +kernel)) (X (O (m:=0x6824) ks pk (by decide +kernel)) (X (O (m:=0x18642) dj eg (by decide +kernel)) (aX))))))))
def nj:=(BC (JC 64 7 0x30620010a08))
def p8:=af jP nj
def nn:Tabs:=((Index.flatten nj).map (aB true jP),[],[],[2,3,5,6,7,8,9,10,11,13,14,15,18,19,21,22,23,24,25],[0,1,4,12,16,17,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ol:au true eR dR nn :=
  an (aj jQ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf eR dR nm nn 7 19 13 p8:=ab jO ol (D _ _) (by decide +kernel)
def np:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p7:Lo eR dR 7:=by
  have f6:=S kG (nx:=B []) (nl:=0) (Z dR 5) rfl rfl
  have q6:L dR 6 np:=(f6 np (U 8 170 [0x3b4c4da6c94a454892492201000000602000]) (by decide +kernel))
  exact ad jO q6 (by decide +kernel)
def dS:=0xeeef0000eeef000
def eS:List Nat:=[0,1,2,3,4]
def ns:List (Nat × Nat × Nat):=[(0,16,17),(1,16,18),(2,8,12),(3,4,12),(4,1,17)]
theorem jR:Bp dS eS ns:=by decide +kernel
def nw:List ac:=[(0x55555555,5,[1,2,3,4],false)]
def jS:List ac:=nw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jT:A eS dS jS :=
  (show A eS dS nw from X (O (m:=0x86420) eB g7 (by decide +kernel)) (aX))
def nr:=(BC (JC 16 6 0x4714616316014410))
def qa:=af jS nr
def nt:Tabs:=((Index.flatten nr).map (aB true jS),[],[],[12,13,14,15,17,18,19,21,22,23,25,26,27],[0,1,2,3,4,5,6,7,8,9,10,11,16,20,24,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem om:au true eS dS nt :=
  an (aj jT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Cf eS dS ns nt 6 13 19 qa:=ab jR om (D _ _) (by decide +kernel)
def nu:=F Wd 62 ((U 64 85 [0x3ad709a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p9:Lo eS dS 6:=by
  have f5:=S kH (nx:=B []) (nl:=0) (Z dS 4) rfl rfl
  have q5:L dS 5 nu:=(f5 nu (U 8 170 [0x2c24b400000]) (by decide +kernel))
  exact ad jR q5 (by decide +kernel)
def cc:=0x5747fccc5a0af000
def dm:List Nat:=[0,1,2,3,4,5]
def nz:List (Nat × Nat × Nat):=[(0,16,17),(1,32,34),(2,8,12),(3,4,12),(4,1,17),(5,2,34)]
theorem jU:Bp cc dm nz:=by decide +kernel
def nC:List ac:=[(0x5555555555555555,5,[5,3,2,1,4],false),(0xaaaaaaaaaaaaaaaa,7,[3,1,5,2,4],false),(0x3333333333333333,7,[3,5,4,0,2],false),(0xcccccccccccccccc,7,[3,5,2,0,4],false),(0xff00ff00ff00ff,8,[5,1,2,4,0],false),(0xff00ff00ff00ff00,8,[5,1,2,4,0],false),(0xffff0000ffff0000,8,[3,5,1,2,0],false),(0x33333333,5,[3,0,4,2],false)]
def nD:List ac:=[(0xffffffff00000000,7,[3,1,2,4,0],false),(0x1111111111111111,4,[3,4,5,2],false),(0x8888888888888888,6,[3,5,2,4],false),(0xa000a000a000a,4,[4,1,5],false),(0xaa00aa00aa00aa,5,[1,5,2,4],false),(0xaa00aa00aa00aa00,5,[1,5,2,4],false),(0x5555000055550000,4,[5,3,2,1],false),(0x5555555500000000,4,[1,3,4,2],false)]
def nE:List ac:=[(0xaaaaaaaa00000000,6,[3,1,2,4],false),(0xcc00cc00cc00cc,5,[5,2,0,4],false),(0xcc00cc00cc00cc00,5,[2,5,0,4],false),(0x3333000033330000,5,[3,5,0,2],false),(0xcccc0000cccc0000,6,[3,5,2,0],false),(0x3333333300000000,5,[3,4,0,2],false),(0xf0000000f0000,4,[0,5,1],false),(0xf0f0f0f00f0f0f0f,6,[1,3,0,4,2],false)]
def nF:List ac:=[(0xf000f00000000,4,[1,4,0],false),(0xff000000ff0000,6,[5,1,2,0],false),(0xff000000ff000000,6,[5,1,2,0],false),(0xff00ff00000000,5,[1,2,4,0],false),(0xff00ff0000000000,5,[1,2,4,0],false),(0x33330000,4,[3,0,2],false)]
def jV:List ac:=((nC ++ nD) ++ (nE ++ nF))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:A dm cc jV :=
  (fG (fG (show A dm cc nC from X (O (m:=0x2a4680) ot rr (by decide +kernel)) (X (O (m:=0x6a2841) iQ oY (by decide +kernel)) (X (O (m:=0x462a08) jc pg (by decide +kernel)) (X (O (m:=0x4a2618) jm pt (by decide +kernel)) (X (O (m:=0x28064a) jx pE (by decide +kernel)) (X (O (m:=0x28164a) jG pK (by decide +kernel)) (X (O (m:=0x41286a) jL pU (by decide +kernel)) (X (O (m:=0x62804) eB g7 (by decide +kernel)) (aX))))))))) (show A dm cc nD from X (O (m:=0x18264a) jO p7 (by decide +kernel)) (X (O (m:=0x642800) kD pO (by decide +kernel)) (X (O (m:=0x482611) dj eg (by decide +kernel)) (X (O (m:=0x620041) gG j0 (by decide +kernel)) (X (O (m:=0x480621) j2 oy (by decide +kernel)) (X (O (m:=0x481621) j4 oC (by decide +kernel)) (X (O (m:=0x214680) kI qi (by decide +kernel)) (X (O (m:=0x164820) ks pk (by decide +kernel)) (aX)))))))))) (fG (show A dm cc nE from X (O (m:=0x182641) dj eg (by decide +kernel)) (X (O (m:=0x280416) fX jg (by decide +kernel)) (X (O (m:=0x481216) fY jj (by decide +kernel)) (X (O (m:=0x412806) fW i7 (by decide +kernel)) (X (O (m:=0x412618) dj eg (by decide +kernel)) (X (O (m:=0x142806) fV i4 (by decide +kernel)) (X (O (m:=0x410062) bZ cv (by decide +kernel)) (X (O (m:=0xa84a26) jR p9 (by decide +kernel)) (aX))))))))) (show A dm cc nF from X (O (m:=0x140026) bZ cv (by decide +kernel)) (X (O (m:=0x210648) f0 ju (by decide +kernel)) (X (O (m:=0x211648) gb jD (by decide +kernel)) (X (O (m:=0x160428) fZ jr (by decide +kernel)) (X (O (m:=0x161428) ga jA (by decide +kernel)) (X (O (m:=0x12604) ef fQ (by decide +kernel)) (aX)))))))))
def ny:=(IC 16 (BC (JC 256 16 0xb0c81810e0d00888b890389860784800)) (IC 16 (BC (JC 256 16 0x202920214431d84409403050806b198f31588b2968c070)) (BC (JC 256 16 0x6a09680928202229222122d1a0a847096699e8446a0a44b1206180b9))))
def qc:=af jV ny
def nA:Tabs:=((Index.flatten ny).map (aB true jV),[],[[]],[12,13,14,15,17,19,25,27,28,30,34,35,38,39,42,43,44,45,46,47,48,49,50,54,56,57,58,60,62],[0,1,2,3,4,5,6,7,8,9,10,11,16,18,20,21,22,23,24,26,29,31,32,33,36,37,40,41,51,52,53,55,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oo:au true dm cc nA :=
  an (aj jW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ft:Cf dm cc nz nA 48 29 35 qc:=ab jU oo (D _ _) (by decide +kernel)
def rm:bi:=K 29 0x1f922668 128 585 [0xbce930c945ba6ac1ea07d39fa6]
def qd:bi:=K 97 0x1bf423b239274acb274771384 64 682 [0x5612b5b40c20f1a275650195a66f5c70c244b2ae9e6b2baa172038035f7a9a245538f0244]
def hV:=F Wd 62 ((U 64 85 [0xeb5c2580b]).take 6)
def qe:=(B hV)
def hX:=F Wd 62 (Y rm 78 64 [0x73a7f04ce9bacce909fcce957e674847cce908f])
def qf:=(B hX)
def nB:=F Wd 62 ((U 64 85 [0xf7ad709a0]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qb:Lo dm cc 10:=by
  have f7:=S ft (nx:=B []) (nl:=0) (Z cc 6) rfl rfl
  have q7:L cc 7 hV:=(f7 hV (Y qd 48 64 [0xd71e3cd9e3c76786aa373fffffecfe151c788c42a2ab8a0ca367fcdd9f67d9f657fd9f67d802ec]) (by decide +kernel))
  have e7:1 = hV.length:=by decide +kernel
  have f8:=S ft (nx:=qe) q7 e7 rfl
  have q8:L cc 8 hX:=(f8 hX (Y qd 48 64 [0x1e5e778d6b2abaeaf342a8cf7ecca6d0a6652ea7937d4aa665364b24393ba1393921dddca8944a76a4ab6832e8100ef4219c33dca4b968bef277769350d4e9054,0xe8b459b9ba2d168b85fffe6fae5701041ff5555e1aa8dcfff023fffffffff848a9118848d5708988afffe6f041e099df832e7f06bff07f04de0f782edad09ad6,0x1487272a7272772a43b92894ed4956d15d0201d54eee5395e4eeed26a1a9d20a9d579bcfc9bc9bd573065831a82e79811bd57fb096214c7e9bcf26c2fd846b78,0x3d31ad6400373b154d8e71c60c1dbcedaed376dbbde9ed70bd0016617b55c7b0bd376bdddb5956d6e5e7796d65575d5e5555e3193632552ea792a954aa6c96,0x7fffeb95cffd75555e2d52f3f5fc1ff7fcff5fffffffffffffffeb89712ae2aae625c4bf0fdfffec680b3f55d001cc08]) (by decide +kernel))
  have e8:6 = hX.length:=by decide +kernel
  have f9:=S ft (nx:=qf) q8 e8 rfl
  have q9:L cc 9 nB:=(f9 nB (U 64 85 [0x29a29928e28e28a28ac5a6b564a2993ad28ab0ec8d30dd0c34a28c38a28e34c34c25a25764928965924a24e27027324d24c]) (by decide +kernel))
  exact ad jU q9 (by decide +kernel)

def raw:Nat:=6289273359260381184
def wit:Circuit:=⟨[⟨.or,[5,0]⟩,⟨.and,[5,1]⟩,⟨.not,[2]⟩,⟨.and,[6,4]⟩,⟨.and,[9,8]⟩,⟨.and,[3,2]⟩,⟨.or,[11,7]⟩,⟨.and,[4,0]⟩,⟨.and,[13,12]⟩,⟨.or,[12,10]⟩,⟨.not,[14]⟩,⟨.and,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (lg raw) 12 :=
  ⟨wit,legal,by decide,go legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lg raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dA (T:=raw) (Tp:=cc) (V:=12) (p0:=48) (p1:=52) (p2:=54) (p3:=55)
    (by decide +kernel) (by decide +kernel) jU qb h hlt
end PEqualNP.Outside.V_meta_128879__k12

theorem PEqualNP.Outside.V_meta_128879__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6289273359260381184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6289273359260381184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128879__k12.upper, PEqualNP.Outside.V_meta_128879__k12.lower⟩
