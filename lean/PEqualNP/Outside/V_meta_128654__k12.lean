import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128654__k12
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dn:aK:=BitVec.allOnes 64
def gh (a:aK):aK := ~~~a
def bA (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dn
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dt (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fB {u d} (h:aL u d) (a b:aK):bA d a b = bA (dt d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dt,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem ie {u d} (h:aL u d):aL u (dt d) ∧ dt (dt d) = d:=by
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
theorem Live.ind {u} {aD:aK} {bg : ∀ (k:Nat) (S:Finset aK),Live u aD k S → Prop}
    (stop : ∀ (hp:aJ aD),bg 0 {aD} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
      (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bA d a b) U)),
      bg k (insert (bA d a b) U) tail →
      bg (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aK} (h:Live u aD k S):bg k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dB {u aD k S} (h:Live u aD k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma il {u aD k S} (h:Live u aD k S):S.card ≤ k + 1:=by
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
private lemma bq (i):bit i dn = true:=by simp only [bit,dn,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma co (i) (a:aK):bit i (gh a) = !(bit i a):=by simp only [bit,gh,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bY (i d) (a b:aK):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aY {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cu (u:Bool) (a:aK):aK:=if u && bit 0 a then gh a else a
theorem ir (a:aK):cu false a = a:=rfl
theorem k5 (a:aK):bit 0 (cu true a) = false:=by
  cases h:bit 0 a <;> simp only [cu,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,co,Bool.not_true]
theorem gA {u} {a:aK} (h:bit 0 a = false):cu u a = a:=by simp only [cu,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem kh (a:aK):gh (gh a) = a:=by simp only [gh,BitVec.not_not]
theorem hX (a:aK):cu true (gh a) = cu true a:=by
  cases h:bit 0 a <;> simp only [cu,co,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,kh]
theorem gC {a:aK} (h:aJ (gh a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gD {u} {a:aK} (h:aJ (cu u a)):aJ a:=by
  unfold cu at h
  split at h
  · exact gC h
  · exact h
def bU (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bR (i) (d:Bool) (a b:aK):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem it (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cu true (bU d a b) = bA e (cu true a) (cu true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aY
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cu,bR,ha,hb,bY,co,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dn
  | .or=>xs.foldr (bU true) zero
  | .not=>gh (xs.headD zero)
  | _=>zero
def bO:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bO gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cJ (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cu u v)
private lemma fC (a:aK) :
    bA 0 a dn = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dn = dn ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dn a = a ∧ bA 1 dn a = dn:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aY <;> intro i <;>
    simp only [bY,ba,bq,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma kg:gh zero = dn ∧ gh dn = zero:=by decide
private lemma cS {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dn ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dn
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cI (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bA d a b
private lemma gJ {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dn ∧ b ≠ dn) :
    aS w (bA d a b) ∨ cI u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dn:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fC a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fC b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cS ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cS hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dN (a:aK):cu true a ≠ dn:=by
  intro h
  have:=k5 a
  rw [h,bq] at this
  exact Bool.noConfusion this
theorem eM {u w a b} (d:Bool) (ha:cJ u w a) (hb:cJ u w b) :
    cJ u w (bU d a b) ∨ cI u w (cu u (bU d a b)):=by
  cases u
  · have e:bU d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gJ (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cJ
    simp only [ir] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=it d a b
    unfold cJ
    rw [eq]
    exact gJ e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dN a,dN b⟩)
theorem bV {u w} {v:aK} (h:v = zero ∨ v = dn):cJ u w v:=by
  refine Or.inr fun hp => ?_
  have:=gD hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c9 {u} (w:List aK) (i:Nat):cJ u (w.map (cu u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem kk {w a} (h:cJ true w a):cJ true w (gh a):=by
  unfold cJ
  rwa [hX]
def aU (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iE (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aU g = false) :
    cJ u (w.map (cu u)) (gv w g) ∨ (aU g = false ∧ cI u (w.map (cu u)) (cu u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cJ u (w.map (cu u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dn)) ∨
      cI u (w.map (cu u)) (cu u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dn))):=by
    have unit (v:aK):bU d v (if d then zero else dn) = v:=by
      apply aY
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bR,bq,Bool.and_true];simp only [ite_true,bR,ba,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bV (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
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
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,kg]))
    | cons i l=>exact kk (c9 w i)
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
    · have hp:=dB h z hm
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
private lemma ko {u aD} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aU g = false)
    (hp:aJ aD) (hout:aD ∈ (bO gs w).map (cu u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aU g) ∧ Live u aD k S ∧ ∀ a ∈ S,a ∈ w.map (cu u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aD},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iE u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cu u)) (cu u (gv w g)) ∨
        ((if aU g then 0 else 1) = 1 ∧ cI u (w.map (cu u)) (cu u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eN ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aU g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma iz (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma k9 (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,iz]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bq _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bR];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact ba _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bR];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (gh zero) = !false
      rw [co,ba]
    | cons a l=>exact co _ _
private lemma eY (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bO gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bO gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,k9 i g w (hg g (List.mem_cons_self ..))]
abbrev aA (R:Type):=R → Bool
def fA {R} (a:aA R):aA R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:aA R):aA R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def ds {R} (d:Nat) (a b:aA R):aA R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fA b) else aH false (fA a) b
def ao {R} (a:aA R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bN {R} (a:aA R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def dU {R} (xs:List (aA R)):Nat:=(xs.map bN).sum
def H {R} (u:Bool) (k8:List (aA R)) (v:aA R):Prop :=
  v ∈ k8 ∨ ao v ∨ (u = true ∧ fA v ∈ k8)
def ei {R} (u:Bool) (k8 xs:List (aA R)) := ∀ a ∈ xs,H u k8 a
def Reach {R} (u:Bool) (ah:List (aA R)):Nat → List (aA R) → Prop
  | 0,b=>b = ah
  | p + 1,c => ∃ (op:Bool) (ad:List (aA R)) (a b:aA R),Reach u ah p ad ∧ H u ad a ∧
      H u ad b ∧ c = aH op a b :: ad
theorem Reach.start {R u} {ah:List (aA R)}:Reach u ah 0 ah:=rfl
theorem Reach.two {R u} {ah:List (aA R)} {p ad a b} (op:Bool) (h:Reach u ah p ad)
    (ha:H u ad a) (hb:H u ad b):Reach u ah (p + 1) (aH op a b :: ad) :=
  ⟨op,ad,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ah:List (aA R)} {bg : ∀ p ad,Reach u ah p ad → Prop}
    (start:bg 0 ah Reach.start)
    (two : ∀ {p ad a b} (op:Bool) (h:Reach u ah p ad) (ha:H u ad a)
      (hb:H u ad b),bg p ad h →
      bg (p + 1) (aH op a b :: ad) (Reach.two op h ha hb))
    {p ad} (h:Reach u ah p ad):bg p ad h:=by
  induction p generalizing ad with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ad,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (sr:Bool) (x:α) (xs:List α):=if sr then x :: xs else xs
def Run {R} (u:Bool) (bw:aA R):Nat → List (aA R) → Prop
  | 0,zs=>List.Perm [bw] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aA R) (ai:List (aA R)),aL u op ∧ (a :: b :: ai).Perm zs ∧
      Run u bw s (ds op a b :: aI ka a (aI kb b ai))
theorem Run.stop {R u} {bw:aA R}:Run u bw 0 [bw]:=List.Perm.refl _
theorem Run.perm {R u} {bw:aA R} {s:Nat} {xs zs:List (aA R)} (p:xs.Perm zs)
    (h:Run u bw s xs):Run u bw s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ai,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ai,hd,q.trans p,h⟩
theorem Run.two {R u} {bw:aA R} {s:Nat} {a b:aA R} {ai:List (aA R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bw s (ds op a b :: aI ka a (aI kb b ai))):Run u bw (s + 1) (a :: b :: ai) :=
  ⟨op,ka,kb,a,b,ai,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bw:aA R} {bg : ∀ s ws,Run u bw s ws → Prop}
    (stop:bg 0 [bw] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bw s xs),bg s xs h → bg s zs (Run.perm p h))
    (two : ∀ {s a b ai} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bw s (ds op a b :: aI ka a (aI kb b ai))),
      bg s _ h → bg (s + 1) (a :: b :: ai) (Run.two op hd ka kb h))
    {s ws} (h:Run u bw s ws):bg s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ai,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ck {R} (a:aA R) (xs):dU (a :: xs) = bN a + dU xs:=by simp only [dU,List.map_cons,List.sum_cons]
theorem et {R} (a:aA R) (xs) (k:Bool):dU xs ≤ dU (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bP {R} {a:aA R} (h:ao a):ao (fA a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ci {R} (a:aA R):fA (fA a) = a:=by funext r;simp only [fA,Bool.not_not]
theorem fD {R} (a:aA R):bN (fA a) = bN a:=by
  have:ao (fA a) ↔ ao a:=⟨fun h=>ci a ▸ bP h,bP⟩
  by_cases h:ao a
  · simp only [bN,h,this.mpr h,ite_true]
  · simp only [bN,h,show ¬ao (fA a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {ad:List (aA R)} {a} (hu:u = true) (h:H u ad a):H u ad (fA a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ci a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bP h))
  · exact Or.inl h
theorem el {R} {a b:aA R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem em {R u} (op) {a b:aA R} {ad}
    (h:ao a ∨ ao b) (ha:H u ad a) (hb:H u ad b):H u ad (aH op a b):=by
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
theorem bn {R u} {ad v} (w:aA R) (h:H u ad v):H u (w :: ad) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem gj {R u} (ah:List (aA R)) {p ad a b} (op) (hp:Reach u ah p ad)
    (ha:H u ad a) (hb:H u ad b) :
    ∃ q az,Reach u ah q az ∧ H u az (aH op a b) ∧
      (∀ v,H u ad v → H u az v) ∧ q + bN a + bN b ≤ p + 1 + bN (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ad,hp,em op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bN,ca,cb,el op ca cb,ite_true];omega
    · simp only [bN,ca,cb,ite_true,ite_false];omega
    · simp only [bN,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bn _ h,?_⟩
    simp only [bN,ca,cb,ite_false];omega
theorem d1 {R u} {ad:List (aA R)} {d a b} (hd:aL u d) (ha:H u ad a) (hb:H u ad b) :
    ∃ op x y,ds d a b = aH op x y ∧ H u ad x ∧ H u ad y ∧ bN x = bN a ∧ bN y = bN b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fA b,rfl,ha,bz hu hb,rfl,fD b⟩
  · exact ⟨false,fA a,b,rfl,bz hu ha,hb,fD a,rfl⟩
theorem fE {R u} (ah:List (aA R)) {p ad a b} (d) (hd:aL u d) (hp:Reach u ah p ad)
    (ha:H u ad a) (hb:H u ad b) :
    ∃ q az,Reach u ah q az ∧ H u az (ds d a b) ∧
      (∀ v,H u ad v → H u az v) ∧ q + bN a + bN b ≤ p + 1 + bN (ds d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d1 hd ha hb
  rw [e,← cx,← cy]
  exact gj ah op hp hx hy
theorem dc {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dz {R u} {bw:aA R} (nc : ¬ao bw) {s ws}
    (h:Run u bw s ws) (ah:List (aA R)) {p ad}
    (hp:Reach u ah p ad) (hs:ei u ad ws) :
    ∃ q az,Reach u ah q az ∧ H u az bw ∧ q + dU ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ad with
  | stop=>exact ⟨p,ad,hp,hs _ (List.mem_cons_self ..),by simp only [dU,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bN,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iF:ei u ad _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iF
    exact ⟨q,W,hW,hv,by simpa only [dU,← (eq.map bN).sum_eq] using hl⟩
  | @two s a b ai op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fE ah op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:ei u T (ds op a b :: aI ka a (aI kb b ai)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases dc hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (dc hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dS:=et a (aI kb b ai) ka
    have hlen' := et b ai kb
    rw [ck] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ck,ck]
    omega
def ag (a:aK):aA aT:=fun r=>bit r a
def bM (f:aA aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bj (f:aA aT) (r:aT):bit r (bM f) = f r:=by
  simp only [bit,bM,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ch (v:aK):bM (ag v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bj (ag v) ⟨j,hj⟩
theorem en (f:aA aT):ag (bM f) = f:=by funext r;exact bj f r
theorem k6 (a:aK):ag (gh a) = fA (ag a):=by funext r;exact co _ _
theorem hY (d:Nat) (a b:aK):ag (bA d a b) = ds d (ag a) (ag b):=by
  funext r;simp only [ag,bY,ds];split_ifs <;> rfl
theorem fI {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cF {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aI k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem da (k:Bool) (a:aK) (l:List aK) :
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
theorem fG {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ag T) k (v.map ag):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ai:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aI kb b ai
    let tail:=aI ka a mid
    have er:ai.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ai:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ai:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ai.Nodup:=Finset.nodup_toList _
    have bm:=cF kb b ai hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cF ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b ai)).toFinset = U
      rw [da,da,er]
      exact bZ a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aI ka a (aI kb b ai)).map ag) at progress
    rw [List.map_cons,fI,fI,hY] at progress
    have perm:(a :: b :: ai).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem iv (f:aA aT):bM (fA f) = gh (bM f):=by
  rw [← ch (gh (bM f)),k6,en]
theorem ge (d:Bool) (f g:aA aT):bM (aH d f g) = bU d (bM f) (bM g):=by
  apply aY;intro r;rw [bj,bR,bj,bj];cases d <;> rfl
theorem ce {u} {ad:List (aA aT)} {a} (h:H u ad a) :
    cJ u ((ad.map bM).map (cu u)) (bM a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aY fun i=>(bj _ i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(bj _ i).trans (bq i).symm)
  · have:=iv a
    refine Or.inl ?_
    rw [← hX,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem eg {u} {ah:List (aA aT)} {p ad}
    (h:Reach u ah p ad) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ad.map bM).map (cu u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ah.map bM).map (cu u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ad a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,ge] at sub
    have rep:=eM d (ce ha) (ce hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eN (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aK):Bool := !(bit 0 a)
theorem hV {u} {w:List aK} (h:w.all aW = true):w.map (cu u) = w:=by
  have e:w.map (cu u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gA (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gE {u} {ah:List aK} {p ad T} (hp:aJ T) (nT:aW T = true) (nR:ah.all aW = true)
    (h:Reach u (ah.map ag) p ad) (hit:H u ad (ag T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ah:=by
  have hm:=ce hit
  rw [ch] at hm
  unfold cJ at hm
  rw [gA (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=eg h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ah.map ag).map bM = ah:=by simp only [List.map_map,Function.comp_def,ch,List.map_id']
  rw [e,hV nR] at hs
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
theorem dl {u T k S} (h:Live u T k S) (ah:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ah) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ah,v ≠ a → bit r v = bit s v):a ∈ S:=by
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
def lj (u:Bool) (ah:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ad,Reach u (ah.map ag) p ad → H u ad (ag T) → L ≤ p
def aj (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dp (T:aK) (ah:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ah,v ≠ a → bit r v = bit s v
theorem du {u ah T L} (hp:aJ T) (nT:aW T = true) (nR:ah.all aW = true)
    (essential : ∀ a ∈ ah,dp T ah a)
    (noRun:aj u T L ah.toFinset):lj u ah T (L + 1):=by
  intro p ad h ha
  obtain ⟨k,S,hk,run,hs⟩:=gE hp nT nR h ha
  have he:ah.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dl run ah a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aK} (hv:aJ v) : ¬ao (ag v):=by
  rintro ⟨b,h⟩
  have hr:cJ false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aY fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(congrFun h i).trans (bq i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def fw (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gI (w p:Nat):fw w p = w.testBit p:=by
  unfold fw
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fx (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem k4 {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cd (w p:Nat):fx w (Nat.pow 2 p) = w.testBit p:=by
  unfold fx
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
    rw [k4 hnz];rfl
theorem ix (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aY;intro r;rw [bY,aB,aB,aB]
  by_cases h0:o = 0
  · subst h0;exact aE a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [k4 h0,k4 h1,k4 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cC,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iA (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem nW:W bB = dn:=by
  apply aY;intro r;rw [aB,bq];revert r;decide +kernel
theorem lk {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bh (R:List Nat):List aK:=R.map fun i=>W (xN i)
def h9 (u:Bool) (R:List Nat) (T L:Nat):Prop:=lj u (bh R) (W T) L
def bo (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bh R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev o3 (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bh R).Nodup ∧ (bh R).all aW = true ∧
  (∀ a ∈ bh R,dp (W T) (bh R) a) ∧ aJ (W T)
theorem bQ {T R E} (h:bo T R E = true):o3 T R:=by
  simp only [bo,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bh R,dp (W T) (bh R) a:=by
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
  · have:bit 0 (W T) = false:=(aB 0 T).trans h0;simp only [aW,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aB 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aW,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,ba,ba] at hd;exact hd rfl
      · intro hh;rw [hh,bq,bq] at hd;exact hd rfl
theorem o7 {u T R E K} (hB:bo T R E = true) (h:aj u (W T) K (bh R).toFinset) :
    h9 u R T (K + 1):=by
  have b:=bQ hB
  exact du b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eR : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bA d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem ep {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem ic {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aJ (bA d a b) → (bc ws a b d ka kb).length ≤ cap →
      aj u T (cap - 1) (bc ws a b d ka kb).toFinset) :
    aj u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bA d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dB tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ai:=(ws.erase a).erase b
    have er:ai.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ai = (ws.erase a).erase b by rfl,ep (hn.erase _) b,ep hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aI ka a (aI kb b ai)).toFinset = U:=by
      rw [da,da,er,he,her]
      exact bZ a b U
    have rn:ai.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ai:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ai:=(hn.erase a).not_mem_erase
    have nk:=cF kb b ai rn br
    have ax:a ∉ aI kb b ai:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cF ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aI ka a (aI kb b ai)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=il tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fs (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (ai:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (ai.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bf (ai:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ai else ai) else bif kb then b :: ai else ai)
theorem d3 (ai:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bf ai a b z ka kb).map W).toFinset = (bE ai a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bf,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gn (ai:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bf ai a b z ka kb).length = (bE ai a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bf,bE,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem go {ai:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bf ai a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ai:=by
  cases ka <;> cases kb <;> simp only [bf,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem ik {ai:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE ai a b z ka kb).Nodup) :
    ((bf ai a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bf ai a b z ka kb).map W).toFinset.card = (bE ai a b z ka kb).length:=by
    rw [d3,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gn]
def rL:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>rL xs n
theorem fr : ∀ {l:List α} {n:Nat} {x:α},rL l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fr h)
def nX:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && nX (y :: l)
theorem iy {l:List Nat} (h:nX l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [nX,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [nX,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem ia {l:List Nat} (h:nX l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=iy h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>lk (h2 x hx) (h2 y hy) e⟩
def dq (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,aj u (W T) k (s.map W).toFinset
theorem gi (u T k):dq u T k []:=fun _ h=>by cases h
private lemma bk {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dn) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact nW))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem X {u R T E K W'} (hB:bo T R E = true) (hI:dq u T K W')
    (h:W'.contains (R.map xN) = true):h9 u R T (K + 1):=by
  apply o7 hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bh,List.map_map,Function.comp_def] using this
def ae {R S:Type} (rows:S → R) (a:aA R):aA S:=fun r=>a (rows r)
theorem eo {R S:Type} (rows:S → R) (k:Bool) (a:aA R) (ws) :
    (aI k a ws).map (ae rows) = aI k (ae rows a) (ws.map (ae rows)):=by cases k <;> rfl
theorem cT {R S:Type} (rows:S → R) (d) (a b:aA R) :
    ae rows (ds d a b) = ds d (ae rows a) (ae rows b):=by unfold ds;split_ifs <;> rfl
theorem ft {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws) :
    Run u (ae rows bw) s (ws.map (ae rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,eo,cT] at ih ⊢;exact Run.two op hd ka kb ih
theorem dV {R S:Type} {u} (rows:S → R) {bw s ws} (h:Run u bw s ws)
    (nc : ¬ao (ae rows bw)) {ah:List (aA S)} {p ad L}
    (hp:Reach u ah p ad) (hs:ei u ad (ws.map (ae rows)))
    (hl : ∀ q bs,Reach u ah q bs → H u bs (ae rows bw) → L ≤ q) :
    L + dU (ws.map (ae rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dz nc (ft rows h) ah hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ac:=Nat × Nat × List Nat × Bool
def cD (u:Bool) (R:List Nat) (T:Nat) (s:ac):Prop :=
  (∃ (f:aT → aT) (ah:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bh R,H u (ah.map ag) (ae f (ag a))) ∧
    ¬ao (ae f (ag (W T))) ∧
    ∀ p ad,Reach u (ah.map ag) p ad → H u ad (ae f (ag (W T))) → s.2.1 ≤ p) ∧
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
  | c :: cs=>gp u (bif fs u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fF (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):aA aT:=ae f (ag (W v))
def PS (u:Bool) (f:aT → aT) (ad:List (aA aT)) (P:List Nat):Prop := ∀ v ∈ P,H u ad (RF f v)
theorem cB (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aB _ _
theorem dY {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aB] at h;rw [cB,cB]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fu {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cB];exact Nat.zero_testBit _
theorem kl {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gH {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fA (RF f m):=by
  funext r;have h:=dom r;rw [aB] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cB,cB]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iC {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bN (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← dY dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fu];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,kl dom];exact ⟨true,rfl⟩
    simp only [bN,c,↓reduceIte];exact Nat.le_refl 1
theorem o4 {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ad P v} (hP:PS u f ad P)
    (h:av u d P v = true):H u ad (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dY dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fu];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,kl dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gH dom] at e
    have e' := bz hu e;rwa [ci] at e'
theorem ki {u} {f:aT → aT} {ah ad p P} (o a b:Nat) (ho:fs u o = true) (hr:Reach u ah p ad) (hP:PS u f ad P)
    (ha:H u ad (RF f a)) (hb:H u ad (RF f b)) :
    ∃ az,Reach u ah (p + 1) az ∧ PS u f az P ∧ H u az (RF f (nb o a b)) ∧ ∀ v,H u ad v → H u az v:=by
  obtain ⟨e,he,heq⟩:=iA u o ho
  have hn:RF f (nb o a b) = ds e (RF f a) (RF f b):=by unfold RF;rw [ix,heq,hY,cT]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d1 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bn _ (hP v hv),?_,fun v hv=>bn _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gK {u} {f:aT → aT} {ad P} (hP:PS u f ad P) (i:Nat):H u ad (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fu⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem im {u} {f:aT → aT} {ah} (cs:List (Nat × Nat × Nat)) {ad p P} (hr:Reach u ah p ad)
    (hP:PS u f ad P) : ∃ az,Reach u ah (p + cs.length) az ∧ PS u f az (gp u P cs):=by
  induction cs generalizing ad p P with
  | nil=>exact ⟨ad,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ az,Reach u ah (p + 1) az ∧ PS u f az (bif fs u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fs u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bn _ (hP v hv)⟩
      · obtain ⟨az,h1,h2,h3,_⟩:=ki c.1 _ _ ho hr hP (gK hP c.2.1) (gK hP c.2.2)
        refine ⟨az,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨az,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bS:=Nat × Nat × Nat × List Nat
def cE (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cE u d m)
def cp (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cp u d P vs (Nat.add acc 1)
    else if avD u d P m then cp u d P vs acc
    else none
def dA (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eW (u:Bool) (k:Nat) (ai:List Nat) (a b z:Nat) (ka kb:Bool) (c:bS):Bool :=
  match cp u c.1 c.2.2.2 ai 0 with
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
theorem cV {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ad P} (hP:PS u f ad P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ad (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact o4 dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cE u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dY dom v]
    unfold cE at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gH dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ci] at out
    · exact got
theorem cW {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ad P} (hP:PS u f ad P) :
    ∀ (l:List Nat) (acc s0:Nat),cp u d P l acc = some s0 →
      (∀ v ∈ l,H u ad (RF f v)) ∧ acc + gc d l = s0
  | [],acc,s0,h=>by
    simp only [cp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [gc,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cp at h;dsimp only at h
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gc d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cW dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cV dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem lf {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    gc d l ≤ dU (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ck];exact Nat.add_le_add (iC dom v) ih
theorem es {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aA aT)) :
    dA d ka a + dU l ≤ dU (aI ka (RF f a) l):=by
  cases ka
  · simp only [dA,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iC dom a) _
theorem gM (f:aT → aT) (ai:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE ai a b z ka kb).map ag).map (ae f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (ai.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def kn (u:Bool) (_R:List Nat) (T:Nat) (c:bS):Prop :=
  ∃ (f:aT → aT) (ah:List aK) (ad:List (aA aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (ae f (ag (W T))) ∧ Reach u (ah.map ag) c.2.2.1 ad ∧ PS u f ad c.2.2.2 ∧
    ∀ p ad,Reach u (ah.map ag) p ad → H u ad (ae f (ag (W T))) → c.2.1 ≤ p
theorem ib {u R T c k ai a b o ka kb} (hc:kn u R T c) (ho:fs u o = true)
    (nd:(bE ai a b (nb o a b) ka kb).Nodup)
    (h:eW u k ai a b (nb o a b) ka kb c = true) :
    aj u (W T) k (bE ai a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ah,ad,dom,nc,hr,hP,lo⟩:=hc
  unfold eW at h
  cases hr0:cp u c.1 c.2.2.2 ai 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cW dom hP ai 0 s0 hr0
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
        (gc c.1 ai + cn c.1 (nb o a b)) + (dA c.1 ka a + dA c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dA c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dA c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ah.map ag) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ad v → H u bank' v) ∧
        k + q < c.2.1 + ((gc c.1 ai + cn c.1 (nb o a b)) + (dA c.1 ka a + dA c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨az,n1,n2,n3,n4⟩:=ki o a b ho hr hP (cV dom hP ha') (cV dom hP hb')
        refine ⟨_,az,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ad,hr,hP,cV dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:ei u bank' (((bE ai a b (nb o a b) ka kb).map ag).map (ae f)):=by
      rw [gM]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (ai.map (RF f)),H u bank' v:=by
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
    have cZ:=dV f (fG run _ nd rfl) nc r1 supp lo
    rw [gM,ck] at cZ
    have m1:=es dom ka a (aI kb (RF f b) (ai.map (RF f)))
    have m2:=es dom kb b (ai.map (RF f))
    have m3:=lf dom ai
    have m4:=iC dom (nb o a b)
    omega
def ay (u:Bool) (Z:List ac) (c:Nat × List (Nat × Nat × Nat)):bS :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gp u (fF s.1 s.2.2.1) c.2).map (cE u s.1))
theorem eX {u d} {f:aT → aT} {ad P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ad P):PS u f ad (P.map (cE u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cE
  dsimp only
  split
  · rename_i hn
    rw [gH dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem af {u R T} {Z:List ac} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cD u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ay u Z),kn u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ah,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ah.map ag) (fF (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dY dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ad,b1,b2⟩:=im q.2 (Reach.start (u:=u) (ah:=ah.map ag)) ps
  exact ⟨f,ah,ad,dom,nc,by simpa only [ay,Nat.zero_add] using b1,
    by simpa only [ay] using eX dom b2,lo⟩
def bv (f:aT → aT) (a:aK):=bM fun r=>bit (f r) a
theorem aZ (f:aT → aT) (a:aK) (r:aT):bit r (bv f a) = bit (f r) a:=bj _ _
theorem gF (f:aT → aT) (d:Nat) (a b:aK):bv f (bA d a b) = bA d (bv f a) (bv f b):=by
  apply aY;intro r;simp only [aZ,bY]
theorem gG (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bv f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem dx (f:aT → aT):bv f zero = zero ∧ bv f dn = dn:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dn ⟨j,hj⟩).trans ((bq _).trans (bq ⟨j,hj⟩).symm)
theorem fH {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bv f T) k (S.image (bv f)):=by
  have inj:=gG f onto
  obtain ⟨fz,fo⟩:=dx f
  have pp (v) (p:aJ v):aJ (bv f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bv f (bA d a b) ∉ (insert a (insert b U)).image (bv f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gF] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def kq:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def ks:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def o5:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dm:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cm (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (o5 i)) (Nat.land v (kq i) <<< dm i)) (Nat.land v (ks i) >>> dm i)
def h7 (i:Nat) (r:aT):aT :=
  if (kq i).testBit r.val then Fin.ofNat 64 (r.val + dm i) else
    if (ks i).testBit r.val then Fin.ofNat 64 (r.val - dm i) else r
def eQ (i:Nat) (r:aT):Prop :=
  ((o5 i).testBit r.val = true ∧ (h7 i r).val = r.val ∧ (decide (dm i ≤ r.val) && (kq i).testBit (r.val - dm i)) = false ∧ (ks i).testBit (dm i + r.val) = false) ∨
  ((o5 i).testBit r.val = false ∧ dm i ≤ r.val ∧ (h7 i r).val = r.val - dm i ∧ (kq i).testBit (r.val - dm i) = true ∧ (ks i).testBit (dm i + r.val) = false) ∨
  ((o5 i).testBit r.val = false ∧ (h7 i r).val = dm i + r.val ∧ (decide (dm i ≤ r.val) && (kq i).testBit (r.val - dm i)) = false ∧ (ks i).testBit (dm i + r.val) = true)
theorem cX : ∀ (i:Fin 5) (r:aT),eQ i.val r ∧ h7 i.val (h7 i.val r) = r:=by
  unfold eQ;decide +kernel
theorem dZ (i:Nat) (hi:i < 5) (v:Nat):W (cm i v) = bv (h7 i) (W v):=by
  apply aY;intro r;rw [aB,aZ,aB]
  have e:(cm i v).testBit r.val = (((v.testBit r.val && (o5 i).testBit r.val) ||
      (decide (dm i ≤ r.val) && (v.testBit (r.val - dm i) && (kq i).testBit (r.val - dm i)))) ||
      (v.testBit (dm i + r.val) && (ks i).testBit (dm i + r.val))):=by
    have s1:((Nat.land v (kq i) <<< dm i).testBit r.val) =
        (decide (dm i ≤ r.val) && (Nat.land v (kq i)).testBit (r.val - dm i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (kq i))
    have s2:((Nat.land v (ks i) >>> dm i).testBit r.val) =
        (Nat.land v (ks i)).testBit (dm i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (ks i))
    unfold cm;rw [bC,bC,s1,s2,aE,aE,aE]
  rw [e]
  rcases (cX ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (h7 i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dm i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (h7 i r).val = r.val - dm i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (h7 i r).val = dm i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dm i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cm i v) v
theorem eL : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cm i a) = W (cm i b):=eL l hl' h
    rw [dZ i hi a,dZ i hi b] at e
    apply aY;intro r
    have e' := congrArg (bit (h7 i r)) e
    rw [aZ,aZ,(cX ⟨i,hi⟩ r).2] at e'
    exact e'
def gd (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem gB {u T k} (l:List Nat) (hT:gd T l = true) (s:List Nat)
    (h:aj u (W T) k ((s.map (bH l)).map W).toFinset):aj u (W T) k (s.map W).toFinset:=by
  simp only [gd,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:aj u (W (bH l T)) k ((s.map (bH l)).map W).toFinset),
      aj u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bH [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : aj u (W (cm i T)) k ((s.map (cm i)).map W).toFinset:=by
        apply ih hl' (cm i T) (s.map (cm i))
        have e1:(s.map (cm i)).map (bH l) = s.map (bH (i :: l)):=by rw [List.map_map];rfl
        have e2:bH l (cm i T) = bH (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (h7 i):=fun r=>⟨h7 i r,(cX ⟨i,hi⟩ r).2⟩
      have r2:=fH run (h7 i) onto
      rw [← dZ i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cm i)).map W).toFinset = (s.map W).toFinset.image (bv (h7 i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dZ i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev rO:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev iw:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:rO):iw :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def o6 (T:Nat) (q:rO):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fw T q.1 && fw T q.2.2.2.1 && fw T q.2.2.2.2.2 &&
  !(fw T q.2.1) && !(fw T q.2.2.1) && !(fw T q.2.2.2.2.1)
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
theorem cc {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bI (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=d0 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dP {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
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
theorem dQ {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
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
theorem dd (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aV N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aV,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=dd N m x hx
    change x * (1 + aV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aV N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aV N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aV N m * x * 2 ^ N < 2 ^ N + aV N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aV N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aV N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aV N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem de (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact de N m x hx i' j (by omega) hj
def bu (bX bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fx w m then bX else 0) (Nat.mul (bu bX bd w ms) bd)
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
      have iF:i' * N + N + j - N = i' * N + j:=by omega
      rw [iF]
      exact f0 N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aC (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fx w m then 1 else 0) (Nat.mul (aC w ms) 2)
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
theorem dO (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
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
      exact dO w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d4 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    aj uB (W T) k (l.map W).toFinset:=by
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
def dv:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dv fuel mid (xs.take mid)) (dv fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dv 16 l.length l
def c8:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>rL xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then c8 l i else c8 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cM {fy:Index α} {i:Nat} {x:α} (h:c8 fy i = some x) :
    x ∈ Index.flatten fy:=by
  induction fy generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fr h
    | inr mid =>
      simp only [c8] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bS × List rO × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bS:=t.1
def Tabs.kws (t:Tabs):List rO:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eZ (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bS) (_kwms:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ai:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match c8 cuts i with
    | some c=>eW u k ai a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match rL perms (Nat.div d nl),c8 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bf ai a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def c6 (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aG:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aF) then some hs
  else match hs with
    | h :: hs' => if eZ u k n0 n1 nl cuts aO perms nx (I ++ aG) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cN dW au kz:Nat) (I aG hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor au kz
  match c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cN dW)) hs with
  | none=>none
  | some hs1 =>
  match c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true false (Nat.lor m0 cN) hs1 with
  | none=>none
  | some hs2 =>
  match c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false true (Nat.lor m0 dW) hs2 with
  | none=>none
  | some hs3 =>
  c6 u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false false m0 hs3
def bG (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cN b ub vb dW au:Nat) (I aG hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z0 cN dW au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z1 cN dW au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z2 cN dW au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z3 cN dW au (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aG hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z0 cN dW au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z1 cN dW au (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aG hs1
def gl (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cN:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dW) :: bs,_ :: aG,_ :: sfs,aR,hs =>
    let lc:=match sfs with | x :: _=>x | []=>0
    let au:=Nat.lor aR lc
    match bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN b ub vb dW au I aG hs with
    | none=>none
    | some hs' => gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN (b :: I) bs aG sfs (Nat.lor aR dW) hs'
  | _,_,_,_,hs=>some hs
def ii (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cN) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN I as asWs sfs aR hs with
    | none=>none
    | some hs' => ii u aF k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cN) hs'
  | _,_,_,_,hs=>some hs
def o8 (u:Bool) (bX bd cr aF:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bu bX bd w PM
  let vw:=Nat.mul (aC w QM) cr
  let vw' := bif u then vw else Nat.sub aF vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def ld (u:Bool) (T:Nat) (k n0 n1 nl bX bd cr aF:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aO:Index iw)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(nX s && !(mem1 T s)) then none
  else
    let cU:=s.map (o8 u bX bd cr aF PM QM)
    ii u aF k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cU s (aP cU) 0 hs
def cj (u:Bool) (T k n0 n1 nl bX bd cr aF:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aO:Index iw) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match ld u T k n0 n1 nl bX bd cr aF PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => cj u T k n0 n1 nl bX bd cr aF PM QM cuts aO perms nx ss hs'
abbrev aq (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,kn u R T c) ∧ t.kws.all (o6 T) = true ∧ t.perms.all (gd T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def ej (T:Nat) (t:Tabs):Bool :=
  t.kws.all (o6 T) && t.perms.all (gd T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fw T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fw T n))
theorem ak {u R T t} (hc : ∀ c ∈ t.cuts,kn u R T c) (h:ej T t = true):aq u R T t:=by
  simp only [ej,gI,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gm {u R T t k az o ai a b ja jb i} {ct:Index bS} {nx:Index (List Nat)} (ht:aq u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ s ∈ az,aj u (W T) k (s.map W).toFinset)
    (ho4:fs u o = true) (nk:(bE ai a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bf ai a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eZ u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx ai a b (nb o a b) ja jb i = true) :
    aj u (W T) k (bE ai a b (nb o a b) ja jb).toFinset:=by
  unfold eZ at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:rL t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:c8 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dS,hall0⟩:=hi
        have hall : ∀ x ∈ bf ai a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fr hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gd,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d3]
        apply gB l hsym
        have iF:(((bf ai a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bf ai a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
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
          exact hgen _ (ik nk)
        have hcard:(s.map W).toFinset.card ≤ (((bf ai a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dS]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iF hcard]
        exact hn s (hnx ▸ cM hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:c8 ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact ib (ht.1 q (hct ▸ cM hg)) ho4 nk hi
def cY (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem bt {u P Q x} (hx:cY u P Q x):ap u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem lh (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cY u P Q (w,bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bu (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bu (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fZ N w P
  have hvw:vw < 2 ^ (M * N):=dd N M (aC w (Q.map (Nat.pow 2))) (cA w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dP
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=f0 N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [de N M (aC w (Q.map (Nat.pow 2))) (cA w Q) i j hi hj,dO w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dQ hvw hlt_idx,etv]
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
    (∀ x ∈ ws,cY u P Q x) →
    ap u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d5 u P Q
  | x :: xs,hxs=>by
    have ih:=eP u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem e9 {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ap u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dP
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aE,dQ hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cC,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bi (ai:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ai ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bE ai a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem c7 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aG hs hs' : List Nat} {extra:List Nat}
    (ht:aq u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,aj u (W T0) k (sx.map W).toFinset)
    (ho4:fs u o = true) (nk:(bE (I ++ aG) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bf (I ++ aG) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aG).length) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (hmc:ap u t.mts t.xts m ((I ++ aG) ++ extra))
    (hefin:(((I ++ aG) ++ extra).map W).toFinset = (bE (I ++ aG) a b (nb o a b) ja jb).toFinset)
    (hbr:c6 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
      I aG a b (nb o a b) ja jb m hs = some hs') :
    aj u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  unfold c6 at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eZ u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx (I ++ aG) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gm ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d4 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eU {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cN dW au kz:Nat} {I aG hs hs' : List Nat}
    (ht:aq u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,aj u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s)
    (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ap u t.mts t.xts au (I ++ aG))
    (hka:ap u t.mts t.xts cN [a]) (hkb:ap u t.mts t.xts dW [b])
    (hkz:ap u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cN dW au kz I aG hs = some hs') :
    aj u (W T0) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fs u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fs,Bool.false_or,Nat.blt_eq] using h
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
      rcases dc hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases dc h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bf (I ++ aG) a b z ja jb,x < 2 ^ 64:=by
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
  cases h1:c6 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cN dW)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:c6 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true false (Nat.lor m0 cN) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:c6 u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z false true (Nat.lor m0 dW) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bi (I ++ aG) a b z false false) hchk
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bi (I ++ aG) a b z false true) h3
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bi (I ++ aG) a b z true false) h2
        · exact c7 ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bi (I ++ aG) a b z true true) h1
theorem ga {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a ua va cN b ub vb dW au o:Nat} {ja jb:Bool}
    {I aG hs hs_out:List Nat}
    (ht:aq u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,aj u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha:cY u t.mts t.xts (a,ua,va,cN)) (hb:cY u t.mts t.xts (b,ub,vb,dW))
    (hkR:ap u t.mts t.xts au (I ++ aG))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dn)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cN b ub vb dW au I aG hs = some hs_out) :
    aj u (W T) k (bE (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eU ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bt ha) (bt hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          a b (Nat.land a b) cN dW au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bk hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d6 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aE,aE,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aE,aE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bk hnot0 hnot1 hfresh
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
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cN dW au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cN dW au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cN dW au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=e9 (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aE,aE];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=e9 (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=e9 (u:=true) (z:=nb 2 a b) (@cc ua ub _ ha.1) (@cc va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bk hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=e9 (u:=true) (z:=nb 3 a b) (@cc ub ua _ hb.1) (@cc vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cC,aE,cC,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gL {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bS} {aO:Index iw}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cN:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → ap u P Q aR I →
    gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      ap u P Q au (pW ++ bW) ∧
      bG u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN w.1 w.2.1 w.2.2.1 w.2.2.2 au pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cY u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eP u P Q tl htl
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
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gl u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cN (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,au,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem kp {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bS} {aO:Index iw}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cY u P Q x) → ap u P Q aR I →
    ii u aF k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        ap u P Q au (pW ++ bW) ∧
        bG u aF k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 au pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        ap u P Q au (pW ++ bW) ∧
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
      have hhd:cY u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cY u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold ii at hgo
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
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gL tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,au,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gL tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,au,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bt hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ii u aF k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem o0 {u R T E t k az s hs hs_out} {ct:Index bS} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:aq u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,aj u (W T) k (sx.map W).toFinset)
    (h:ld u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    aj u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bQ hB
  unfold ld at h
  dsimp only at h
  cases hpre:nX s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=ia ha
    have lt:=(iy ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=lk (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cU:=s.map (o8 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cU.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cU,cY u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact lh u t.mts t.xts (lt w hw)
    apply ic ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dS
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
    have hgo' : ii u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cU s (aP cU) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=kp cU s [] 0 hs hs_out hfst.symm hwinfo (d5 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb},
        cY u t.mts t.xts (p1,u1,v1,k1) → cY u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ap u t.mts t.xts au (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 au pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        aj u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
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
        have h:=dS;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ix d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bE;rw [ix];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dS;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=ie hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ix];exact (fB hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dt d) c a) kb ka).toFinset:=by
        unfold bc bE;rw [ix,fB hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem db {u R T E t k az} {ct:Index bS} {nx:Index (List Nat)} (hB:bo T R E = true) (ht:aq u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,aj u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cj u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    dq u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cj at hl
    cases h1:ld u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact o0 hB ht hct hnx hn h1
      · exact db hB ht hct hnx hn ss hs' hl st hst
def iB (t:Tabs) (n0 n1 bX M N bd cr aF:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cr (aV t.xts.length t.mts.length) &&
  Nat.beq aF (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eS (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N bd cr aF:Nat) (PM QM:List Nat) (cuts:Index bS) (aO:Index iw):Prop :=
  bo T R E = true ∧ aq u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cr = aV t.xts.length t.mts.length ∧
  aF = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bx (t.kws.map bF)
theorem O {u R T E t n0 n1 bX M N bd cr aF PM QM cuts} (hB:bo T R E = true) (ht:aq u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iB t n0 n1 bX M N bd cr aF PM QM = true) :
    eS u R T E t n0 n1 bX M N bd cr aF PM QM cuts (bx (t.kws.map bF)):=by
  simp only [iB,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dT {u R T E t k az Wpart n0 n1 nl bX M N bd cr aF PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eS u R T E t n0 n1 bX M N bd cr aF PM QM cuts aO)
    (hI:dq u T k az) (hnl:nl = az.length) (hnx:(Index.flatten nx) = az)
    (h:cj u T k n0 n1 nl bX bd cr aF PM QM cuts aO t.perms nx Wpart hs = true) :
    dq u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact db hB ht ecuts hnx hI Wpart hs h
def ll (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def k7 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def aw:List aK:=bh [0,1,2,3,4,5]
def cg (r:aT) (i:Fin 6):Bool:=bit r (aw.getD i.val zero)
theorem lg:List.ofFn (fun i:Fin 6=>aw.getD i.val zero) = aw:=rfl
theorem lb (r:aT):List.ofFn (cg r) = aw.map (bit r):=by rw [← lg,List.map_ofFn];rfl
theorem km : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eO (r:aT) (i:Fin 6):cg r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aB r (xN 0)).trans (eR 0 r)
  | ⟨1,_⟩=>exact (aB r (xN 1)).trans (eR 1 r)
  | ⟨2,_⟩=>exact (aB r (xN 2)).trans (eR 2 r)
  | ⟨3,_⟩=>exact (aB r (xN 3)).trans (eR 3 r)
  | ⟨4,_⟩=>exact (aB r (xN 4)).trans (eR 4 r)
  | ⟨5,_⟩=>exact (aB r (xN 5)).trans (eR 5 r)
theorem iu (r:aT):PEqualNP.MetaComplexity.tableIndex (cg r) = r.val:=by
  have he:cg r = fun i:Fin 6=>r.val.testBit i.val:=funext (eO r)
  rw [he];exact km r
theorem gf (T:Nat) : ∀ r:aT,bit r (W T) = ll T (cg r):=by
  intro r;rw [aB];simp only [ll,iu]
theorem h8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bO C.gates aw).getD i zero) = (C.wires (List.ofFn (cg r))).getD i false:=by
  rw [← iz,eY _ _ _ (fun g hg=>(h g hg).1),lb];rfl
def h6 (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fv (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cg (h6 b0 b1 b2 b3 b4 b5) i =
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
theorem gb (x:Fin 6 → Bool) :
    cg (h6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fv]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem gg {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bO C.gates aw).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ll T x:=by
  have heq' : (bO C.gates aw).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gb x]
  change (C.wires (List.ofFn (cg (h6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← h8 C h C.output (h6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gf]
theorem kj {T_raw:Nat} {E} (hB:bo (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aU g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = ll T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aU g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k aw.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bQ hB
  have goalEq:(bO C.gates aw).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (h8 C legal C.output r).trans ((computes (cg r)).trans (gf T_raw r).symm)
  have hnorm:cu u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aB 0 T_raw).trans hb0
      rw [ht,gA hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aB 0 T_raw).trans hb0
      rw [ht];unfold cu;simp only [hbw,Bool.true_and,ite_true]
      apply aY;intro r;rw [co,aB,aB]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c9 (u:=u) (bO C.gates aw) C.output
  unfold cJ at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=ko (u:=u) C.gates aw legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold aw at sub
  rw [hV b.2.2.2.1] at sub
  have eq:S = aw.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dl run aw a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem iD {u:Bool} {T L:Nat} {E} (hB:bo T [0,1,2,3,4,5] E = true) (low:h9 u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k aw.toFinset:=by
  intro k small run
  have nd:aw.Nodup:=(bQ hB).2.2.1
  have steps:=fG run aw nd rfl
  obtain ⟨q,ad,built,hit,_⟩:=dz (bT (bQ hB).2.2.2.2.2) steps (aw.map ag) Reach.start (fun _ h=>Or.inl h)
  have cZ:=low q ad built hit
  omega
theorem ig (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dS:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dS]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dS ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dS,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact ig g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cl (gs:List Gate)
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
private lemma dR (gs:List Gate) (h:gs.countP aU = 1) :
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
private lemma d7 {wa wb:List Bool} {va vb:Bool} (dS:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dS ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dS,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma eV (gs:List Gate) :
    gs.countP aU + gs.countP (fun q => !aU q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aU g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nV (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dy {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (k7 T) Tp = true)
    (hnm:nV T p0 p1 p2 p3 = true)
    (hB:bo Tp [0,1,2,3,4,5] E = true)
    (hf:h9 true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ll T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bo (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nV,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold ll;have:=km ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aU) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aU g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cl C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cG p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aU = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dR C.gates h1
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
        bD pre (cl pre lgpre hpre) (x p0) (x p1) rfl (cG p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p1) (x p2) rfl (cG p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p2) (x p3) rfl (cG p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cH,cH];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cH,cH];simp only [x,List.length_ofFn]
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
        have hstep23:=d7 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cl post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cf g hgop hpre01 hv1
        have hstep01:=d7 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cl post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eV C.gates
  have lt:C.gates.countP (fun q => !aU q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=kj hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact iD hB hf k (by omega) (hTpEq ▸ run)
def d2 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d2 base n (Nat.div w base)
def ij (base rM:Nat) (rN:List Nat):List Nat :=
  rN.flatMap (d2 base rM)
def fa (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cv (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fw (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fw c 0
def fb (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cv (fa m i) r then Nat.pow 2 i else 0)) 0) 64

def dC (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fa m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fw (xN i) (fb m r) == cv c r)) &&
  (List.range 64).all (fun r=>let q:=fb m r;fw d q && ((fw T q ^^ fl) == fw G r))
theorem al {R T R' E' G d k vs m fl} (b:bo G R' E' = true) (lo:h9 true R' G k)
    (h:dC R T R' G d vs m fl = true):cD true R T (d,k,vs,fl):=by
  have bp:=bQ b
  simp only [dC,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gI] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨fb m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aB _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bh R,H true ((bh R').map ag) (ae f (ag a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fa m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cv c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aB]
      exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bh R').map ag) (ag (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ae f (ag (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fw c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fw c 0)
        rw [aB,aB]
        exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_false,j,gI])
      rw [e]
      cases hp:fw c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:ae f (ag (W T)) = if fl then fA (ag (W G)) else ag (W G):=by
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
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← ci (ag (W G))]
      exact bP hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ad hp ha
      change H true ad (fA (ag (W G))) at ha
      have hh:=bz rfl ha
      rw [ci] at hh
      exact lo p ad hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=ij b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def gk (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ai:=Nat.div w base
    let gates:=(d2 256 count ai).map gk
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ai (Nat.pow 256 count))
def ek (dict:Index Nat) (cZ:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cZ then ek dict cZ xs ((c8 dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: ek dict cZ xs ((row.take (Nat.sub x cZ)).reverse)
def F (dict:Index Nat) (cZ:Nat) (ws:List Nat):List (List Nat) :=
  ek dict cZ ws []
abbrev L:=dq true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gi true
theorem S {T R E t n0 n1 bX M N bd cr aF PM QM cuts aO k oZ nl} {nx:Index (List Nat)}
    (hc:eS true R T E t n0 n1 bX M N bd cr aF PM QM cuts aO)
    (hp:L T k oZ) (hn:nl = oZ.length) (hx:Index.flatten nx = oZ)
    (d:List (List Nat)) (hs:List Nat)
    (h:cj true T k n0 n1 nl bX bd cr aF PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dT hs hc hp hn hx h
abbrev be:=BinaryTree (Option Nat)
abbrev V (value:Nat):be := .node (some value) .nil .nil
abbrev J (left right:be):be := .node none left right
def dr:Nat → Nat → List Nat → List be → be
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ai:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dr fuel ai more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dr fuel ai xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):be :=
  dr len shape (U b n ws) []
def eh:be → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then eh l (Nat.div w 2) else eh r (Nat.div w 2)
def dw (fy:be) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ai):=eh fy w
      if Nat.beq v escape then Nat.mod ai b :: dw fy escape b fuel (Nat.div ai b)
      else v :: dw fy escape b fuel ai
def Y (fy:be) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dw fy escape b 512)
abbrev A R T (ss:List ac) := ∀ s ∈ ss,cD true R T s
theorem aX {R T}:A R T []:=fun _ h=>by cases h
theorem an {R T s ss} (h:cD true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem li {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bo T R E = true
abbrev Lo R T k:=h9 true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eS true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ab (z:List ac):Index (Nat × List (Nat × Nat × Nat)) → Index bS
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (ay true z))
  | .node (.inr k) l r=>Index.branch k (ab z l) (ab z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem D (z b):Index.flatten (ab z b) = (Index.flatten b).map (ay true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ab,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 69 18446744073709551616 32 [0xaa00aa00ff00ff00a0ffa0fff0f0f0f0a0a0a0a0f0f0f0f0a0a0a0a0a0a0a0a0888888888888888877007700770077005555555500000000555500005555000055505550555055505500550055005500550055000000000055000000ffff0000505050505050505050005000f0f0f0f04444444444444444337733770000000030303030303030302a2a2a2a2a2a2a2a22222222222222220faf00aa0faf00aa0f0f00000f0f00000f000f000f000f000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00ff00ff0000000000f000f0f0f0f0f000cc00cc00cc00cc00aa00aa00aa00aa00500050f0f0f0f00000ffaa0000ffaa0000ffaa0000aaaa,0xffff0000ffff0000fffafffaf0f0f0f0fff0fff0fff0fff0fff0fff0f0f0f0f0ffaaffaaffaaffaaffaaffaaaaaaaaaaffaaffaa00000000ff55ff55ff00ff00ff55ff00ff55ff00ff00ff00ff00ff00ff00ff0000000000fafffafff0f0f0f0fafafafafafafafafafaaaaafafaaaaafafa0000fafa0000f5f5f5f5f0f0f0f0f4f4f4f4f4f4f4f4f0f0f0f0f0f0f0f0f0f00000f0f00000f000f000f000f000eeeeeeeeeeeeeeeecccccccccccccccccccccccccc00cc00cc88cc88cc88cc88cc88cc8800000000cc00cc00cc00cc00c0c0c0c0c0c0c0c0afafaaaaafafaaaaafaf0000afaf0000aaffaaffaaaaaaaaaaffaaff00000000aaaaaaaaaaaaaaaa,0xffffffffff00ff00ffffffff00000000ffffcc88ffff0000ffffaaffffff0000ffff00ffffff0000]
def fc:=0xc2c2c2c2c2c2c2c2
def iH:List Nat:=[0,1,2]
def pc:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem gq:Bp fc iH pc:=by decide +kernel
def nY:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kt:A iH fc nY :=
  aX
def o9:=(BC [])
def rP:=ab nY o9
def pd:Tabs:=((Index.flatten o9).map (ay true nY),[],[[],[1]],[1,6,7],[0,2,3,4,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pe:aq true iH fc pd :=
  ak (af kt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gr:Cf iH fc pc pd 0 3 5 rP:=O gq pe (D _ _) (by decide +kernel)
def su:be:=K 15 0x7914 128 585 [0x568048754baac5]
def ku:=F Wd 69 ((U 64 85 [0xa89]).take 2)
def rQ:=(B ku)
def kv:=F Wd 69 (Y su 85 128 [0xde893])
def rR:=(B kv)
def pf:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iG:Lo iH fc 4:=by
  have f1:=S gr (nx:=B []) (nl:=0) (Z fc 0) rfl rfl
  have q1:L fc 1 ku:=(f1 ku (U 2 512 []) (by decide +kernel))
  have e1:1 = ku.length:=by decide +kernel
  have f2:=S gr (nx:=rQ) q1 e1 rfl
  have q2:L fc 2 kv:=(f2 kv (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = kv.length:=by decide +kernel
  have f3:=S gr (nx:=rR) q2 e2 rfl
  have q3:L fc 3 pf:=(f3 pf (U 4 256 [0x39]) (by decide +kernel))
  exact X gq q3 (by decide +kernel)
def fk:=0x2828282828282828
def i9:List Nat:=[0,1,2]
def pO:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem kB:Bp fk i9 pO:=by decide +kernel
def oe:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:A i9 fk oe :=
  aX
def pN:=(BC [])
def rX:=ab oe pN
def pQ:Tabs:=((Index.flatten pN).map (ay true oe),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pR:aq true i9 fk pQ :=
  ak (af kC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gt:Cf i9 fk pO pQ 0 2 6 rX:=O kB pR (D _ _) (by decide +kernel)
def sv:be:=K 17 0x1d264 128 585 [0x2038362ae546c3d5]
def kD:=F Wd 69 ((U 128 73 [0x1c3714687]).take 5)
def rY:=(B kD)
def kE:=F Wd 69 (Y sv 85 128 [0x27abbc])
def rZ:=(B kE)
def pS:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pP:Lo i9 fk 4:=by
  have f1:=S gt (nx:=B []) (nl:=0) (Z fk 0) rfl rfl
  have q1:L fk 1 kD:=(f1 kD (U 2 512 []) (by decide +kernel))
  have e1:2 = kD.length:=by decide +kernel
  have f2:=S gt (nx:=rY) q1 e1 rfl
  have q2:L fk 2 kE:=(f2 kE (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = kE.length:=by decide +kernel
  have f3:=S gt (nx:=rZ) q2 e2 rfl
  have q3:L fk 3 pS:=(f3 pS (U 4 256 [0x39]) (by decide +kernel))
  exact X kB q3 (by decide +kernel)
def gu:=0xe4e4e4e4e4e4e4e4
def jH:List Nat:=[0,1,2]
def qr:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem jG:Bp gu jH qr:=by decide +kernel
def ov:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:A jH gu ov :=
  aX
def qq:=(BC [])
def r8:=ab ov qq
def qt:Tabs:=((Index.flatten qq).map (ay true ov),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qu:aq true jH gu qt :=
  ak (af kM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ow:Cf jH gu qr qt 0 4 4 r8:=O jG qu (D _ _) (by decide +kernel)
def qv:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ou:Lo jH gu 3:=by
  have f2:=S ow (nx:=B []) (nl:=0) (Z gu 1) rfl rfl
  have q2:L gu 2 qv:=(f2 qv (U 2 512 []) (by decide +kernel))
  exact X jG q2 (by decide +kernel)
def gw:=0xfe44fe44fe44fe44
def j6:List Nat:=[0,1,2,3]
def qV:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,8,12),(3,1,9)]
theorem oG:Bp gw j6 qV:=by decide +kernel
def oH:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:A j6 gw oH :=
  aX
def qU:=(BC [])
def se:=ab oH qU
def qW:Tabs:=((Index.flatten qU).map (ay true oH),[],[],[2,6,9,10,11,12,13,14,15],[0,1,3,4,5,7,8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qX:aq true j6 gw qW :=
  ak (af kT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oI:Cf j6 gw qV qW 0 9 7 se:=O oG qX (D _ _) (by decide +kernel)
def qY:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sd:Lo j6 gw 4:=by
  have f3:=S oI (nx:=B []) (nl:=0) (Z gw 2) rfl rfl
  have q3:L gw 3 qY:=(f3 qY (U 2 512 []) (by decide +kernel))
  exact X oG q3 (by decide +kernel)
def fq:=0xe44ce44ce44ce44c
def io:List Nat:=[0,1,2,3]
def q0:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,3,11)]
theorem kU:Bp fq io q0:=by decide +kernel
def re:List ac:=[(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],true),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def oJ:List ac:=re
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kV:A io fq oJ :=
  (show A io fq re from an (al (m:=0x6421) gq iG (by decide +kernel)) (an (al (m:=0x6412) kB pP (by decide +kernel)) (an (al (m:=0x6142) jG ou (by decide +kernel)) (an (al (m:=0x1642) jG ou (by decide +kernel)) (aX)))))
def qZ:=(BC (JC 32 4 0xc4100))
def sg:=ab oJ qZ
def rb:Tabs:=((Index.flatten qZ).map (ay true oJ),[],[[]],[2,3,6,10,13,14,15],[0,1,4,5,7,8,9,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rc:aq true io fq rb :=
  ak (af kV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j7:Cf io fq q0 rb 4 7 9 sg:=O kU rc (D _ _) (by decide +kernel)
def sw:be:=K 9 0x154 8 1365 [0x2a3]
def kW:=F Wd 69 ((U 64 85 [0x36bacaa0]).take 5)
def sh:=(B kW)
def rd:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ra:Lo io fq 6:=by
  have f4:=S j7 (nx:=B []) (nl:=0) (Z fq 3) rfl rfl
  have q4:L fq 4 kW:=(f4 kW (U 4 256 [0x2]) (by decide +kernel))
  have e4:1 = kW.length:=by decide +kernel
  have f5:=S j7 (nx:=sh) q4 e4 rfl
  have q5:L fq 5 rd:=(f5 rd (Y sw 4 8 [0x30248aaaaffff]) (by decide +kernel))
  exact X kU q5 (by decide +kernel)
def fX:=0xf44cf44cf44cf44c
def ip:List Nat:=[0,1,2,3]
def rg:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,3,11)]
theorem oK:Bp fX ip rg:=by decide +kernel
def rk:List ac:=[(0xaaaa,4,[1,2,3],false)]
def oL:List ac:=rk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kX:A ip fX oL :=
  (show A ip fX rk from an (al (m:=0x6421) gq iG (by decide +kernel)) (aX))
def rf:=(BC (JC 16 1 0x0))
def sj:=ab oL rf
def rh:Tabs:=((Index.flatten rf).map (ay true oL),[],[],[2,3,6,10,12,13,14,15],[0,1,4,5,7,8,9,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ri:aq true ip fX rh :=
  ak (af kX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oM:Cf ip fX rg rh 1 8 8 sj:=O oK ri (D _ _) (by decide +kernel)
def rj:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem si:Lo ip fX 5:=by
  have f4:=S oM (nx:=B []) (nl:=0) (Z fX 3) rfl rfl
  have q4:L fX 4 rj:=(f4 rj (U 2 512 [0x0]) (by decide +kernel))
  exact X oK q4 (by decide +kernel)
def fY:=0xf4e44c4cf4e44c4c
def iq:List Nat:=[0,1,2,3,4]
def rm:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,20,28),(4,3,19)]
theorem oN:Bp fY iq rm:=by decide +kernel
def rt:List ac:=[(0xff00ff,6,[0,1,2,4],false)]
def oO:List ac:=rt
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kY:A iq fY oO :=
  (show A iq fY rt from an (al (m:=0x80642) kU ra (by decide +kernel)) (aX))
def rl:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314214114012312212112010)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def sl:=ab oO rl
def rq:Tabs:=((Index.flatten rl).map (ay true oO),[],[],[2,3,6,10,11,14,18,21,22,23,26,28,29,30,31],[0,1,4,5,7,8,9,12,13,15,16,17,19,20,24,27])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rr:aq true iq fY rq :=
  ak (af kY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oP:Cf iq fY rm rq 25 15 16 sl:=O oN rr (D _ _) (by decide +kernel)
def sy:be:=K 51 0x7e4c9c993c4c8 32 819 [0x25183dcd62d4941cc520c41ce2f6ad260]
def rs:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sk:Lo iq fY 7:=by
  have f6:=S oP (nx:=B []) (nl:=0) (Z fY 5) rfl rfl
  have q6:L fY 6 rs:=(f6 rs (Y sy 25 32 [0x40a97290221fdf02f3f75e71fb6c0acbcd38c3f5d]) (by decide +kernel))
  exact X oN q6 (by decide +kernel)
def gx:=0x4e4e4e4e4e4e4e4e
def j8:List Nat:=[0,1,2]
def rv:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem oQ:Bp gx j8 rv:=by decide +kernel
def oR:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:A j8 gx oR :=
  aX
def ru:=(BC [])
def sn:=ab oR ru
def rx:Tabs:=((Index.flatten ru).map (ay true oR),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ry:aq true j8 gx rx :=
  ak (af kZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oS:Cf j8 gx rv rx 0 4 4 sn:=O oQ ry (D _ _) (by decide +kernel)
def rA:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sm:Lo j8 gx 3:=by
  have f2:=S oS (nx:=B []) (nl:=0) (Z gx 1) rfl rfl
  have q2:L gx 2 rA:=(f2 rA (U 2 512 []) (by decide +kernel))
  exact X oQ q2 (by decide +kernel)
def gy:=0xff4eff4cff4eff4c
def j9:List Nat:=[0,1,2,3,4]
def rC:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,1,17)]
theorem oT:Bp gy j9 rC:=by decide +kernel
def oU:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k0:A j9 gy oU :=
  aX
def rB:=(BC [])
def sp:=ab oU rB
def rD:Tabs:=((Index.flatten rB).map (ay true oU),[],[],[2,3,6,8,9,12,13,15,17,18,19,22,24,28,29,31],[0,1,4,5,7,16,20,21,23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rE:aq true j9 gy rD :=
  ak (af k0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oV:Cf j9 gy rC rD 0 16 9 sp:=O oT rE (D _ _) (by decide +kernel)
def rF:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem so:Lo j9 gy 5:=by
  have f4:=S oV (nx:=B []) (nl:=0) (Z gy 3) rfl rfl
  have q4:L gy 4 rF:=(f4 rF (U 2 512 []) (by decide +kernel))
  exact X oT q4 (by decide +kernel)
def gz:=0xd8d8d8d8d8d8d8d8
def kf:List Nat:=[0,1,2]
def rH:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem kc:Bp gz kf rH:=by decide +kernel
def oX:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k3:A kf gz oX :=
  aX
def rG:=(BC [])
def sq:=ab oX rG
def rI:Tabs:=((Index.flatten rG).map (ay true oX),[],[],[3,4,6,7],[0,1,2,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rJ:aq true kf gz rI :=
  ak (af k3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oY:Cf kf gz rH rI 0 4 4 sq:=O kc rJ (D _ _) (by decide +kernel)
def rK:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oW:Lo kf gz 3:=by
  have f2:=S oY (nx:=B []) (nl:=0) (Z gz 1) rfl rfl
  have q2:L gz 2 rK:=(f2 rK (U 2 512 []) (by decide +kernel))
  exact X kc q2 (by decide +kernel)
def df:=0x6060606060606060
def fK:List Nat:=[0,1,2]
def ln:List (Nat × Nat × Nat):=[(0,4,5),(1,4,6),(2,1,5)]
theorem fJ:Bp df fK ln:=by decide +kernel
def iJ:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:A fK df iJ :=
  aX
def lm:=(BC [])
def pg:=ab iJ lm
def lp:Tabs:=((Index.flatten lm).map (ay true iJ),[],[[],[0]],[5,6],[0,1,2,3,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nZ:aq true fK df lp :=
  ak (af iK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fd:Cf fK df ln lp 0 2 6 pg:=O fJ nZ (D _ _) (by decide +kernel)
def rS:be:=K 17 0x1d264 128 585 [0x2e4a4e2aa40707d5]
def gN:=F Wd 69 ((U 128 73 [0x25391498f]).take 5)
def ph:=(B gN)
def gO:=F Wd 69 (Y rS 85 128 [0x3cabf4])
def pi:=(B gO)
def lq:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iI:Lo fK df 4:=by
  have f1:=S fd (nx:=B []) (nl:=0) (Z df 0) rfl rfl
  have q1:L df 1 gN:=(f1 gN (U 2 512 []) (by decide +kernel))
  have e1:2 = gN.length:=by decide +kernel
  have f2:=S fd (nx:=ph) q1 e1 rfl
  have q2:L df 2 gO:=(f2 gO (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = gO.length:=by decide +kernel
  have f3:=S fd (nx:=pi) q2 e2 rfl
  have q3:L df 3 lq:=(f3 lq (U 4 256 [0x39]) (by decide +kernel))
  exact X fJ q3 (by decide +kernel)
def dg:=0xe6e6e6e6e6e6e6e6
def fM:List Nat:=[0,1,2]
def ls:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem fL:Bp dg fM ls:=by decide +kernel
def iM:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iN:A fM dg iM :=
  aX
def lr:=(BC [])
def pj:=ab iM lr
def lu:Tabs:=((Index.flatten lr).map (ay true iM),[],[[],[0]],[1,2,5,6,7],[0,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5:aq true fM dg lu :=
  ak (af iN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fe:Cf fM dg ls lu 0 5 3 pj:=O fL n5 (D _ _) (by decide +kernel)
def rT:be:=K 15 0x7914 128 585 [0x5c707075482ac5]
def gP:=F Wd 69 ((U 64 85 [0xa8e]).take 2)
def pk:=(B gP)
def gQ:=F Wd 69 (Y rT 85 128 [0xb3863])
def pl:=(B gQ)
def lv:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:Lo fM dg 4:=by
  have f1:=S fe (nx:=B []) (nl:=0) (Z dg 0) rfl rfl
  have q1:L dg 1 gP:=(f1 gP (U 2 512 []) (by decide +kernel))
  have e1:1 = gP.length:=by decide +kernel
  have f2:=S fe (nx:=pk) q1 e1 rfl
  have q2:L dg 2 gQ:=(f2 gQ (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gQ.length:=by decide +kernel
  have f3:=S fe (nx:=pl) q2 e2 rfl
  have q3:L dg 3 lv:=(f3 lv (U 4 256 [0xb1]) (by decide +kernel))
  exact X fL q3 (by decide +kernel)
def cO:=0xe6a0e6a0e6a0e6a0
def ew:List Nat:=[0,1,2,3]
def lx:List (Nat × Nat × Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,1,9)]
theorem gR:Bp cO ew lx:=by decide +kernel
def lB:List ac:=[(0xcccc,3,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def iO:List ac:=lB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iP:A ew cO iO :=
  (show A ew cO lB from an (al (m:=0x6412) kc oW (by decide +kernel)) (an (al (m:=0x6042) fJ iI (by decide +kernel)) (an (al (m:=0x1642) fL iL (by decide +kernel)) (aX))))
def lw:=(BC (JC 32 4 0x4288208))
def pm:=ab iO lw
def lz:Tabs:=((Index.flatten lw).map (ay true iO),[],[[]],[5,7,9,10,13,14,15],[0,1,2,3,4,6,8,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6:aq true ew cO lz :=
  ak (af iP (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ff:Cf ew cO lx lz 4 7 9 pm:=O gR n6 (D _ _) (by decide +kernel)
def pn:be:=K 21 0x1e8e44 128 585 [0x116aaf6c6cd110eb9520]
def gS:=F Wd 69 (Y pn 85 128 [0x1678f30d])
def po:=(B gS)
def gT:=F Wd 69 (Y pn 85 128 [0x598efb315f705])
def pq:=(B gT)
def lA:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ly:Lo ew cO 6:=by
  have f3:=S ff (nx:=B []) (nl:=0) (Z cO 2) rfl rfl
  have q3:L cO 3 gS:=(f3 gS (U 2 512 []) (by decide +kernel))
  have e3:2 = gS.length:=by decide +kernel
  have f4:=S ff (nx:=po) q3 e3 rfl
  have q4:L cO 4 gT:=(f4 gT (U 8 170 [0x8456c0]) (by decide +kernel))
  have e4:3 = gT.length:=by decide +kernel
  have f5:=S ff (nx:=pq) q4 e4 rfl
  have q5:L cO 5 lA:=(f5 lA (U 8 170 [0x249240009244000a96]) (by decide +kernel))
  exact X gR q5 (by decide +kernel)
def dh:=0x9c9c9c9c9c9c9c9c
def fN:List Nat:=[0,1,2]
def lD:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem gU:Bp dh fN lD:=by decide +kernel
def iQ:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:A fN dh iQ :=
  aX
def lC:=(BC [])
def pt:=ab iQ lC
def lF:Tabs:=((Index.flatten lC).map (ay true iQ),[],[[]],[2,3,4,7],[0,1,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7:aq true fN dh lF :=
  ak (af iR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fg:Cf fN dh lD lF 0 4 4 pt:=O gU n7 (D _ _) (by decide +kernel)
def rU:be:=K 19 0x78698 128 585 [0x9d55ca90478ccce45]
def gV:=F Wd 69 ((U 64 85 [0xa93]).take 2)
def pu:=(B gV)
def gW:=F Wd 69 (Y rU 85 128 [0x71c1a81d24ef])
def pv:=(B gW)
def lG:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lE:Lo fN dh 4:=by
  have f1:=S fg (nx:=B []) (nl:=0) (Z dh 0) rfl rfl
  have q1:L dh 1 gV:=(f1 gV (U 2 512 []) (by decide +kernel))
  have e1:1 = gV.length:=by decide +kernel
  have f2:=S fg (nx:=pu) q1 e1 rfl
  have q2:L dh 2 gW:=(f2 gW (U 2 512 [0x0]) (by decide +kernel))
  have e2:5 = gW.length:=by decide +kernel
  have f3:=S fg (nx:=pv) q2 e2 rfl
  have q3:L dh 3 lG:=(f3 lG (U 8 170 [0x1423]) (by decide +kernel))
  exact X gU q3 (by decide +kernel)
def di:=0x1414141414141414
def fO:List Nat:=[0,1,2]
def lI:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem iS:Bp di fO lI:=by decide +kernel
def iT:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:A fO di iT :=
  aX
def lH:=(BC [])
def px:=ab iT lH
def lJ:Tabs:=((Index.flatten lH).map (ay true iT),[],[[],[1]],[2,4],[0,1,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8:aq true fO di lJ :=
  ak (af iU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fh:Cf fO di lI lJ 0 2 6 px:=O iS n8 (D _ _) (by decide +kernel)
def rV:be:=K 17 0x1d264 128 585 [0x20564e2b35ca88d5]
def gX:=F Wd 69 ((U 128 73 [0x335714991]).take 5)
def py:=(B gX)
def gY:=F Wd 69 (Y rV 85 128 [0x257bbc])
def pz:=(B gY)
def lK:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pw:Lo fO di 4:=by
  have f1:=S fh (nx:=B []) (nl:=0) (Z di 0) rfl rfl
  have q1:L di 1 gX:=(f1 gX (U 2 512 []) (by decide +kernel))
  have e1:2 = gX.length:=by decide +kernel
  have f2:=S fh (nx:=py) q1 e1 rfl
  have q2:L di 2 gY:=(f2 gY (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = gY.length:=by decide +kernel
  have f3:=S fh (nx:=pz) q2 e2 rfl
  have q3:L di 3 lK:=(f3 lK (U 4 256 [0x93]) (by decide +kernel))
  exact X iS q3 (by decide +kernel)
def cP:=0x194c194c194c194c
def ex:List Nat:=[0,1,2,3]
def lM:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,0,8)]
theorem gZ:Bp cP ex lM:=by decide +kernel
def lQ:List ac:=[(0xcccc,3,[0,2,3],true),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],true)]
def iV:List ac:=lQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iW:A ex cP iV :=
  (show A ex cP lQ from an (al (m:=0x6412) kc oW (by decide +kernel)) (an (al (m:=0x6042) gU lE (by decide +kernel)) (an (al (m:=0x6142) iS pw (by decide +kernel)) (an (al (m:=0x1642) fL iL (by decide +kernel)) (aX)))))
def lL:=(BC (JC 32 9 0x871238a191c818821a50528))
def pA:=ab iV lL
def lO:Tabs:=((Index.flatten lL).map (ay true iV),[],[[]],[2,3,6,8,11,12],[0,1,4,5,7,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9:aq true ex cP lO :=
  ak (af iW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fi:Cf ex cP lM lO 9 6 10 pA:=O gZ n9 (D _ _) (by decide +kernel)
def pB:be:=K 19 0x75298 128 585 [0x1516aa6901b2315b2e]
def g0:=F Wd 69 (Y pB 85 128 [0x27a3c79bc7b1])
def pC:=(B g0)
def g1:=F Wd 69 (Y pB 85 128 [0x147b38f6f23d1])
def pD:=(B g1)
def lP:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lN:Lo ex cP 6:=by
  have f3:=S fi (nx:=B []) (nl:=0) (Z cP 2) rfl rfl
  have q3:L cP 3 g0:=(f3 g0 (U 8 170 [0xb2]) (by decide +kernel))
  have e3:3 = g0.length:=by decide +kernel
  have f4:=S fi (nx:=pC) q3 e3 rfl
  have q4:L cP 4 g1:=(f4 g1 (U 16 128 [0xab43082282229a28147903]) (by decide +kernel))
  have e4:3 = g1.length:=by decide +kernel
  have f5:=S fi (nx:=pD) q4 e4 rfl
  have q5:L cP 5 lP:=(f5 lP (U 16 128 [0x4444030000a44444030000955b]) (by decide +kernel))
  exact X gZ q5 (by decide +kernel)
def d8:=0xacacacacacacacac
def fP:List Nat:=[0,1,2]
def lS:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem iX:Bp d8 fP lS:=by decide +kernel
def iY:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:A fP d8 iY :=
  aX
def lR:=(BC [])
def pF:=ab iY lR
def lT:Tabs:=((Index.flatten lR).map (ay true iY),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oa:aq true fP d8 lT :=
  ak (af iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:Cf fP d8 lS lT 0 4 4 pF:=O iX oa (D _ _) (by decide +kernel)
def lU:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pE:Lo fP d8 3:=by
  have f2:=S kx (nx:=B []) (nl:=0) (Z d8 1) rfl rfl
  have q2:L d8 2 lU:=(f2 lU (U 2 512 []) (by decide +kernel))
  exact X iX q2 (by decide +kernel)
def d9:=0xaaecaaecaaecaaec
def fQ:List Nat:=[0,1,2,3]
def lW:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem g2:Bp d9 fQ lW:=by decide +kernel
def i0:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:A fQ d9 i0 :=
  aX
def lV:=(BC [])
def pG:=ab i0 lV
def lY:Tabs:=((Index.flatten lV).map (ay true i0),[],[],[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ob:aq true fQ d9 lY :=
  ak (af i3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:Cf fQ d9 lW lY 0 9 7 pG:=O g2 ob (D _ _) (by decide +kernel)
def lZ:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lX:Lo fQ d9 4:=by
  have f3:=S ky (nx:=B []) (nl:=0) (Z d9 2) rfl rfl
  have q3:L d9 3 lZ:=(f3 lZ (U 2 512 []) (by decide +kernel))
  exact X g2 q3 (by decide +kernel)
def cQ:=0x5a0c5a0c5a0c5a0c
def ey:List Nat:=[0,1,2,3]
def l3:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9)]
theorem g3:Bp cQ ey l3:=by decide +kernel
def l7:List ac:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],true),(0xf0f,3,[0,1,3],false)]
def i4:List ac:=l7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:A ey cQ i4 :=
  (show A ey cQ l7 from an (al (m:=0x6420) gq iG (by decide +kernel)) (an (al (m:=0x6402) fJ iI (by decide +kernel)) (an (al (m:=0x6412) gU lE (by decide +kernel)) (an (al (m:=0x6042) iX pE (by decide +kernel)) (aX)))))
def l0:=(BC (JC 32 8 0x474e2084347521a50e20))
def pH:=ab i4 l0
def l5:Tabs:=((Index.flatten l0).map (ay true i4),[],[[]],[2,3,9,11,12,14],[0,1,4,5,6,7,8,10,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oc:aq true ey cQ l5 :=
  ak (af i5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fj:Cf ey cQ l3 l5 8 6 10 pH:=O g3 oc (D _ _) (by decide +kernel)
def pI:be:=K 19 0x75298 128 585 [0x1516aa5db3d151502e]
def rW:be:=K 17 0x1f814 16 1024 [0x736580412]
def g4:=F Wd 69 (Y pI 85 128 [0x34e3d27bc7b1])
def pJ:=(B g4)
def g5:=F Wd 69 (Y pI 85 128 [0x19a75a9ef53a1])
def pK:=(B g5)
def l6:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l4:Lo ey cQ 6:=by
  have f3:=S fj (nx:=B []) (nl:=0) (Z cQ 2) rfl rfl
  have q3:L cQ 3 g4:=(f3 g4 (U 4 256 [0x1d]) (by decide +kernel))
  have e3:3 = g4.length:=by decide +kernel
  have f4:=S fj (nx:=pJ) q3 e3 rfl
  have q4:L cQ 4 g5:=(f4 g5 (U 16 128 [0x45a0989221122100217845]) (by decide +kernel))
  have e4:3 = g5.length:=by decide +kernel
  have f5:=S fj (nx:=pK) q4 e4 rfl
  have q5:L cQ 5 l6:=(f5 l6 (Y rW 8 16 [0x30df4df53d54f52d555555]) (by decide +kernel))
  exact X g3 q5 (by decide +kernel)
def dD:=0xfaaefaaefaaefaae
def ez:List Nat:=[0,1,2,3]
def l9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem i6:Bp dD ez l9:=by decide +kernel
def me:List ac:=[(0x5555,4,[1,2,3],false)]
def i7:List ac:=me
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i8:A ez dD i7 :=
  (show A ez dD me from an (al (m:=0x6420) gq iG (by decide +kernel)) (aX))
def l8:=(BC (JC 16 5 0x4214112212110))
def pM:=ab i7 l8
def mc:Tabs:=((Index.flatten l8).map (ay true i7),[],[],[1,2,3,5,7,9,11,12,13,14,15],[0,4,6,8,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem od:aq true ez dD mc :=
  ak (af i8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:Cf ez dD l9 mc 5 11 5 pM:=O i6 od (D _ _) (by decide +kernel)
def md:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pL:Lo ez dD 5:=by
  have f4:=S kA (nx:=B []) (nl:=0) (Z dD 3) rfl rfl
  have q4:L dD 4 md:=(f4 md (U 8 170 [0x23440000]) (by decide +kernel))
  exact X i6 q4 (by decide +kernel)
def cw:=0xfa5aae0cfa5aae0c
def eA:List Nat:=[0,1,2,3,4]
def mg:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
theorem jc:Bp cw eA mg:=by decide +kernel
def mj:List ac:=[(0x550055,4,[1,2,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,6,[0,2,3,4],true),(0xf0f0f0f,4,[0,1,3,4],false),(0x30303030,3,[0,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,5,[0,1,2,4],false),(0x33330000,4,[0,2,3],false)]
def jd:List ac:=mj
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:A eA cw jd :=
  (show A eA cw mj from an (al (m:=0x60420) gq iG (by decide +kernel)) (an (al (m:=0x86402) gR ly (by decide +kernel)) (an (al (m:=0x86412) gZ lN (by decide +kernel)) (an (al (m:=0x86042) g2 lX (by decide +kernel)) (an (al (m:=0x64102) kc oW (by decide +kernel)) (an (al (m:=0x80642) g3 l4 (by decide +kernel)) (an (al (m:=0x81642) i6 pL (by decide +kernel)) (an (al (m:=0x16402) fL iL (by decide +kernel)) (aX)))))))))
def mf:=(IC 16 (BC (JC 32 16 0xc019d2cc9654b2258d2c2960491a4892429204a1092809)) (IC 16 (BC (JC 64 16 0x8963498d16742290b964422909143a48d1e23084a4308282145069)) (BC (JC 64 12 0x6ba59d16445a296367298daea63c63880a63a5018ca8a632a258ca))))
def pU:=ab jd mf
def mh:Tabs:=((Index.flatten mf).map (ay true jd),[],[[]],[2,3,9,10,13,15,17,19,20,22,25,27,28,29,30,31],[0,1,4,5,6,7,8,12,14,16,18,21,23,24,26])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem og:aq true eA cw mh :=
  ak (af je (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dX:Cf eA cw mg mh 44 16 15 pU:=O jc og (D _ _) (by decide +kernel)
def oh:be:=K 43 0x7361b297264 128 585 [0x1fae8ac96c65480c0b07564368edd9b1488c98c]
def pV:be:=K 89 0x1f68b2723631be4c9c99384 64 682 [0x146919c95eaa686194d01ac05e12334a3c29a592286075b58c2c81c50c07dcad5392]
def g6:=F Wd 69 (Y oh 85 128 [0x7b380dfab32])
def pX:=(B g6)
def g7:=F Wd 69 (Y oh 85 128 [0xf9a85e10c97c6702f8ca1b7b0ced6c67695bdaa717b3952])
def pY:=(B g7)
def g8:=F Wd 69 (Y oh 85 128 [0x1f287c78d53b7c676b7c6741be3395bd9d2])
def pZ:=(B g8)
def mi:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pT:Lo eA cw 8:=by
  have f4:=S dX (nx:=B []) (nl:=0) (Z cw 3) rfl rfl
  have q4:L cw 4 g6:=(f4 g6 (U 2 512 []) (by decide +kernel))
  have e4:2 = g6.length:=by decide +kernel
  have f5:=S dX (nx:=pX) q4 e4 rfl
  have q5:L cw 5 g7:=(f5 g7 (U 64 85 [0x512b160955120957e28607e79a57a46c168eb1d05a52d]) (by decide +kernel))
  have e5:8 = g7.length:=by decide +kernel
  have f6:=S dX (nx:=pY) q5 e5 rfl
  have q6:L cw 6 g8:=(f6 g8 (Y pV 44 64 [0x37103beffd888a9b16588b0f951b8dc739f39ce7cdc77b0d24880925f49b1557db391673e8de272c364cad3ddddfbbbbbbf764924937777ffffffffff7774280,0x35f2b12c6482371c888f1c350a53a5294e94e4e1274eb4e38ccce14b71dcf3f5d4f3f592f0b0a52e5400a5f96f302db63b1e788fd7155fbecb0e5879dc833031,0x2ddef918fd6dd60575d71295af572b95]) (by decide +kernel))
  have e6:6 = g8.length:=by decide +kernel
  have f7:=S dX (nx:=pZ) q6 e6 rfl
  have q7:L cw 7 mi:=(f7 mi (Y pV 44 64 [0x4002d3bdf03000db0b6db6db0b6bce5e0b0c002e3989cdb6]) (by decide +kernel))
  exact X jc q7 (by decide +kernel)
def ea:=0xf4a0f4a0f4a0f4a0
def fR:List Nat:=[0,1,2,3]
def ml:List (Nat × Nat × Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,2,10)]
theorem jf:Bp ea fR ml:=by decide +kernel
def jg:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:A fR ea jg :=
  aX
def mk:=(BC [])
def p5:=ab jg mk
def mm:Tabs:=((Index.flatten mk).map (ay true jg),[],[],[5,7,10,12,13,14,15],[0,1,2,3,4,6,8,9,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oi:aq true fR ea mm :=
  ak (af jh (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Cf fR ea ml mm 0 7 9 p5:=O jf oi (D _ _) (by decide +kernel)
def mn:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p4:Lo fR ea 4:=by
  have f3:=S kF (nx:=B []) (nl:=0) (Z ea 2) rfl rfl
  have q3:L ea 3 mn:=(f3 mn (U 2 512 []) (by decide +kernel))
  exact X jf q3 (by decide +kernel)
def dj:=0x4848484848484848
def fS:List Nat:=[0,1,2]
def mq:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6)]
theorem ji:Bp dj fS mq:=by decide +kernel
def jj:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jk:A fS dj jj :=
  aX
def mo:=(BC [])
def p7:=ab jj mo
def mr:Tabs:=((Index.flatten mo).map (ay true jj),[],[[],[1,0,1]],[3,6],[0,1,2,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oj:aq true fS dj mr :=
  ak (af jk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf fS dj mq mr 0 2 6 p7:=O ji oj (D _ _) (by decide +kernel)
def r0:be:=K 17 0x1d264 128 585 [0x2a4a462ae406c455]
def g9:=F Wd 69 ((U 128 73 [0x253714888]).take 5)
def p8:=(B g9)
def hA:=F Wd 69 (Y r0 85 128 [0x27abf4])
def p9:=(B hA)
def mt:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p6:Lo fS dj 4:=by
  have f1:=S fm (nx:=B []) (nl:=0) (Z dj 0) rfl rfl
  have q1:L dj 1 g9:=(f1 g9 (U 2 512 []) (by decide +kernel))
  have e1:2 = g9.length:=by decide +kernel
  have f2:=S fm (nx:=p8) q1 e1 rfl
  have q2:L dj 2 hA:=(f2 hA (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = hA.length:=by decide +kernel
  have f3:=S fm (nx:=p9) q2 e2 rfl
  have q3:L dj 3 mt:=(f3 mt (U 4 256 [0x39]) (by decide +kernel))
  exact X ji q3 (by decide +kernel)
def dE:=0x4800480048004800
def eB:List Nat:=[0,1,2,3]
def mv:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,10,14),(3,3,11)]
theorem jl:Bp dE eB mv:=by decide +kernel
def my:List ac:=[(0xcccc,4,[0,2,3],false)]
def jm:List ac:=my
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:A eB dE jm :=
  (show A eB dE my from an (al (m:=0x6412) fJ iI (by decide +kernel)) (aX))
def mu:=(BC (JC 16 5 0x4714414314010))
def qb:=ab jm mu
def mw:Tabs:=((Index.flatten mu).map (ay true jm),[],[],[11,14],[0,1,2,3,4,5,6,7,8,9,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ok:aq true eB dE mw :=
  ak (af jn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf eB dE mv mw 5 2 14 qb:=O jl ok (D _ _) (by decide +kernel)
def mx:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qa:Lo eB dE 5:=by
  have f4:=S kG (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 mx:=(f4 mx (U 8 170 [0x4600000440]) (by decide +kernel))
  exact X jl q4 (by decide +kernel)
def dF:=0xfa48aa00fa48aa00
def eC:List Nat:=[0,1,2,3,4]
def mB:List (Nat × Nat × Nat):=[(0,8,9),(1,17,19),(2,18,22),(3,1,9),(4,3,19)]
theorem jo:Bp dF eC mB:=by decide +kernel
def mE:List ac:=[(0xcccccccc,6,[0,2,3,4],false)]
def jp:List ac:=mE
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jq:A eC dF jp :=
  (show A eC dF mE from an (al (m:=0x86412) gR ly (by decide +kernel)) (aX))
def mA:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016716410)) (BC (JC 16 9 0x6b16a1691681661651471461451)))
def qd:=ab jp mA
def mC:Tabs:=((Index.flatten mA).map (ay true jp),[],[],[9,11,13,15,19,22,25,27,28,29,30,31],[1,3,5,6,7,8,10,12,14,17,18,20,21,23,24,26])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ol:aq true eC dF mC :=
  ak (af jq (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:Cf eC dF mB mC 25 12 16 qd:=O jo ol (D _ _) (by decide +kernel)
def r5:be:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def mD:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qc:Lo eC dF 7:=by
  have f6:=S kH (nx:=B []) (nl:=0) (Z dF 5) rfl rfl
  have q6:L dF 6 mD:=(f6 mD (Y r5 25 32 [0x1ca6216b7f7eb5bcfdd700009c7edbacbcd38c3f5d0]) (by decide +kernel))
  exact X jo q6 (by decide +kernel)
def ec:=0x84c084c084c084c
def fT:List Nat:=[0,1,2,3]
def mG:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,3,7),(3,2,10)]
theorem jr:Bp ec fT mG:=by decide +kernel
def js:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:A fT ec js :=
  aX
def mF:=(BC [])
def qf:=ab js mF
def mH:Tabs:=((Index.flatten mF).map (ay true js),[],[],[2,3,6,11],[0,1,4,5,7,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem om:aq true fT ec mH :=
  ak (af jt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:Cf fT ec mG mH 0 4 12 qf:=O jr om (D _ _) (by decide +kernel)
def mI:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qe:Lo fT ec 4:=by
  have f3:=S kI (nx:=B []) (nl:=0) (Z ec 2) rfl rfl
  have q3:L ec 3 mI:=(f3 mI (U 2 512 []) (by decide +kernel))
  exact X jr q3 (by decide +kernel)
def dk:=0x8484848484848484
def fU:List Nat:=[0,1,2]
def mK:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,2,6)]
theorem ju:Bp dk fU mK:=by decide +kernel
def jv:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:A fU dk jv :=
  aX
def mJ:=(BC [])
def qh:=ab jv mJ
def mL:Tabs:=((Index.flatten mJ).map (ay true jv),[],[[],[1,0,1]],[2,7],[0,1,3,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oo:aq true fU dk mL :=
  ak (af jw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf fU dk mK mL 0 2 6 qh:=O ju oo (D _ _) (by decide +kernel)
def r6:be:=K 13 0x1c94 128 585 [0xb901b10aaac5]
def hD:=F Wd 69 ((U 32 102 [0x368]).take 2)
def qi:=(B hD)
def hF:=F Wd 69 (Y r6 85 128 [0xfa899])
def qj:=(B hF)
def mM:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qg:Lo fU dk 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z dk 0) rfl rfl
  have q1:L dk 1 hD:=(f1 hD (U 2 512 []) (by decide +kernel))
  have e1:1 = hD.length:=by decide +kernel
  have f2:=S fn (nx:=qi) q1 e1 rfl
  have q2:L dk 2 hF:=(f2 hF (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = hF.length:=by decide +kernel
  have f3:=S fn (nx:=qj) q2 e2 rfl
  have q3:L dk 3 mM:=(f3 mM (U 4 256 [0x39]) (by decide +kernel))
  exact X ju q3 (by decide +kernel)
def dG:=0x84c084c084c084c0
def eD:List Nat:=[0,1,2,3]
def mO:List (Nat × Nat × Nat):=[(0,10,11),(1,4,6),(2,2,6),(3,2,10)]
theorem jx:Bp dG eD mO:=by decide +kernel
def mR:List ac:=[(0x5555,4,[1,2,3],false)]
def jy:List ac:=mR
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:A eD dG jy :=
  (show A eD dG mR from an (al (m:=0x6420) kB pP (by decide +kernel)) (aX))
def mN:=(BC (JC 16 5 0x4214012212010))
def ql:=ab jy mN
def mP:Tabs:=((Index.flatten mN).map (ay true jy),[],[],[6,7,10,15],[0,1,2,3,4,5,8,9,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oq:aq true eD dG mP :=
  ak (af jz (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:Cf eD dG mO mP 5 4 12 ql:=O jx oq (D _ _) (by decide +kernel)
def mQ:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qk:Lo eD dG 5:=by
  have f4:=S kJ (nx:=B []) (nl:=0) (Z dG 3) rfl rfl
  have q4:L dG 4 mQ:=(f4 mQ (U 8 170 [0x11a200000]) (by decide +kernel))
  exact X jx q4 (by decide +kernel)
def dH:=0x48440c0048440c0
def eE:List Nat:=[0,1,2,3,4]
def mT:List (Nat × Nat × Nat):=[(0,14,15),(1,4,6),(2,2,6),(3,7,15),(4,2,18)]
theorem jA:Bp dH eE mT:=by decide +kernel
def mW:List ac:=[(0xcccccccc,6,[0,2,3,4],false)]
def jB:List ac:=mW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jC:A eE dH jB :=
  (show A eE dH mW from an (al (m:=0x86412) gZ lN (by decide +kernel)) (aX))
def mS:=(IC 16 (BC (JC 16 16 0x4516216014314112312212112014614416316114214010)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def qn:=ab jB mS
def mU:Tabs:=((Index.flatten mS).map (ay true jB),[],[],[6,7,14,18,23,26],[0,2,3,4,5,10,12,15,16,19,21,22,24,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem os:aq true eE dH mU :=
  ak (af jC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Cf eE dH mT mU 25 6 16 qn:=O jA os (D _ _) (by decide +kernel)
def r7:be:=K 51 0x7e4c9c993c4c8 32 819 [0x317b56939460f7358b525073148310720]
def mV:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qm:Lo eE dH 7:=by
  have f6:=S kK (nx:=B []) (nl:=0) (Z dH 5) rfl rfl
  have q6:L dH 6 mV:=(f6 mV (Y r7 25 32 [0x1fdfbcfdd79c7edad6eb500000a5af392f34a538c630fd740]) (by decide +kernel))
  exact X jA q6 (by decide +kernel)
def ed:=0xb8b8b8b8b8b8b8b8
def fV:List Nat:=[0,1,2]
def mY:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem jD:Bp ed fV mY:=by decide +kernel
def jE:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jF:A fV ed jE :=
  aX
def mX:=(BC [])
def qp:=ab jE mX
def mZ:Tabs:=((Index.flatten mX).map (ay true jE),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ot:aq true fV ed mZ :=
  ak (af jF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf fV ed mY mZ 0 4 4 qp:=O jD ot (D _ _) (by decide +kernel)
def m5:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qo:Lo fV ed 3:=by
  have f2:=S kL (nx:=B []) (nl:=0) (Z ed 1) rfl rfl
  have q2:L ed 2 m5:=(f2 m5 (U 2 512 []) (by decide +kernel))
  exact X jD q2 (by decide +kernel)
def dI:=0xbab8faf0bab8faf0
def eF:List Nat:=[0,1,2,3,4]
def m7:List (Nat × Nat × Nat):=[(0,8,9),(1,17,19),(2,0,4),(3,1,9),(4,3,19)]
theorem jI:Bp dI eF m7:=by decide +kernel
def na:List ac:=[(0xcccccccc,4,[0,2,3,4],false)]
def jJ:List ac:=na
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:A eF dI jJ :=
  (show A eF dI na from an (al (m:=0x86412) g2 lX (by decide +kernel)) (aX))
def m6:=(BC (JC 16 1 0x0))
def qx:=ab jJ m6
def m8:Tabs:=((Index.flatten m6).map (ay true jJ),[],[],[4,5,6,7,9,11,12,14,19,20,21,23,25,27,28,31],[0,1,2,3,8,10,16,17,18,22,24,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ox:aq true eF dI m8 :=
  ak (af jK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:Cf eF dI m7 m8 1 16 13 qx:=O jI ox (D _ _) (by decide +kernel)
def m9:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qw:Lo eF dI 5:=by
  have f4:=S kN (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 m9:=(f4 m9 (U 2 512 [0x0]) (by decide +kernel))
  exact X jI q4 (by decide +kernel)
def ee:=0x7474747474747474
def fW:List Nat:=[0,1,2]
def nf:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem jL:Bp ee fW nf:=by decide +kernel
def jM:List ac:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:A fW ee jM :=
  aX
def ne:=(BC [])
def qz:=ab jM ne
def ng:Tabs:=((Index.flatten ne).map (ay true jM),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oy:aq true fW ee ng :=
  ak (af jN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kO:Cf fW ee nf ng 0 4 4 qz:=O jL oy (D _ _) (by decide +kernel)
def nh:=F Wd 69 ((U 64 85 [0x2eaa0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qy:Lo fW ee 3:=by
  have f2:=S kO (nx:=B []) (nl:=0) (Z ee 1) rfl rfl
  have q2:L ee 2 nh:=(f2 nh (U 2 512 []) (by decide +kernel))
  exact X jL q2 (by decide +kernel)
def dJ:=0xff74ba30ff74ba30
def eG:List Nat:=[0,1,2,3,4]
def nj:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,0,4),(3,1,9),(4,2,18)]
theorem jO:Bp dJ eG nj:=by decide +kernel
def np:List ac:=[(0x55555555,4,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],true)]
def jP:List ac:=np
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jQ:A eG dJ jP :=
  (show A eG dJ np from an (al (m:=0x86420) oG sd (by decide +kernel)) (an (al (m:=0x86042) jf p4 (by decide +kernel)) (an (al (m:=0x86142) jr qe (by decide +kernel)) (aX))))
def ni:=(BC (JC 32 3 0x2200))
def qB:=ab jP ni
def nm:Tabs:=((Index.flatten ni).map (ay true jP),[],[],[4,5,9,11,12,15,18,20,21,22,24,25,26,27,30,31],[0,1,2,3,6,7,8,10,14,16,17,19,23])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oz:aq true eG dJ nm :=
  ak (af jQ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Cf eG dJ nj nm 3 16 13 qB:=O jO oz (D _ _) (by decide +kernel)
def nn:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qA:Lo eG dJ 6:=by
  have f5:=S kP (nx:=B []) (nl:=0) (Z dJ 4) rfl rfl
  have q5:L dJ 5 nn:=(f5 nn (U 4 256 [0x90]) (by decide +kernel))
  exact X jO q5 (by decide +kernel)
def cR:=0x74b874b874b874b8
def eH:List Nat:=[0,1,2,3]
def nr:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem hG:Bp cR eH nr:=by decide +kernel
def nw:List ac:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],true),(0xff,3,[0,1,2],false),(0xff00,3,[0,1,2],false)]
def jR:List ac:=nw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:A eH cR jR :=
  (show A eH cR nw from an (al (m:=0x6420) jG ou (by decide +kernel)) (an (al (m:=0x6421) oQ sm (by decide +kernel)) (an (al (m:=0x6042) ji p6 (by decide +kernel)) (an (al (m:=0x6142) ju qg (by decide +kernel)) (an (al (m:=0x642) jD qo (by decide +kernel)) (an (al (m:=0x1642) jL qy (by decide +kernel)) (aX)))))))
def nq:=(BC (JC 64 15 0x28608d19246660208119a44204881901191444502344811))
def qC:=ab jR nq
def nt:Tabs:=((Index.flatten nq).map (ay true jR),[],[[],[2,1,0,1,2]],[3,4,5,7,10,12,13,14],[0,1,2,6,8,9,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oA:aq true eH cR nt :=
  ak (af jS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf eH cR nr nt 15 8 8 qC:=O hG oA (D _ _) (by decide +kernel)
def qD:be:=K 21 0x1f24c4 128 585 [0x1563262315b20086d72a]
def r9:be:=K 31 0x7c871c98 16 1024 [0xb640f29a5dc8731e]
def hH:=F Wd 69 (Y qD 85 128 [0x3173705f075])
def qE:=(B hH)
def hJ:=F Wd 69 (Y qD 85 128 [0x9c1b8d5])
def qF:=(B hJ)
def nu:=F Wd 69 ((U 64 85 [0xdaeaa0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ns:Lo eH cR 6:=by
  have f3:=S fp (nx:=B []) (nl:=0) (Z cR 2) rfl rfl
  have q3:L cR 3 hH:=(f3 hH (U 16 128 [0x78c]) (by decide +kernel))
  have e3:3 = hH.length:=by decide +kernel
  have f4:=S fp (nx:=qE) q3 e3 rfl
  have q4:L cR 4 hJ:=(f4 hJ (U 32 102 [0x844060182522df022c6a]) (by decide +kernel))
  have e4:2 = hJ.length:=by decide +kernel
  have f5:=S fp (nx:=qF) q4 e4 rfl
  have q5:L cR 5 nu:=(f5 nu (Y r9 15 32 [0xaab3d8049b2bc5e5c9562f9741a]) (by decide +kernel))
  exact X hG q5 (by decide +kernel)
def dK:=0x74b830f074b830f0
def eI:List Nat:=[0,1,2,3,4]
def nz:List (Nat × Nat × Nat):=[(0,18,19),(1,12,14),(2,0,4),(3,6,14),(4,3,19)]
theorem jT:Bp dK eI nz:=by decide +kernel
def nC:List ac:=[(0x55555555,6,[1,2,3,4],false),(0xcccccccc,6,[0,2,3,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],true),(0xffff0000,6,[0,1,2,3],false)]
def jU:List ac:=nC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:A eI dK jU :=
  (show A eI dK nC from an (al (m:=0x86420) kU ra (by decide +kernel)) (an (al (m:=0x86412) g3 l4 (by decide +kernel)) (an (al (m:=0x86042) jl qa (by decide +kernel)) (an (al (m:=0x86142) jx qk (by decide +kernel)) (an (al (m:=0x18642) hG ns (by decide +kernel)) (aX))))))
def ny:=(BC (JC 64 5 0x18420200))
def qH:=ab jU ny
def nA:Tabs:=((Index.flatten ny).map (ay true jU),[],[],[4,5,6,7,12,13,19,20,21,23,26,28,29,30],[0,1,2,3,8,9,10,14,15,16,17,18,22,24,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oB:aq true eI dK nA :=
  ak (af jV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:Cf eI dK nz nA 5 14 16 qH:=O jT oB (D _ _) (by decide +kernel)
def sa:be:=K 11 0x6b0 8 1365 [0xa760]
def nB:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qG:Lo eI dK 8:=by
  have f7:=S kQ (nx:=B []) (nl:=0) (Z dK 6) rfl rfl
  have q7:L dK 7 nB:=(f7 nB (Y sa 5 8 [0x36db6da391cffffffffd00060]) (by decide +kernel))
  exact X jT q7 (by decide +kernel)
def dL:=0xffbabafaffbabafa
def eJ:List Nat:=[0,1,2,3,4]
def nE:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,6,14),(4,6,22)]
theorem jW:Bp dL eJ nE:=by decide +kernel
def nH:List ac:=[(0x55555555,5,[1,2,3,4],false)]
def jX:List ac:=nH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:A eJ dL jX :=
  (show A eJ dL nH from an (al (m:=0x86420) oK si (by decide +kernel)) (aX))
def nD:=(BC (JC 16 3 0x2312010))
def qJ:=ab jX nD
def nF:Tabs:=((Index.flatten nD).map (ay true jX),[],[],[1,3,4,5,6,9,11,12,15,17,19,20,23,24,26,30],[0,2,8,10,14,16,18,22])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oC:aq true eJ dL nF :=
  ak (af jY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Cf eJ dL nE nF 3 16 8 qJ:=O jW oC (D _ _) (by decide +kernel)
def nG:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qI:Lo eJ dL 6:=by
  have f5:=S kR (nx:=B []) (nl:=0) (Z dL 4) rfl rfl
  have q5:L dL 5 nG:=(f5 nG (U 4 256 [0x90000]) (by decide +kernel))
  exact X jW q5 (by decide +kernel)
def dM:=0xffba74b8ffba74b8
def eK:List Nat:=[0,1,2,3,4]
def nJ:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,1,17)]
theorem jZ:Bp dM eK nJ:=by decide +kernel
def nM:List ac:=[(0xffff,6,[0,1,2,3],false)]
def j0:List ac:=nM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:A eK dM j0 :=
  (show A eK dM nM from an (al (m:=0x8642) hG ns (by decide +kernel)) (aX))
def nI:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112010471451)) (BC (JC 16 9 0x6b16a1691681671661651641461)))
def qL:=ab j0 nI
def nK:Tabs:=((Index.flatten nI).map (ay true j0),[],[],[3,4,5,7,10,12,13,14,17,19,20,23,24,25,26,27],[0,1,2,6,8,9,11,15,16,18,22])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:aq true eK dM nK :=
  ak (af j1 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:Cf eK dM nJ nK 25 16 11 qL:=O jZ oD (D _ _) (by decide +kernel)
def sb:be:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148308338bdaa2]
def nL:=F Wd 69 ((U 64 85 [0x3fdaeaa0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qK:Lo eK dM 7:=by
  have f6:=S kS (nx:=B []) (nl:=0) (Z dM 5) rfl rfl
  have q6:L dM 6 nL:=(f6 nL (Y sb 25 32 [0x400ca6210fdfbcf6b77ad5709c7edbacbcd38c3f5d]) (by decide +kernel))
  exact X jZ q6 (by decide +kernel)
def bL:=0xffba74b8bafa30f0
def ef:List Nat:=[0,1,2,3,4,5]
def nO:List (Nat × Nat × Nat):=[(0,16,17),(1,12,14),(2,0,4),(3,6,14),(4,1,17),(5,3,35)]
theorem j2:Bp bL ef nO:=by decide +kernel
def nS:List ac:=[(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false),(0xcccccccccccccccc,8,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4,5],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],true),(0xff00ff00ff00ff,5,[0,1,2,4,5],false),(0xff00ff00ff00ff00,6,[0,1,2,4,5],false),(0xffff0000ffff,8,[0,1,2,3,5],false)]
def nU:List ac:=[(0xffff0000ffff0000,6,[0,1,2,3,5],false),(0xffffffff00000000,7,[0,1,2,3,4],false)]
def j3:List ac:=(nS ++ nU)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j4:A ef bL j3 :=
  (li (show A ef bL nS from an (al (m:=0xa86420) oN sk (by decide +kernel)) (an (al (m:=0xa86421) oT so (by decide +kernel)) (an (al (m:=0xa86412) jc pT (by decide +kernel)) (an (al (m:=0xa86042) jo qc (by decide +kernel)) (an (al (m:=0xa86142) jA qm (by decide +kernel)) (an (al (m:=0xa80642) jI qw (by decide +kernel)) (an (al (m:=0xa81642) jO qA (by decide +kernel)) (an (al (m:=0xa08642) jT qG (by decide +kernel)) (aX))))))))) (show A ef bL nU from an (al (m:=0xa18642) jW qI (by decide +kernel)) (an (al (m:=0x1a8642) jZ qK (by decide +kernel)) (aX))))
def nN:=(IC 64 (IC 32 (IC 16 (BC (JC 64 16 0x620022d18a4625188460d1824605180450d1424505140450)) (BC (JC 128 16 0xaf41455e826abd049350170c325050a0991148c32a9105152209aa46174800585cb0))) (IC 16 (BC (JC 128 16 0x433322ae0c95830baab802553004ac104d52c4028688054d100ac10494401b0432543104acd86540)) (BC (JC 128 16 0xaa802560804a962c1534582b263751606862c9412192b1432506c58e4d92192b063755506498dca1a1)))) (IC 32 (IC 16 (BC (JC 128 16 0x89035506ea180a0498683250b064aa60dd534192a583250a050a4c1a18332a2b62c159b1ca)) (BC (JC 128 16 0x838b3507164a0e3dd40c5928f837517064a0dcd92012ae837566864a862894501609353064a260c93149))) (IC 16 (BC (JC 128 16 0x8b4312c69a209452169934b104aa204950c63a8c7302c68a20955463aa98c74d2c32a20cc421)) (BC (JC 128 16 0x8e935b166ab62d156c5928f7357024a8624950c7baa18b3543168a2ccc5318a32d5261a20942c412)))))
def qN:=ab j3 nN
def nP:Tabs:=((Index.flatten nN).map (ay true j3),[],[[]],[4,6,7,12,13,17,19,22,25,27,28,31,35,42,46,56],[0,1,3,9,14,15,16,24,30,33,38,40,43,47,48,54])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oE:aq true ef bL nP :=
  ak (af j4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cq:Cf ef bL nO nP 128 16 16 qN:=O j2 oE (D _ _) (by decide +kernel)
def j5:be:=K 87 0x7f39327893934927e47444 128 585 [0x3e6603e76a539e2a401019288a4782e9828420095572e22ae6d0da1d2c1a305890a43c6afd520]
def oF:be:=K 257 0x1fe4c93627c98aa69593bc98c9e5453c49f39316564d91a67e4c9c98e4c9e4c64 256 512 [0x6f604e4948473015090411147e1a0c7b7d77762f2521610824165b5831461c5912514c45282e260b0a060503423432201f1e1918017a7967174d443623783a7c1b001d13726b6864635475106d6a223b736c6965027f5343410d8039350f0e625c5552504f403f3d3c38372b2a7471706e665f5e5d5a564b3e2c2927574a332d07]
def hK:=F Wd 69 ((U 64 85 [0xf29800]).take 4)
def qO:=(B hK)
def hL:=F Wd 69 ((U 128 73 [0x4478a9000]).take 5)
def qP:=(B hL)
def hO:=F Wd 69 (Y j5 85 128 [0x123efe8e26d4eb8b5604fbfb37f405f647d81c6c05f4f666b038d83b67])
def qQ:=(B hO)
def hR:=F Wd 69 (Y j5 85 128 [0x19e507ade38aa75f3ee2afe588fa70b8b2ab783fd941ec0e2ac1fdf591f4e0bd65585c53d954eb80fdaade09e8e0ff3d581f3f3d6577b076b2a3d83df668c7067,0x4a9bbac537e3d])
def qR:=(B hR)
def hS:=F Wd 69 (Y j5 85 128 [0x66a34f3df6f2bbb7951eac577a31c7154ebb8aa72bdc55385c5954e0ff6556eb141e9c0e2a9c1fdc5581f3fb2a9c2e2f5954e08fdaa703f3d6551a0ed669c0ef,0x4aa72beca])
def qS:=(B hS)
def hU:=F Wd 69 (Y j5 85 128 [0x955fab1546382caa703fb2a9c17acaa701e])
def qT:=(B hU)
def nQ:=F Wd 69 (Y j5 85 128 [0x954e0])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qM:Lo ef bL 10:=by
  have f3:=S cq (nx:=B []) (nl:=0) (Z bL 2) rfl rfl
  have q3:L bL 3 hK:=(f3 hK (U 2 512 []) (by decide +kernel))
  have e3:1 = hK.length:=by decide +kernel
  have f4:=S cq (nx:=qO) q3 e3 rfl
  have q4:L bL 4 hL:=(f4 hL (U 256 64 [0x80]) (by decide +kernel))
  have e4:1 = hL.length:=by decide +kernel
  have f5:=S cq (nx:=qP) q4 e4 rfl
  have q5:L bL 5 hO:=(f5 hO (U 256 64 [0x80]) (by decide +kernel))
  have e5:8 = hO.length:=by decide +kernel
  have f6:=S cq (nx:=qQ) q5 e5 rfl
  have q6:L bL 6 hR:=(f6 hR (U 256 64 [0x8163622726161386141584873c1b83874140464d82833d141502174646464d854d80642728218081]) (by decide +kernel))
  have e6:18 = hR.length:=by decide +kernel
  have f7:=S cq (nx:=qR) q6 e6 rfl
  have q7:L bL 7 hS:=(f7 hS (Y oF 128 256 [0x7db059ede8340d9b4c98dd96d6ec1ab7eab61bea1bea1bebf7df7df7df7df7df7c4c993264c9fc4c993264fefbefa356d6e37727befea1a1bebf7df7db93df7,0xa112e1c842e634b90c82412110887984cf3e60f2171f0ec2e170bf383ef90a142f9080408a9f25e4816548c3bbbbbbb870c0b8b8b8bb06eecd9b366cd9b3662d,0x60f107bfbf162c541c5bfbf8ae0c0c095162dfdfdfdfc4e4b1592efefefefc541afca5fce230ee7c9581092961e48423972e5ccb2202066cb140408a6cb8c4a8,0x3784d4fcfe172074dc181814d7d7e9d3a703a67e7f4e99f9f9f9fc5e4b1f92efcadf5f5f5f5fa7032c1f9dc1704db4b1591f9098a938b072cb139178a8f0bfbf,0x1868d868cc88e13db6c18c43e21088dcc668439b4d24a61a1a02900a129ad55e552a54a935353951010272702c169cedb6aab04480822e65c21184d085355be0,0x1d71f1fd7870e1c379e79e870f50e1c3870e1eb5a2129472006dcd8b2cc4f8d4359ae108c5021a129252cb2cb24a6d4bdd3774d294a5a0085a4266e6b9963186,0xe811881cc2243118dbdb0ed876f6f6e5cb72011b5b018a972800d0592392cb79e79eb45c5d9e79e787e2f5e2c7f5de79e787f5c7f5e1b22e2e3b1e79e7b50f5a,0x22a3455855852b8afb1449249300006ddb8c6d74b5d18d7140bab7c1a818b97461188d1831831a3462f2ebaba5732cb8d1a02d130182362f983b530bcb97d017,0x2ffff50cececececc6f320cdc993264c993264c5a0391c01ea1c71c9d5ab50e3ea1fef52beafb57fb57fb57fb57fb57249249249249249249249249d42b50a8d,0x596596684211965966edeeeded965966edeeedee94a5294a5294a5294a52942524232cb2c9084a5eeeeedee94a53a0d0a8373737371b]) (by decide +kernel))
  have e7:19 = hS.length:=by decide +kernel
  have f8:=S cq (nx:=qS) q7 e7 rfl
  have q8:L bL 8 hU:=(f8 hU (Y oF 128 256 [0x19e79e79e79e79e79e79e0b3b4f7b48e38e3da9b523a9ffa679e79efb76311c71c790c1ec3c47b6f7b8c58723fd08b7fe074f38670cf3ce456a6d692c8bcb58a9,0x67c88f3cf3cf3e2b2133a4e920f258e79e79e71ce6a4583b44fa27f07679e13c279e7eac438e38fdef7bdb7471c71fffa3bbfe3871c71ffc70eff1c3a79e79e7,0x14054222302e2557586b0d75d66de9679e79d8842dcf3cf3cf39f21d927cef3cf3ce7cee7cecf3cf3cf3cf3cf3cf3cf3cf3cf3c8888459e79e79e64456222222,0x630a17b2bbd0a165471c718594165575d75d75d75d75d75d75d75d7591117488a38e38e38c8888888abaebaf5a4518e38e38e31c4e4365a5b43e41e4b8c42e4a,0x3836891c43fe0ddf7df7df7df7df7df7df7df786fbef0df7df7df7dfd97d96aaaaaa5b2ed2e0f0b4a5c7e46e14b372dfe5df7df7c71c71c71c1677bdef638e3,0x3a8ccb6b5ad6b5ad6b5ad11116fbefbd8f2b11111111116b5ad2aaaaadbbdef7bdeaaaaaacf6ec555555558aaedef5ffa6fafe6d555555fcd9b7f366d0ff881c,0xefbefbdadd2fd2f1d968ef019bdb7df78c77dec5cbdb7df7df7dc95a4ea5ed4bbadaefbefba1d716a875c5abadabadaeb5ad6b5ad0741d6b41]) (by decide +kernel))
  have e8:5 = hU.length:=by decide +kernel
  have f9:=S cq (nx:=qT) q8 e8 rfl
  have q9:L bL 9 nQ:=(f9 nQ (Y oF 128 256 [0xc6318c0677b07918c628ee3a8c46318a308c04210842108421084210c16174a318c6070a130b048208421]) (by decide +kernel))
  exact X j2 q9 (by decide +kernel)

def raw:Nat:=18427169162099568880
def wit:Circuit:=⟨[⟨.or,[5,3]⟩,⟨.and,[3,0]⟩,⟨.not,[7]⟩,⟨.and,[5,3]⟩,⟨.or,[9,0]⟩,⟨.and,[6,1]⟩,⟨.not,[11]⟩,⟨.and,[11,8]⟩,⟨.or,[13,4]⟩,⟨.and,[12,2]⟩,⟨.and,[14,10]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (ll raw) 12 :=
  ⟨wit,legal,by decide,gg legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (ll raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dy (T:=raw) (Tp:=bL) (V:=12) (p0:=4) (p1:=14) (p2:=46) (p3:=47)
    (by decide +kernel) (by decide +kernel) j2 qM h hlt
end PEqualNP.Outside.V_meta_128654__k12

theorem PEqualNP.Outside.V_meta_128654__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427169162099568880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18427169162099568880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128654__k12.upper, PEqualNP.Outside.V_meta_128654__k12.lower⟩
