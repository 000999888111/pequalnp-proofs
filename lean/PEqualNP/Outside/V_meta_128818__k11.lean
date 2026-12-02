import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128818__k11
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dd:aK:=BitVec.allOnes 64
def fD (a:aK):aK := ~~~a
def bz (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aI (a:aK):Prop:=a ≠ zero ∧ a ≠ dd
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def di (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fd {u d} (h:aL u d) (a b:aK):bz d a b = bz (di d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bz,di,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem gC {u d} (h:aL u d):aL u (di d) ∧ di (di d) = d:=by
  rcases aM h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aB:aK):Nat → Finset aK → Prop
  | 0,S=>S = {aB} ∧ aI aB
  | k + 1,S => ∃ (U:Finset aK) (a b:aK) (d:Nat),aL u d ∧ S = insert a (insert b U) ∧
      aI a ∧ aI b ∧ a ≠ b ∧
      bz d a b ∉ insert a (insert b U) ∧ Live u aB k (insert (bz d a b) U)
theorem Live.stop {u} {aB:aK} (hp:aI aB):Live u aB 0 {aB}:=⟨rfl,hp⟩
theorem Live.binary {u} {aB:aK} {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
    (ha:aI a) (hb:aI b) (hab:a ≠ b)
    (hfresh:bz d a b ∉ insert a (insert b U)) (tail:Live u aB k (insert (bz d a b) U)) :
    Live u aB (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aB:aK} {be : ∀ (k:Nat) (S:Finset aK),Live u aB k S → Prop}
    (stop : ∀ (hp:aI aB),be 0 {aB} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
      (ha:aI a) (hb:aI b) (hab:a ≠ b)
      (hfresh:bz d a b ∉ insert a (insert b U)) (tail:Live u aB k (insert (bz d a b) U)),
      be k (insert (bz d a b) U) tail →
      be (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aK} (h:Live u aB k S):be k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dr {u aB k S} (h:Live u aB k S) : ∀ a ∈ S,aI a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma gH {u aB k S} (h:Live u aB k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bz d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aT) (a:aK):Bool:=a.getLsbD i.val
private lemma aZ (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bo (i):bit i dd = true:=by simp only [bit,dd,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cm (i) (a:aK):bit i (fD a) = !(bit i a):=by simp only [bit,fD,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aK):bit i (bz d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bz
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cr (u:Bool) (a:aK):aK:=if u && bit 0 a then fD a else a
theorem gL (a:aK):cr false a = a:=rfl
theorem jF (a:aK):bit 0 (cr true a) = false:=by
  cases h:bit 0 a <;> simp only [cr,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cm,Bool.not_true]
theorem fV {u} {a:aK} (h:bit 0 a = false):cr u a = a:=by simp only [cr,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem iO (a:aK):fD (fD a) = a:=by simp only [fD,BitVec.not_not]
theorem gr (a:aK):cr true (fD a) = cr true a:=by
  cases h:bit 0 a <;> simp only [cr,cm,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,iO]
theorem fX {a:aK} (h:aI (fD a)):aI a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fY {u} {a:aK} (h:aI (cr u a)):aI a:=by
  unfold cr at h
  split at h
  · exact fX h
  · exact h
def bT (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aK):bit i (bT d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bT,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bT,bit,ite_true,BitVec.getLsbD_or]]
theorem gM (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cr true (bT d a b) = bz e (cr true a) (cr true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cr,bQ,ha,hb,bX,cm,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bT false) dd
  | .or=>xs.foldr (bT true) zero
  | .not=>fD (xs.headD zero)
  | _=>zero
def bN:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aI v
def cH (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cr u v)
private lemma fe (a:aK) :
    bz 0 a dd = a ∧ bz 1 a zero = a ∧
    bz 0 a zero = zero ∧ bz 1 a dd = dd ∧
    bz 0 a a = a ∧ bz 1 a a = a ∧ bz 2 a a = zero ∧ bz 3 a a = zero ∧ bz 2 a zero = a ∧
    bz 3 zero a = a ∧ bz 2 zero a = zero ∧ bz 3 a zero = zero ∧ bz 0 zero a = zero ∧ bz 1 zero a = a ∧
    bz 0 dd a = a ∧ bz 1 dd a = dd:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bX,aZ,bo,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma iN:fD zero = dd ∧ fD dd = zero:=by decide
private lemma cN {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dd ∨ a ∈ w ∧ aI a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dd
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cG (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aI a ∧ aI b ∧ a ≠ b ∧ z = bz d a b
private lemma gb {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dd ∧ b ≠ dd) :
    aS w (bz d a b) ∨ cG u w (bz d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dd:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fe a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fe b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cN ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cN hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dF (a:aK):cr true a ≠ dd:=by
  intro h
  have:=jF a
  rw [h,bo] at this
  exact Bool.noConfusion this
theorem eC {u w a b} (d:Bool) (ha:cH u w a) (hb:cH u w b) :
    cH u w (bT d a b) ∨ cG u w (cr u (bT d a b)):=by
  cases u
  · have e:bT d a b = bz (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gb (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cH
    simp only [gL] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=gM d a b
    unfold cH
    rw [eq]
    exact gb e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dF a,dF b⟩)
theorem bU {u w} {v:aK} (h:v = zero ∨ v = dd):cH u w v:=by
  refine Or.inr fun hp => ?_
  have:=fY hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cZ {u} (w:List aK) (i:Nat):cH u (w.map (cr u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bU (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem iR {w a} (h:cH true w a):cH true w (fD a):=by
  unfold cH
  rwa [gr]
def aU (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gX (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aU g = false) :
    cH u (w.map (cr u)) (gv w g) ∨ (aU g = false ∧ cG u (w.map (cr u)) (cr u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cH u (w.map (cr u)) ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dd)) ∨
      cG u (w.map (cr u)) (cr u ((l.map (fun i=>w.getD i zero)).foldr (bT d) (if d then zero else dd))):=by
    have unit (v:aK):bT d v (if d then zero else dd) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bo,Bool.and_true];simp only [ite_true,bQ,aZ,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bU (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (cZ w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact eC d (cZ w i) (cZ w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bU (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,iN]))
    | cons i l=>exact iR (cZ w i)
private lemma eD {u aB} {w:List aK} {z:aK} {k S c} (h:Live u aB k S)
    (hz:aS w z ∨ (c = 1 ∧ cG u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aB k' S' ∧ ∀ a ∈ S',a ∈ w:=by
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
        let U:=S.erase (bz d a b)
        have ht:Live u aB k (insert (bz d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bz d a b ∉ insert a (insert b U):=by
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
private lemma iV {u aB} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aU g = false)
    (hp:aI aB) (hout:aB ∈ (bN gs w).map (cr u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aU g) ∧ Live u aB k S ∧ ∀ a ∈ S,a ∈ w.map (cr u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aB},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gX u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cr u)) (cr u (gv w g)) ∨
        ((if aU g then 0 else 1) = 1 ∧ cG u (w.map (cr u)) (cr u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eD ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aU g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gS (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aZ _).symm
  | some a=>rfl
private lemma jJ (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gS]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bo _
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
      change bit i (fD zero) = !false
      rw [cm,aZ]
    | cons a l=>exact cm _ _
private lemma eO (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,jJ i g w (hg g (List.mem_cons_self ..))]
abbrev ay (R:Type):=R → Bool
def fc {R} (a:ay R):ay R:=fun r => !(a r)
def aG {R} (isOr:Bool) (a b:ay R):ay R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dh {R} (d:Nat) (a b:ay R):ay R :=
  if d = 0 then aG false a b else if d = 1 then aG true a b else
    if d = 2 then aG false a (fc b) else aG false (fc a) b
def ak {R} (a:ay R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:ay R):Nat:=by
  classical exact if ak a then 1 else 0
noncomputable def dM {R} (xs:List (ay R)):Nat:=(xs.map bM).sum
def D {R} (u:Bool) (jI:List (ay R)) (v:ay R):Prop :=
  v ∈ jI ∨ ak v ∨ (u = true ∧ fc v ∈ jI)
def d9 {R} (u:Bool) (jI xs:List (ay R)) := ∀ a ∈ xs,D u jI a
def Reach {R} (u:Bool) (ad:List (ay R)):Nat → List (ay R) → Prop
  | 0,b=>b = ad
  | p + 1,c => ∃ (op:Bool) (O:List (ay R)) (a b:ay R),Reach u ad p O ∧ D u O a ∧
      D u O b ∧ c = aG op a b :: O
theorem Reach.start {R u} {ad:List (ay R)}:Reach u ad 0 ad:=rfl
theorem Reach.two {R u} {ad:List (ay R)} {p O a b} (op:Bool) (h:Reach u ad p O)
    (ha:D u O a) (hb:D u O b):Reach u ad (p + 1) (aG op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ad:List (ay R)} {be : ∀ p O,Reach u ad p O → Prop}
    (start:be 0 ad Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ad p O) (ha:D u O a)
      (hb:D u O b),be p O h →
      be (p + 1) (aG op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ad p O):be p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aH {α:Type} (oW:Bool) (x:α) (xs:List α):=if oW then x :: xs else xs
def Run {R} (u:Bool) (bv:ay R):Nat → List (ay R) → Prop
  | 0,zs=>List.Perm [bv] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ay R) (ah:List (ay R)),aL u op ∧ (a :: b :: ah).Perm zs ∧
      Run u bv s (dh op a b :: aH ka a (aH kb b ah))
theorem Run.stop {R u} {bv:ay R}:Run u bv 0 [bv]:=List.Perm.refl _
theorem Run.perm {R u} {bv:ay R} {s:Nat} {xs zs:List (ay R)} (p:xs.Perm zs)
    (h:Run u bv s xs):Run u bv s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ah,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ah,hd,q.trans p,h⟩
theorem Run.two {R u} {bv:ay R} {s:Nat} {a b:ay R} {ah:List (ay R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bv s (dh op a b :: aH ka a (aH kb b ah))):Run u bv (s + 1) (a :: b :: ah) :=
  ⟨op,ka,kb,a,b,ah,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bv:ay R} {be : ∀ s ws,Run u bv s ws → Prop}
    (stop:be 0 [bv] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bv s xs),be s xs h → be s zs (Run.perm p h))
    (two : ∀ {s a b ah} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bv s (dh op a b :: aH ka a (aH kb b ah))),
      be s _ h → be (s + 1) (a :: b :: ah) (Run.two op hd ka kb h))
    {s ws} (h:Run u bv s ws):be s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ah,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cj {R} (a:ay R) (xs):dM (a :: xs) = bM a + dM xs:=by simp only [dM,List.map_cons,List.sum_cons]
theorem ej {R} (a:ay R) (xs) (k:Bool):dM xs ≤ dM (aH k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:ay R} (h:ak a):ak (fc a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ch {R} (a:ay R):fc (fc a) = a:=by funext r;simp only [fc,Bool.not_not]
theorem ff {R} (a:ay R):bM (fc a) = bM a:=by
  have:ak (fc a) ↔ ak a:=⟨fun h=>ch a ▸ bO h,bO⟩
  by_cases h:ak a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬ak (fc a) from fun x=>h (this.mp x),ite_false]
theorem bx {R u} {O:List (ay R)} {a} (hu:u = true) (h:D u O a):D u O (fc a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ch a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem ed {R} {a b:ay R} (op) (h:ak a) (g:ak b):ak (aG op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem ee {R u} (op) {a b:ay R} {O}
    (h:ak a ∨ ak b) (ha:D u O a) (hb:D u O b):D u O (aG op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aG,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aG,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aG,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aG,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aG,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aG,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aG,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aG,ite_true,Bool.or_true]⟩)
theorem bk {R u} {O v} (w:ay R) (h:D u O v):D u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem fF {R u} (ad:List (ay R)) {p O a b} (op) (hp:Reach u ad p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q aw,Reach u ad q aw ∧ D u aw (aG op a b) ∧
      (∀ v,D u O v → D u aw v) ∧ q + bM a + bM b ≤ p + 1 + bM (aG op a b):=by
  classical
  by_cases c:ak a ∨ ak b
  · refine ⟨p,O,hp,ee op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ak a <;> by_cases cb:ak b
    · simp only [bM,ca,cb,ed op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ak a:=fun h=>c (Or.inl h)
    have cb : ¬ak b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bk _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem dS {R u} {O:List (ay R)} {d a b} (hd:aL u d) (ha:D u O a) (hb:D u O b) :
    ∃ op x y,dh d a b = aG op x y ∧ D u O x ∧ D u O y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fc b,rfl,ha,bx hu hb,rfl,ff b⟩
  · exact ⟨false,fc a,b,rfl,bx hu ha,hb,ff a,rfl⟩
theorem fg {R u} (ad:List (ay R)) {p O a b} (d) (hd:aL u d) (hp:Reach u ad p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q aw,Reach u ad q aw ∧ D u aw (dh d a b) ∧
      (∀ v,D u O v → D u aw v) ∧ q + bM a + bM b ≤ p + 1 + bM (dh d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dS hd ha hb
  rw [e,← cx,← cy]
  exact fF ad op hp hx hy
theorem c8 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aH k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dp {R u} {bv:ay R} (nc : ¬ak bv) {s ws}
    (h:Run u bv s ws) (ad:List (ay R)) {p O}
    (hp:Reach u ad p O) (hs:d9 u O ws) :
    ∃ q aw,Reach u ad q aw ∧ D u aw bv ∧ q + dM ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dM,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gY:d9 u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gY
    exact ⟨q,W,hW,hv,by simpa only [dM,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b ah op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fg ad op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:d9 u T (dh op a b :: aH ka a (aH kb b ah)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c8 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c8 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dK:=ej a (aH kb b ah) ka
    have hlen' := ej b ah kb
    rw [cj] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cj,cj]
    omega
def ac (a:aK):ay aT:=fun r=>bit r a
def bL (f:ay aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bh (f:ay aT) (r:aT):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cg (v:aK):bL (ac v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bh (ac v) ⟨j,hj⟩
theorem ef (f:ay aT):ac (bL f) = f:=by funext r;exact bh f r
theorem jG (a:aK):ac (fD a) = fc (ac a):=by funext r;exact cm _ _
theorem gt (d:Nat) (a b:aK):ac (bz d a b) = dh d (ac a) (ac b):=by
  funext r;simp only [ac,bX,dh];split_ifs <;> rfl
theorem fk {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aH d a l).map f = aH d (f a) (l.map f):=by cases d <;> rfl
theorem cD {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aH k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c6 (k:Bool) (a:aK) (l:List aK) :
    (aH k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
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
theorem fi {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ac T) k (v.map ac):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ah:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aH kb b ah
    let tail:=aH ka a mid
    have er:ah.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ah:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ah:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ah.Nodup:=Finset.nodup_toList _
    have bm:=cD kb b ah hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aH];rw [h];exact ar
      · dsimp only [mid,aH];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cD ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aH ka a (aH kb b ah)).toFinset = U
      rw [c6,c6,er]
      exact bY a b U
    have hf:bz d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bz d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bz d a b :: aH ka a (aH kb b ah)).map ac) at progress
    rw [List.map_cons,fk,fk,gt] at progress
    have perm:(a :: b :: ah).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gO (f:ay aT):bL (fc f) = fD (bL f):=by
  rw [← cg (fD (bL f)),jG,ef]
theorem fA (d:Bool) (f g:ay aT):bL (aG d f g) = bT d (bL f) (bL g):=by
  apply aX;intro r;rw [bh,bQ,bh,bh];cases d <;> rfl
theorem cd {u} {O:List (ay aT)} {a} (h:D u O a) :
    cH u ((O.map bL).map (cr u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bU
    cases b
    · exact Or.inl (aX fun i=>(bh _ i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(bh _ i).trans (bo i).symm)
  · have:=gO a
    refine Or.inl ?_
    rw [← gr,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem d7 {u} {ad:List (ay aT)} {p O}
    (h:Reach u ad p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bL).map (cr u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ad.map bL).map (cr u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fA] at sub
    have rep:=eC d (cd ha) (cd hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eD (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aK):Bool := !(bit 0 a)
theorem gq {u} {w:List aK} (h:w.all aW = true):w.map (cr u) = w:=by
  have e:w.map (cr u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fV (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fZ {u} {ad:List aK} {p O T} (hp:aI T) (nT:aW T = true) (nR:ad.all aW = true)
    (h:Reach u (ad.map ac) p O) (hit:D u O (ac T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ad:=by
  have hm:=cd hit
  rw [cg] at hm
  unfold cH at hm
  rw [fV (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=d7 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ad.map ac).map bL = ad:=by simp only [List.map_map,Function.comp_def,cg,List.map_id']
  rw [e,gq nR] at hs
  exact hs
theorem bJ {u T k S} (h:Live u T k S) {r s:aT}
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
theorem db {u T k S} (h:Live u T k S) (ad:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ ad) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ad,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bJ h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cJ {u T k S} (h:Live u T k S) (none:u = false) {r s:aT}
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
def jR (u:Bool) (ad:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p O,Reach u (ad.map ac) p O → D u O (ac T) → L ≤ p
def ai (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def de (T:aK) (ad:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ad,v ≠ a → bit r v = bit s v
theorem dj {u ad T L} (hp:aI T) (nT:aW T = true) (nR:ad.all aW = true)
    (essential : ∀ a ∈ ad,de T ad a)
    (noRun:ai u T L ad.toFinset):jR u ad T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fZ hp nT nR h ha
  have he:ad.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact db run ad a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bS {v:aK} (hv:aI v) : ¬ak (ac v):=by
  rintro ⟨b,h⟩
  have hr:cH false [] v:=by
    apply bU
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bo i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bA:Nat:=18446744073709551615
def e9 (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem ga (w p:Nat):e9 w p = w.testBit p:=by
  unfold e9
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fa (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem az (r:aT) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aC (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bB (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cA (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem jE {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cc (w p:Nat):fa w (Nat.pow 2 p) = w.testBit p:=by
  unfold fa
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [aC,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [aC,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [jE hnz];rfl
theorem gQ (o a b:Nat):W (nb o a b) = bz o (W a) (W b):=by
  apply aX;intro r;rw [bX,az,az,az]
  by_cases h0:o = 0
  · subst h0;exact aC a b _
  by_cases h1:o = 1
  · subst h1;exact bB a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cA,aC];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [jE h0,jE h1,jE h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cA,aC];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gT (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bz o a b = bz e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bz,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem lE:W bA = dd:=by
  apply aX;intro r;rw [az,bo];revert r;decide +kernel
theorem jS {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bf (R:List Nat):List aK:=R.map fun i=>W (xN i)
def gy (u:Bool) (R:List Nat) (T L:Nat):Prop:=jR u (bf R) (W T) L
def bn (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev mr (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bf R).Nodup ∧ (bf R).all aW = true ∧
  (∀ a ∈ bf R,de (W T) (bf R) a) ∧ aI (W T)
theorem bP {T R E} (h:bn T R E = true):mr T R:=by
  simp only [bn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bf R,de (W T) (bf R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [az,az];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [az,az]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(az 0 T).trans h0;simp only [aW,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(az 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aW,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aZ,aZ] at hd;exact hd rfl
      · intro hh;rw [hh,bo,bo] at hd;exact hd rfl
theorem mw {u T R E K} (hB:bn T R E = true) (h:ai u (W T) K (bf R).toFinset) :
    gy u R T (K + 1):=by
  have b:=bP hB
  exact dj b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eH : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def ba (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bz d a b :: aH ka a (aH kb b ((ws.erase a).erase b))
theorem eh {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem gB {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bz d a b ∉ ws →
      aI (bz d a b) → (ba ws a b d ka kb).length ≤ cap →
      ai u T (cap - 1) (ba ws a b d ka kb).toFinset) :
    ai u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bz d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dr tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ah:=(ws.erase a).erase b
    have er:ah.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ah = (ws.erase a).erase b by rfl,eh (hn.erase _) b,eh hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aH ka a (aH kb b ah)).toFinset = U:=by
      rw [c6,c6,er,he,her]
      exact bY a b U
    have rn:ah.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ah:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ah:=(hn.erase a).not_mem_erase
    have nk:=cD kb b ah rn br
    have ax:a ∉ aH kb b ah:=by cases hkb:kb;exact ar;simp only [aH,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(ba ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cD ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(ba ws a b d ka kb).toFinset = insert (bz d a b) U:=by
      change (bz d a b :: aH ka a (aH kb b ah)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=gH tail
    have len:(ba ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eX (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bD (ah:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aH ka (W a) (aH kb (W b) (ah.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bd (ah:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ah else ah) else bif kb then b :: ah else ah)
theorem dU (ah:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bd ah a b z ka kb).map W).toFinset = (bD ah a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bd,bD,aH,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fJ (ah:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bd ah a b z ka kb).length = (bD ah a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bd,bD,aH,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fK {ah:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bd ah a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ah:=by
  cases ka <;> cases kb <;> simp only [bd,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem gG {ah:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bD ah a b z ka kb).Nodup) :
    ((bd ah a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bd ah a b z ka kb).map W).toFinset.card = (bD ah a b z ka kb).length:=by
    rw [dU,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fJ]
def oB:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>oB xs n
theorem eW : ∀ {l:List α} {n:Nat} {x:α},oB l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eW h)
def lF:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && lF (y :: l)
theorem gR {l:List Nat} (h:lF l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [lF,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [lF,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gz {l:List Nat} (h:lF l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gR h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>jS (h2 x hx) (h2 y hy) e⟩
def df (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ai u (W T) k (s.map W).toFinset
theorem fE (u T k):df u T k []:=fun _ h=>by cases h
private lemma bi {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dd) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bA || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bA || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact lE))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ae {u R T E K W'} (hB:bn T R E = true) (hI:df u T K W')
    (h:W'.contains (R.map xN) = true):gy u R T (K + 1):=by
  apply mw hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bf,List.map_map,Function.comp_def] using this
def ab {R S:Type} (rows:S → R) (a:ay R):ay S:=fun r=>a (rows r)
theorem eg {R S:Type} (rows:S → R) (k:Bool) (a:ay R) (ws) :
    (aH k a ws).map (ab rows) = aH k (ab rows a) (ws.map (ab rows)):=by cases k <;> rfl
theorem cO {R S:Type} (rows:S → R) (d) (a b:ay R) :
    ab rows (dh d a b) = dh d (ab rows a) (ab rows b):=by unfold dh;split_ifs <;> rfl
theorem eY {R S:Type} {u} (rows:S → R) {bv s ws} (h:Run u bv s ws) :
    Run u (ab rows bv) s (ws.map (ab rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,eg,cO] at ih ⊢;exact Run.two op hd ka kb ih
theorem dN {R S:Type} {u} (rows:S → R) {bv s ws} (h:Run u bv s ws)
    (nc : ¬ak (ab rows bv)) {ad:List (ay S)} {p O L}
    (hp:Reach u ad p O) (hs:d9 u O (ws.map (ab rows)))
    (hl : ∀ q bs,Reach u ad q bs → D u bs (ab rows bv) → L ≤ q) :
    L + dM (ws.map (ab rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dp nc (eY rows h) ad hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev af:=Nat × Nat × List Nat × Bool
def cB (u:Bool) (R:List Nat) (T:Nat) (s:af):Prop :=
  (∃ (f:aT → aT) (ad:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bf R,D u (ad.map ac) (ab f (ac a))) ∧
    ¬ak (ab f (ac (W T))) ∧
    ∀ p O,Reach u (ad.map ac) p O → D u O (ab f (ac (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fx (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fx d l)
def fL (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>fL u (bif eX u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fh (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):ay aT:=ab f (ac (W v))
def PS (u:Bool) (f:aT → aT) (O:List (ay aT)) (P:List Nat):Prop := ∀ v ∈ P,D u O (RF f v)
theorem cw (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=az _ _
theorem dP {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [az] at h;rw [cw,cw]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem eZ {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cw];exact Nat.zero_testBit _
theorem iS {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem f9 {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fc (RF f m):=by
  funext r;have h:=dom r;rw [az] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cw,cw]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gV {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ak (RF f v):=by
      rw [← dP dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,eZ];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,iS dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem mt {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):D u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dP dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,eZ];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,iS dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,f9 dom] at e
    have e' := bx hu e;rwa [ch] at e'
theorem iP {u} {f:aT → aT} {ad O p P} (o a b:Nat) (ho:eX u o = true) (hr:Reach u ad p O) (hP:PS u f O P)
    (ha:D u O (RF f a)) (hb:D u O (RF f b)) :
    ∃ aw,Reach u ad (p + 1) aw ∧ PS u f aw P ∧ D u aw (RF f (nb o a b)) ∧ ∀ v,D u O v → D u aw v:=by
  obtain ⟨e,he,heq⟩:=gT u o ho
  have hn:RF f (nb o a b) = dh e (RF f a) (RF f b):=by unfold RF;rw [gQ,heq,gt,cO]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dS (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bk _ (hP v hv),?_,fun v hv=>bk _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gc {u} {f:aT → aT} {O P} (hP:PS u f O P) (i:Nat):D u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,eZ⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem gI {u} {f:aT → aT} {ad} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ad p O)
    (hP:PS u f O P) : ∃ aw,Reach u ad (p + cs.length) aw ∧ PS u f aw (fL u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aw,Reach u ad (p + 1) aw ∧ PS u f aw (bif eX u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eX u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bk _ (hP v hv)⟩
      · obtain ⟨aw,h1,h2,h3,_⟩:=iP c.1 _ _ ho hr hP (gc hP c.2.1) (gc hP c.2.2)
        refine ⟨aw,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aw,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bR:=Nat × Nat × Nat × List Nat
def cC (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cC u d m)
def co (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then co u d P vs (Nat.add acc 1)
    else if avD u d P m then co u d P vs acc
    else none
def dq (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eM (u:Bool) (k:Nat) (ah:List Nat) (a b z:Nat) (ka kb:Bool) (c:bR):Bool :=
  match co u c.1 c.2.2.2 ah 0 with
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
theorem cR {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact mt dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cC u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dP dom v]
    unfold cC at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [f9 dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bx hn.1 got
      rwa [ch] at out
    · exact got
theorem cS {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),co u d P l acc = some s0 →
      (∀ v ∈ l,D u O (RF f v)) ∧ acc + fx d l = s0
  | [],acc,s0,h=>by
    simp only [co,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fx,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold co at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cS dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cR dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fx d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cS dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cR dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fx d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem jN {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fx d l ≤ dM (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cj];exact Nat.add_le_add (gV dom v) ih
theorem ei {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ay aT)) :
    dq d ka a + dM l ≤ dM (aH ka (RF f a) l):=by
  cases ka
  · simp only [dq,aH,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gV dom a) _
theorem ge (f:aT → aT) (ah:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bD ah a b z ka kb).map ac).map (ab f) =
      RF f z :: aH ka (RF f a) (aH kb (RF f b) (ah.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bD,aH,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def iU (u:Bool) (_R:List Nat) (T:Nat) (c:bR):Prop :=
  ∃ (f:aT → aT) (ad:List aK) (O:List (ay aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ak (ab f (ac (W T))) ∧ Reach u (ad.map ac) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ad.map ac) p O → D u O (ab f (ac (W T))) → c.2.1 ≤ p
theorem gA {u R T c k ah a b o ka kb} (hc:iU u R T c) (ho:eX u o = true)
    (nd:(bD ah a b (nb o a b) ka kb).Nodup)
    (h:eM u k ah a b (nb o a b) ka kb c = true) :
    ai u (W T) k (bD ah a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ad,O,dom,nc,hr,hP,lo⟩:=hc
  unfold eM at h
  cases hr0:co u c.1 c.2.2.2 ah 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cS dom hP ah 0 s0 hr0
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
        (fx c.1 ah + cn c.1 (nb o a b)) + (dq c.1 ka a + dq c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dq c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dq c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ad.map ac) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u O v → D u bank' v) ∧
        k + q < c.2.1 + ((fx c.1 ah + cn c.1 (nb o a b)) + (dq c.1 ka a + dq c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aw,n1,n2,n3,n4⟩:=iP o a b ho hr hP (cR dom hP ha') (cR dom hP hb')
        refine ⟨_,aw,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cR dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:d9 u bank' (((bD ah a b (nb o a b) ka kb).map ac).map (ab f)):=by
      rw [ge]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aH kb (RF f b) (ah.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cR dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cR dom r2 (hka rfl)
        · exact kb' v hv
    have cV:=dN f (fi run _ nd rfl) nc r1 supp lo
    rw [ge,cj] at cV
    have m1:=ei dom ka a (aH kb (RF f b) (ah.map (RF f)))
    have m2:=ei dom kb b (ah.map (RF f))
    have m3:=jN dom ah
    have m4:=gV dom (nb o a b)
    omega
def aJ (u:Bool) (Z:List af) (c:Nat × List (Nat × Nat × Nat)):bR :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(fL u (fh s.1 s.2.2.1) c.2).map (cC u s.1))
theorem eN {u d} {f:aT → aT} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cC u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cC
  dsimp only
  split
  · rename_i hn
    rw [f9 dom]
    simp only [Bool.and_eq_true] at hn
    exact bx hn.1 (hP x hx)
  · exact hP x hx
theorem aj {u R T} {Z:List af} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cB u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aJ u Z),iU u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ad,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ad.map ac) (fh (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dP dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=gI q.2 (Reach.start (u:=u) (ad:=ad.map ac)) ps
  exact ⟨f,ad,O,dom,nc,by simpa only [aJ,Nat.zero_add] using b1,
    by simpa only [aJ] using eN dom b2,lo⟩
def bu (f:aT → aT) (a:aK):=bL fun r=>bit (f r) a
theorem aY (f:aT → aT) (a:aK) (r:aT):bit r (bu f a) = bit (f r) a:=bh _ _
theorem f0 (f:aT → aT) (d:Nat) (a b:aK):bu f (bz d a b) = bz d (bu f a) (bu f b):=by
  apply aX;intro r;simp only [aY,bX]
theorem f1 (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bu f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aY,aY,hr] at he
  exact he
theorem dm (f:aT → aT):bu f zero = zero ∧ bu f dd = dd:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aY f zero ⟨j,hj⟩).trans ((aZ _).trans (aZ ⟨j,hj⟩).symm)
  · exact (aY f dd ⟨j,hj⟩).trans ((bo _).trans (bo ⟨j,hj⟩).symm)
theorem fj {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bu f T) k (S.image (bu f)):=by
  have inj:=f1 f onto
  obtain ⟨fz,fo⟩:=dm f
  have pp (v) (p:aI v):aI (bu f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bu f (bz d a b) ∉ (insert a (insert b U)).image (bu f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,f0] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def iX:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def iY:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def mu:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dc:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cl (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (mu i)) (Nat.land v (iX i) <<< dc i)) (Nat.land v (iY i) >>> dc i)
def gw (i:Nat) (r:aT):aT :=
  if (iX i).testBit r.val then Fin.ofNat 64 (r.val + dc i) else
    if (iY i).testBit r.val then Fin.ofNat 64 (r.val - dc i) else r
def eG (i:Nat) (r:aT):Prop :=
  ((mu i).testBit r.val = true ∧ (gw i r).val = r.val ∧ (decide (dc i ≤ r.val) && (iX i).testBit (r.val - dc i)) = false ∧ (iY i).testBit (dc i + r.val) = false) ∨
  ((mu i).testBit r.val = false ∧ dc i ≤ r.val ∧ (gw i r).val = r.val - dc i ∧ (iX i).testBit (r.val - dc i) = true ∧ (iY i).testBit (dc i + r.val) = false) ∨
  ((mu i).testBit r.val = false ∧ (gw i r).val = dc i + r.val ∧ (decide (dc i ≤ r.val) && (iX i).testBit (r.val - dc i)) = false ∧ (iY i).testBit (dc i + r.val) = true)
theorem cT : ∀ (i:Fin 5) (r:aT),eG i.val r ∧ gw i.val (gw i.val r) = r:=by
  unfold eG;decide +kernel
theorem dQ (i:Nat) (hi:i < 5) (v:Nat):W (cl i v) = bu (gw i) (W v):=by
  apply aX;intro r;rw [az,aY,az]
  have e:(cl i v).testBit r.val = (((v.testBit r.val && (mu i).testBit r.val) ||
      (decide (dc i ≤ r.val) && (v.testBit (r.val - dc i) && (iX i).testBit (r.val - dc i)))) ||
      (v.testBit (dc i + r.val) && (iY i).testBit (dc i + r.val))):=by
    have s1:((Nat.land v (iX i) <<< dc i).testBit r.val) =
        (decide (dc i ≤ r.val) && (Nat.land v (iX i)).testBit (r.val - dc i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (iX i))
    have s2:((Nat.land v (iY i) >>> dc i).testBit r.val) =
        (Nat.land v (iY i)).testBit (dc i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (iY i))
    unfold cl;rw [bB,bB,s1,s2,aC,aC,aC]
  rw [e]
  rcases (cT ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gw i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dc i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gw i r).val = r.val - dc i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gw i r).val = dc i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dc i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bG (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cl i v) v
theorem eB : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bG l a) = W (bG l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cl i a) = W (cl i b):=eB l hl' h
    rw [dQ i hi a,dQ i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (gw i r)) e
    rw [aY,aY,(cT ⟨i,hi⟩ r).2] at e'
    exact e'
def fy (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bG l T) T
theorem fW {u T k} (l:List Nat) (hT:fy T l = true) (s:List Nat)
    (h:ai u (W T) k ((s.map (bG l)).map W).toFinset):ai u (W T) k (s.map W).toFinset:=by
  simp only [fy,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ai u (W (bG l T)) k ((s.map (bG l)).map W).toFinset),
      ai u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bG [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ai u (W (cl i T)) k ((s.map (cl i)).map W).toFinset:=by
        apply ih hl' (cl i T) (s.map (cl i))
        have e1:(s.map (cl i)).map (bG l) = s.map (bG (i :: l)):=by rw [List.map_map];rfl
        have e2:bG l (cl i T) = bG (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (gw i):=fun r=>⟨gw i r,(cT ⟨i,hi⟩ r).2⟩
      have r2:=fj run (gw i) onto
      rw [← dQ i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cl i)).map W).toFinset = (s.map W).toFinset.image (bu (gw i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dQ i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev oE:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gP:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bE (q:oE):gP :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def mv (T:Nat) (q:oE):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  e9 T q.1 && e9 T q.2.2.2.1 && e9 T q.2.2.2.2.2 &&
  !(e9 T q.2.1) && !(e9 T q.2.2.1) && !(e9 T q.2.2.2.2.1)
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
theorem dR (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bH (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dR b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dH {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eJ {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aC,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dI {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eJ hv]
  rw [bH,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bI {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
theorem c9 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aV N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aV,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c9 N m x hx
    change x * (1 + aV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aV N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aV N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aV N m * x * 2 ^ N < 2 ^ N + aV N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aV N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aV N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aV N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem da (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact da N m x hx i' j (by omega) hj
def bt (bV bc:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fa w m then bV else 0) (Nat.mul (bt bV bc w ms) bc)
theorem ft (N w:Nat) : ∀ P:List Nat,
    bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bt,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=ft N w ps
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
theorem fu (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bt,bB,cc]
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
      have gY:i' * N + N + j - N = i' * N + j:=by omega
      rw [gY]
      exact fu N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aA (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fa w m then 1 else 0) (Nat.mul (aA w ms) 2)
theorem cv (w:Nat) : ∀ Q:List Nat,aA w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aA,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cv w qs
    simp only [List.map_cons,aA,List.length_cons,Nat.pow_succ,cc]
    change ((bif w.testBit q then 1 else 0) ||| (aA w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dG (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aA w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aA,bB,cc]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (aA w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (aA w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show aA w (qs.map (Nat.pow 2)) * 2 = aA w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (aA w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show aA w (qs.map (Nat.pow 2)) * 2 = aA w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dG w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dV {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ai uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bI hlt hne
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
      (by rw [az];exact hpi.2) (by rw [az];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [az] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bJ run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [az,az,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [az,az];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dk:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dk fuel mid (xs.take mid)) (dk fuel (Nat.sub n mid) (xs.drop mid))
def bw (l:List α):Index α:=dk 16 l.length l
def cY:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>oB xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cY l i else cY r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cK {fb:Index α} {i:Nat} {x:α} (h:cY fb i = some x) :
    x ∈ Index.flatten fb:=by
  induction fb generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eW h
    | inr mid =>
      simp only [cY] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bR × List oE × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bR:=t.1
def Tabs.kws (t:Tabs):List oE:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eP (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bR) (_kwms:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ah:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cY cuts i with
    | some c=>eM u k ah a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match oB perms (Nat.div d nl),cY nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bd ah a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bG l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cW (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aF:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aE) then some hs
  else match hs with
    | h :: hs' => if eP u k n0 n1 nl cuts aO perms nx (H ++ aF) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cL dO ao kz:Nat) (H aF hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ao kz
  match cW u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z true true (Nat.lor m0 (Nat.lor cL dO)) hs with
  | none=>none
  | some hs1 =>
  match cW u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z true false (Nat.lor m0 cL) hs1 with
  | none=>none
  | some hs2 =>
  match cW u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z false true (Nat.lor m0 dO) hs2 with
  | none=>none
  | some hs3 =>
  cW u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z false false m0 hs3
def bF (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL b ub vb dO ao:Nat) (H aF hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bA || mem1 z0 s then some hs
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z0 cL dO ao (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aF hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bA || mem1 z1 s then some hs1
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z1 cL dO ao (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aF hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bA || mem1 z2 s then some hs2
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z2 cL dO ao (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aF hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bA || mem1 z3 s then some hs3
    else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z3 cL dO ao (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aF hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bA || mem1 z0 s then some hs
      else aQ false aE k rlen n0 n1 nl cuts aO perms nx a b z0 cL dO ao (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aF hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bA || mem1 z1 s then some hs1
    else aQ false aE k rlen n0 n1 nl cuts aO perms nx a b z1 cL dO ao (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aF hs1
def fH (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dO) :: bs,_ :: aF,_ :: sfs,aR,hs =>
    let jL:=match sfs with | x :: _=>x | []=>0
    let ao:=Nat.lor aR jL
    match bF u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL b ub vb dO ao H aF hs with
    | none=>none
    | some hs' => fH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL (b :: H) bs aF sfs (Nat.lor aR dO) hs'
  | _,_,_,_,hs=>some hs
def gE (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bR) (aO:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cL) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match fH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL H as asWs sfs aR hs with
    | none=>none
    | some hs' => gE u aE k rlen n0 n1 nl cuts aO perms nx s (a :: H) as asWs sfs (Nat.lor aR cL) hs'
  | _,_,_,_,hs=>some hs
def mx (u:Bool) (bV bc cq aE:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bt bV bc w PM
  let vw:=Nat.mul (aA w QM) cq
  let vw' := bif u then vw else Nat.sub aE vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def jM (u:Bool) (T:Nat) (k n0 n1 nl bV bc cq aE:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index gP)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(lF s && !(mem1 T s)) then none
  else
    let cP:=s.map (mx u bV bc cq aE PM QM)
    gE u aE k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cP s (aP cP) 0 hs
def ci (u:Bool) (T k n0 n1 nl bV bc cq aE:Nat) (PM QM:List Nat)
    (cuts:Index bR) (aO:Index gP) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match jM u T k n0 n1 nl bV bc cq aE PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => ci u T k n0 n1 nl bV bc cq aE PM QM cuts aO perms nx ss hs'
abbrev aD (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,iU u R T c) ∧ t.kws.all (mv T) = true ∧ t.perms.all (fy T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def ea (T:Nat) (t:Tabs):Bool :=
  t.kws.all (mv T) && t.perms.all (fy T) &&
  t.mts.all (fun p=>Nat.blt p 64 && e9 T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(e9 T n))
theorem al {u R T t} (hc : ∀ c ∈ t.cuts,iU u R T c) (h:ea T t = true):aD u R T t:=by
  simp only [ea,ga,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fI {u R T t k aw o ah a b ja jb i} {ct:Index bR} {nx:Index (List Nat)} (ht:aD u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ s ∈ aw,ai u (W T) k (s.map W).toFinset)
    (ho4:eX u o = true) (nk:(bD ah a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bd ah a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eP u k t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx ah a b (nb o a b) ja jb i = true) :
    ai u (W T) k (bD ah a b (nb o a b) ja jb).toFinset:=by
  unfold eP at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:oB t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aw.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cY nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aw.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dK,hall0⟩:=hi
        have hall : ∀ x ∈ bd ah a b (nb o a b) ja jb,mem1 (bG l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eW hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fy,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dU]
        apply fW l hsym
        have gY:(((bd ah a b (nb o a b) ja jb).map (bG l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bd ah a b (nb o a b) ja jb).map (bG l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bG l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eB l hlt5 he⟩
          exact hgen _ (gG nk)
        have hcard:(s.map W).toFinset.card ≤ (((bd ah a b (nb o a b) ja jb).map (bG l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dK]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gY hcard]
        exact hn s (hnx ▸ cK hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cY ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gA (ht.1 q (hct ▸ cK hg)) ho4 nk hi
def cU (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def an (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dW (u:Bool) (P Q:List Nat):an u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:an u P Q m1 l1) (h2:an u P Q m2 l2) :
    an u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bB,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bq {u P Q x} (hx:cU u P Q x):an u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem jP (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aA w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cU u P Q (w,bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aA w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=ft N w P
  have hvw:vw < 2 ^ (M * N):=c9 N M (aA w (Q.map (Nat.pow 2))) (cv w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dH
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fu N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [da N M (aA w (Q.map (Nat.pow 2))) (cv w Q) i j hi hj,dG w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dI hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aC,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cA,etu,etv']
    simp only [↓reduceIte]
theorem eF (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cU u P Q x) →
    an u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>dW u P Q
  | x :: xs,hxs=>by
    have ih:=eF u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bq (hxs x (List.mem_cons_self ..))
    unfold aP
    cases hs:aP xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bB,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aN hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aN hx ih
theorem dX {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    an u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem eQ {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    an u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dH
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aC,dI hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cA,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bg (ah:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ah ++ z :: aH ja a (aH jb b [])).map W).toFinset = (bD ah a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bD,aH,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cX {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aF hs hs' : List Nat} {extra:List Nat}
    (ht:aD u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,ai u (W T0) k (sx.map W).toFinset)
    (ho4:eX u o = true) (nk:(bD (H ++ aF) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bd (H ++ aF) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aF).length) (hfit:(H ++ aF).length + (bl ja + bl jb) ≤ k)
    (hmc:an u t.mts t.xts m ((H ++ aF) ++ extra))
    (hefin:(((H ++ aF) ++ extra).map W).toFinset = (bD (H ++ aF) a b (nb o a b) ja jb).toFinset)
    (hbr:cW u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
      H aF a b (nb o a b) ja jb m hs = some hs') :
    ai u (W T0) k (bD (H ++ aF) a b (nb o a b) ja jb).toFinset:=by
  unfold cW at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eP u k t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx (H ++ aF) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fI ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dV ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eK {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cL dO ao kz:Nat} {H aF hs hs' : List Nat}
    (ht:aD u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,ai u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (H ++ aF)).Perm s)
    (hfit:(H ++ aF).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:an u t.mts t.xts ao (H ++ aF))
    (hka:an u t.mts t.xts cL [a]) (hkb:an u t.mts t.xts dO [b])
    (hkz:an u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
      a b (nb o a b) cL dO ao kz H aF hs = some hs') :
    ai u (W T0) k (bD (H ++ aF) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eX u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eX,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aF)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bD (H ++ aF) a b z ja jb).Nodup:=by
    have n1:=cD jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aH jb (W b) ((H ++ aF).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aH,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cD ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aF)).map W:=by
      rcases c8 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c8 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bd (H ++ aF) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fK hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aQ at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ aF).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aE:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aw.length
  set cuts:=ct
  set aO:=bw (t.kws.map bE)
  set m0:=Nat.lor ao kz
  cases h1:cW u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx H aF a b z true true (Nat.lor m0 (Nat.lor cL dO)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cW u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx H aF a b z true false (Nat.lor m0 cL) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cW u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx H aF a b z false true (Nat.lor m0 dO) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bg (H ++ aF) a b z false false) hchk
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bg (H ++ aF) a b z false true) h3
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bg (H ++ aF) a b z true false) h2
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bg (H ++ aF) a b z true true) h1
theorem fv {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bR} {nx:Index (List Nat)} {s:List Nat} {a ua va cL b ub vb dO ao o:Nat} {ja jb:Bool}
    {H aF hs hs_out:List Nat}
    (ht:aD u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,ai u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (H ++ aF)).Perm s) (hfit:(H ++ aF).length + (bl ja + bl jb) ≤ k)
    (ha:cU u t.mts t.xts (a,ua,va,cL)) (hb:cU u t.mts t.xts (b,ub,vb,dO))
    (hkR:an u t.mts t.xts ao (H ++ aF))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dd)
    (hpk:bF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
      s a ua va cL b ub vb dO ao H aF hs = some hs_out) :
    ai u (W T) k (bD (H ++ aF) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eK ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bq ha) (bq hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bF at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s then some hs
        else aQ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
          a b (Nat.land a b) cL dO ao (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aF hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dX (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aC,aC,bB,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aC,aC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bi hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bA || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dX (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aC,bB,aC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bB,bB];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s then some hs
        else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
          a b (Nat.land a b) cL dO ao (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aF hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bA || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
            a b (Nat.lor a b) cL dO ao (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aF hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bA || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cL dO ao (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aF hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eQ (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aC,aC];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bA || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eQ (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bB,bB];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bA || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eQ (u:=true) (z:=nb 2 a b) (@bZ ua ub _ ha.1) (@bZ va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bH,bH,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cA,aC,cA,aC]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bi hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bA || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eQ (u:=true) (z:=nb 3 a b) (@bZ ub ua _ hb.1) (@bZ vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bH,bH,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cA,aC,cA,aC]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gd {u:Bool} {aE k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index gP}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cL:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cU u P Q x) → an u P Q aR H →
    fH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL H ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ao:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      an u P Q ao (pW ++ bW) ∧
      bF u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL w.1 w.2.1 w.2.2.1 w.2.2.2 ao pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cU u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cU u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eF u P Q tl htl
      unfold fH at hgo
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
        have hsf_cov:an u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aN hkP hsf_cov
        cases hpk_eq:bF u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : an u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: H):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fH u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cL (hd.1 :: H) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ao,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem iW {u:Bool} {aE k rlen n0 n1 nl:Nat} {cuts:Index bR} {aO:Index gP}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cU u P Q x) → an u P Q aR H →
    gE u aE k rlen n0 n1 nl cuts aO perms nx s H ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ao:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        an u P Q ao (pW ++ bW) ∧
        bF u aE k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ao pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ao:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        an u P Q ao (pW ++ bW) ∧
        bF u aE k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ao pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aR hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cU u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cU u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold gE at hgo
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
        cases hbk0:fH u aE k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fH u aE k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩:=gd tl tlWs H aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ao,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩:=gd tl tlWs H aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ao,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : an u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: H):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : gE u aE k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: H) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ao,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ao,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ao,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem mq {u R T E t k aw s hs hs_out} {ct:Index bR} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:aD u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ sx ∈ aw,ai u (W T) k (sx.map W).toFinset)
    (h:jM u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bw (t.kws.map bE)) t.perms nx s hs = some hs_out) :
    ai u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold jM at h
  dsimp only at h
  cases hpre:lF s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gz ha
    have lt:=(gR ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=jS (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cP:=s.map (mx u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cP.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cP,cU u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact jP u t.mts t.xts (lt w hw)
    apply gB ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dK
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cP,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cP,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : gE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
        s [] cP s (aP cP) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=iW cP s [] 0 hs hs_out hfst.symm hwinfo (dW u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ao hs' hs_r o ja jb},
        cU u t.mts t.xts (p1,u1,v1,k1) → cU u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        an u t.mts t.xts ao (pW ++ bW) →
        bF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bw (t.kws.map bE)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ao pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bz d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ai u (W T) k (bD (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ao hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fv ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ao,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ao,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dK;unfold ba at h
        cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gQ d a c) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bD (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold ba bD;rw [gQ];ext v;cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dK;unfold ba at h
        cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=gC hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gQ];exact (fd hd _ _).symm) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bD (pW ++ bW) c a (nb (di d) c a) kb ka).toFinset:=by
        unfold ba bD;rw [gQ,fd hd];ext v;cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c7 {u R T E t k aw} {ct:Index bR} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:aD u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ sx ∈ aw,ai u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ci u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bw (t.kws.map bE)) t.perms nx Ws hs = true →
    df u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ci at hl
    cases h1:jM u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bw (t.kws.map bE)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact mq hB ht hct hnx hn h1
      · exact c7 hB ht hct hnx hn ss hs' hl st hst
def gU (t:Tabs) (n0 n1 bV M N bc cq aE:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bc (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cq (aV t.xts.length t.mts.length) &&
  Nat.beq aE (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eI (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N bc cq aE:Nat) (PM QM:List Nat) (cuts:Index bR) (aO:Index gP):Prop :=
  bn T R E = true ∧ aD u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bc = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cq = aV t.xts.length t.mts.length ∧
  aE = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bw (t.kws.map bE)
theorem X {u R T E t n0 n1 bV M N bc cq aE PM QM cuts} (hB:bn T R E = true) (ht:aD u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gU t n0 n1 bV M N bc cq aE PM QM = true) :
    eI u R T E t n0 n1 bV M N bc cq aE PM QM cuts (bw (t.kws.map bE)):=by
  simp only [gU,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dL {u R T E t k aw Wpart n0 n1 nl bV M N bc cq aE PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eI u R T E t n0 n1 bV M N bc cq aE PM QM cuts aO)
    (hI:df u T k aw) (hnl:nl = aw.length) (hnx:(Index.flatten nx) = aw)
    (h:ci u T k n0 n1 nl bV bc cq aE PM QM cuts aO t.perms nx Wpart hs = true) :
    df u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c7 hB ht ecuts hnx hI Wpart hs h
def jT (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def jH (T:Nat):Nat:=if T.testBit 0 then T ^^^ bA else T
def au:List aK:=bf [0,1,2,3,4,5]
def cf (r:aT) (i:Fin 6):Bool:=bit r (au.getD i.val zero)
theorem jO:List.ofFn (fun i:Fin 6=>au.getD i.val zero) = au:=rfl
theorem jK (r:aT):List.ofFn (cf r) = au.map (bit r):=by rw [← jO,List.map_ofFn];rfl
theorem iT : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eE (r:aT) (i:Fin 6):cf r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (az r (xN 0)).trans (eH 0 r)
  | ⟨1,_⟩=>exact (az r (xN 1)).trans (eH 1 r)
  | ⟨2,_⟩=>exact (az r (xN 2)).trans (eH 2 r)
  | ⟨3,_⟩=>exact (az r (xN 3)).trans (eH 3 r)
  | ⟨4,_⟩=>exact (az r (xN 4)).trans (eH 4 r)
  | ⟨5,_⟩=>exact (az r (xN 5)).trans (eH 5 r)
theorem gN (r:aT):PEqualNP.MetaComplexity.tableIndex (cf r) = r.val:=by
  have he:cf r = fun i:Fin 6=>r.val.testBit i.val:=funext (eE r)
  rw [he];exact iT r
theorem fB (T:Nat) : ∀ r:aT,bit r (W T) = jT T (cf r):=by
  intro r;rw [az];simp only [jT,gN]
theorem gx (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bN C.gates au).getD i zero) = (C.wires (List.ofFn (cf r))).getD i false:=by
  rw [← gS,eO _ _ _ (fun g hg=>(h g hg).1),jK];rfl
def gu (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem e8 (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cf (gu b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eE]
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
theorem fw (x:Fin 6 → Bool) :
    cf (gu (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [e8]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fC {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates au).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jT T x:=by
  have heq' : (bN C.gates au).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fw x]
  change (C.wires (List.ofFn (cf (gu (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gx C h C.output (gu (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fB]
theorem iQ {T_raw:Nat} {E} (hB:bn (if T_raw.testBit 0 then T_raw ^^^ bA else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aU g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = jT T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aU g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bA else T_raw)) k au.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bA else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates au).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (gx C legal C.output r).trans ((computes (cf r)).trans (fB T_raw r).symm)
  have hnorm:cr u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(az 0 T_raw).trans hb0
      rw [ht,fV hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bA:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(az 0 T_raw).trans hb0
      rw [ht];unfold cr;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [cm,az,az]
      have hfr:bA.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cZ (u:=u) (bN C.gates au) C.output
  unfold cH at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=iV (u:=u) C.gates au legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold au at sub
  rw [gq b.2.2.2.1] at sub
  have eq:S = au.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact db run au a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem gW {u:Bool} {T L:Nat} {E} (hB:bn T [0,1,2,3,4,5] E = true) (low:gy u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k au.toFinset:=by
  intro k small run
  have nd:au.Nodup:=(bP hB).2.2.1
  have steps:=fi run au nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dp (bS (bP hB).2.2.2.2.2) steps (au.map ac) Reach.start (fun _ h=>Or.inl h)
  have cV:=low q O built hit
  omega
theorem gD (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bC (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dK:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dK]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dK ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dK,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gD g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma dJ (gs:List Gate) (h:gs.countP aU = 1) :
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
private lemma dY {wa wb:List Bool} {va vb:Bool} (dK:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dK ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dK,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma eL (gs:List Gate) :
    gs.countP aU + gs.countP (fun q => !aU q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aU g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def lD (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dn {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (jH T) Tp = true)
    (hnm:lD T p0 p1 p2 p3 = true)
    (hB:bn Tp [0,1,2,3,4,5] E = true)
    (hf:gy true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jT T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bA else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bn (if T.testBit 0 then T ^^^ bA else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [lD,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold jT;have:=iT ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aU) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aU g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bC C.gates (ck C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aU = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dJ C.gates h1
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
        bC pre (ck pre lgpre hpre) (x p0) (x p1) rfl (cE p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bC pre (ck pre lgpre hpre) (x p1) (x p2) rfl (cE p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bC pre (ck pre lgpre hpre) (x p2) (x p3) rfl (cE p2 p3 h23)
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
        have hstep23:=dY l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bC post (ck post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ce g hgop hpre01 hv1
        have hstep01:=dY l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bC post (ck post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eL C.gates
  have lt:C.gates.countP (fun q => !aU q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=iQ hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact gW hB hf k (by omega) (hTpEq ▸ run)
def dT (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dT base n (Nat.div w base)
def gF (base oC:Nat) (oD:List Nat):List Nat :=
  oD.flatMap (dT base oC)
def eR (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cu (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else e9 (xN (Nat.sub (Nat.div c 2) 1)) r ^^ e9 c 0
def eS (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cu (eR m i) r then Nat.pow 2 i else 0)) 0) 64

def ds (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eR m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>e9 (xN i) (eS m r) == cu c r)) &&
  (List.range 64).all (fun r=>let q:=eS m r;e9 d q && ((e9 T q ^^ fl) == e9 G r))
theorem ap {R T R' E' G d k vs m fl} (b:bn G R' E' = true) (lo:gy true R' G k)
    (h:ds R T R' G d vs m fl = true):cB true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [ds,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,ga] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨eS m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(az _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bf R,D true ((bf R').map ac) (ab f (ac a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eR m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cu c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [az]
      exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bf R').map ac) (ac (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ab f (ac (W (xN i))) = fun r=>bit r (W (xN j)) ^^ e9 c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ e9 c 0)
        rw [az,az]
        exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_false,j,ga])
      rw [e]
      cases hp:e9 c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bx rfl av
  have e:ab f (ac (W T)) = if fl then fc (ac (W G)) else ac (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [az]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (az _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eS m r.val) = !(bit r (W G))
      rw [az,← hr,Bool.not_not]
  refine ⟨⟨f,bf R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bS bp.2.2.2.2.2
    · intro hc
      apply bS bp.2.2.2.2.2
      rw [← ch (ac (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change D true O (fc (ac (W G))) at ha
      have hh:=bx rfl ha
      rw [ch] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=gF b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bw ((U b n ws).take len)
def fG (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ah:=Nat.div w base
    let gates:=(dT 256 count ah).map fG
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ah (Nat.pow 256 count))
def ec (dict:Index Nat) (cV:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cV then ec dict cV xs ((cY dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: ec dict cV xs ((row.take (Nat.sub x cV)).reverse)
def F (dict:Index Nat) (cV:Nat) (ws:List Nat):List (List Nat) :=
  ec dict cV ws []
abbrev L:=df true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fE true
theorem S {T R E t n0 n1 bV M N bc cq aE PM QM cuts aO k mo nl} {nx:Index (List Nat)}
    (hc:eI true R T E t n0 n1 bV M N bc cq aE PM QM cuts aO)
    (hp:L T k mo) (hn:nl = mo.length) (hx:Index.flatten nx = mo)
    (d:List (List Nat)) (hs:List Nat)
    (h:ci true T k n0 n1 nl bV bc cq aE PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dL hs hc hp hn hx h
abbrev cQ:=BinaryTree (Option Nat)
abbrev V (value:Nat):cQ := .node (some value) .nil .nil
abbrev J (left right:cQ):cQ := .node none left right
def dg:Nat → Nat → List Nat → List cQ → cQ
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ah:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dg fuel ah more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dg fuel ah xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cQ :=
  dg len shape (U b n ws) []
def d8:cQ → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then d8 l (Nat.div w 2) else d8 r (Nat.div w 2)
def dl (fb:cQ) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ah):=d8 fb w
      if Nat.beq v escape then Nat.mod ah b :: dl fb escape b fuel (Nat.div ah b)
      else v :: dl fb escape b fuel ah
def Y (fb:cQ) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dl fb escape b 512)
abbrev A R T (ss:List af) := ∀ s ∈ ss,cB true R T s
theorem bj {R T}:A R T []:=fun _ h=>by cases h
theorem aq {R T s ss} (h:cB true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem jQ {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bn T R E = true
abbrev Lo R T k:=gy true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eI true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ag (z:List af):Index (Nat × List (Nat × Nat × Nat)) → Index bR
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aJ true z))
  | .node (.inr k) l r=>Index.branch k (ag z l) (ag z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem I (z b):Index.flatten (ag z b) = (Index.flatten b).map (aJ true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ag,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 86 18446744073709551616 32 [0xafaaafaaafaaafaaaaaaffffaaaaffaaaaaaaaaaaaaaaaaaa0a0b0b0a0a0b0b0a0a0a0a0b0b0b0b0a0a0a0a0a0a0a0a055555555554455445555555544444444555550505555505055554444555544445050505050505050505040405050404044444444444444443f3f3f3f3f003f003333333333003300333300003333000030303030303030300f000f000f000f000c0c0c0c0c0c0c0c00f000f000f000f000cc00cc00cc00cc00aa00aa00aa00aa0000ffff0000ff000000ff000000ff000000f0f000f0f0f00000f0f00000f0f00000cccc0000cccc00000000ffffcccc00000000ffff000000000000f0f0f0f00000000000ff00000000000000f000f0,0xffff0000ffff00f0ffff0000ffff0000ffff0000ff0f0000ffff0000ff000000ffff00000f0f0000fff0fff0fff0fff0fff0fff0ffc0ffc0ffcfff00ffcfff00ffccffccffccffccffafff00ffafff00ffaaffaaffaaffaaff00fff0ff00fff0ff00ffccff00ffccff00ff00ff00ff00ff003300ff003300f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0f000f000f0f0f0f0c0c0c0c0f0f0f0f00000f0f0f0f0c0c0f0f0c0c0f0f00000f0f00000dcdcdcdcdcdcdcdccfcf0000cfcf0000cccccccccccccccccc00cc00cc00cc00c0c0f0f0c0c0f0f0c0c0c0c0c0f0c0f0c0c0c0c0c0c0c0c0afafafaf8c8c8c8cafaf8c8cafaf8c8cafaf0000afaf0000,0xffffffffffffff00ffffffffffff0000ffffffffffccffccffffffffffc0ffc0ffffffffff00ff00fffffffff0f00000ffffffffcfcf0000ffffffffccccccccffffffffaaaaaaaaffffffff50505050ffffffff33330000ffffffff30303030ffffffff0000f0f0ffffffff00000000ffffff00ffffff00fffff0f0fffff0f0ffffccccffffccccffffc0c0cfcfc0c0ffff5050ffff5050ffff3030ffff3030ffff0f00ffff0f00ffff0000fffff0f0]
def fM:=0x3a3a3a3a3a3a3a3a
def gZ:List Nat:=[0,1,2]
def mA:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem iZ:Bp fM gZ mA:=by decide +kernel
def lG:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i0:A gZ fM lG :=
  bj
def my:=(BC [])
def oF:=ag lG my
def mC:Tabs:=((Index.flatten my).map (aJ true lG),[],[],[1,3,4,5],[0,2,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mD:aD true gZ fM mC :=
  al (aj i0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lH:Cf gZ fM mA mC 0 4 4 oF:=X iZ mD (I _ _) (by decide +kernel)
def mE:=F Wd 86 ((U 64 85 [0x309dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mB:Lo gZ fM 3:=by
  have f2:=S lH (nx:=B []) (nl:=0) (Z fM 1) rfl rfl
  have q2:L fM 2 mE:=(f2 mE (U 2 512 []) (by decide +kernel))
  exact ae iZ q2 (by decide +kernel)
def fN:=0x7474747474747474
def h9:List Nat:=[0,1,2]
def mY:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem lS:Bp fN h9 mY:=by decide +kernel
def lT:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:A h9 fN lT :=
  bj
def mX:=(BC [])
def oH:=ag lT mX
def mZ:Tabs:=((Index.flatten mX).map (aJ true lT),[],[],[2,4,5,6],[0,1,3,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m5:aD true h9 fN mZ :=
  al (aj jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lU:Cf h9 fN mY mZ 0 4 4 oH:=X lS m5 (I _ _) (by decide +kernel)
def m6:=F Wd 86 ((U 64 85 [0x309dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oG:Lo h9 fN 3:=by
  have f2:=S lU (nx:=B []) (nl:=0) (Z fN 1) rfl rfl
  have q2:L fN 2 m6:=(f2 m6 (U 2 512 []) (by decide +kernel))
  exact ae lS q2 (by decide +kernel)
def eU:=0x5fdc5fdc5fdc5fdc
def gJ:List Nat:=[0,1,2,3]
def nG:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem jn:Bp eU gJ nG:=by decide +kernel
def nL:List af:=[(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false)]
def l6:List af:=nL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jo:A gJ eU l6 :=
  (show A gJ eU nL from aq (ap (m:=0x6421) iZ mB (by decide +kernel)) (aq (ap (m:=0x6402) lS oG (by decide +kernel)) (bj)))
def nF:=(BC (JC 16 2 0x80))
def oI:=ag l6 nF
def nI:Tabs:=((Index.flatten nF).map (aJ true l6),[],[[]],[2,3,4,6,7,8,9,10,11,12,14],[0,1,5,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nJ:aD true gJ eU nI :=
  al (aj jo (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iF:Cf gJ eU nG nI 2 11 5 oI:=X jn nJ (I _ _) (by decide +kernel)
def oY:cQ:=K 15 0x7924 128 585 [0xcd59b9a4e75930]
def jp:=F Wd 86 (Y oY 102 128 [0x6e0bc53])
def oJ:=(B jp)
def nK:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nH:Lo gJ eU 5:=by
  have f3:=S iF (nx:=B []) (nl:=0) (Z eU 2) rfl rfl
  have q3:L eU 3 jp:=(f3 jp (U 2 512 []) (by decide +kernel))
  have e3:2 = jp.length:=by decide +kernel
  have f4:=S iF (nx:=oJ) q3 e3 rfl
  have q4:L eU 4 nK:=(f4 nK (U 4 256 [0x72]) (by decide +kernel))
  exact ae jn q4 (by decide +kernel)
def fO:=0x544054405440544
def iG:List Nat:=[0,1,2,3]
def nN:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,8,12),(3,0,8)]
theorem jq:Bp fO iG nN:=by decide +kernel
def l7:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:A iG fO l7 :=
  bj
def nM:=(BC [])
def oK:=ag l7 nM
def nP:Tabs:=((Index.flatten nM).map (aJ true l7),[],[],[2,6,8,10],[0,1,3,4,5,7,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nQ:aD true iG fO nP :=
  al (aj jr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l8:Cf iG fO nN nP 0 4 12 oK:=X jq nQ (I _ _) (by decide +kernel)
def nS:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nO:Lo iG fO 4:=by
  have f3:=S l8 (nx:=B []) (nl:=0) (Z fO 2) rfl rfl
  have q3:L fO 3 nS:=(f3 nS (U 2 512 []) (by decide +kernel))
  exact ae jq q3 (by decide +kernel)
def fP:=0x3730373037303730
def iH:List Nat:=[0,1,2,3]
def nV:List (Nat × Nat × Nat):=[(0,10,11),(1,4,6),(2,0,4),(3,0,8)]
theorem js:Bp fP iH nV:=by decide +kernel
def l9:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:A iH fP l9 :=
  bj
def nU:=(BC [])
def oL:=ag l9 nU
def nX:Tabs:=((Index.flatten nU).map (aJ true l9),[],[],[4,5,8,9,10,12,13],[0,1,2,3,6,7,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nY:aD true iH fP nX :=
  al (aj jt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mc:Cf iH fP nV nX 0 7 9 oL:=X js nY (I _ _) (by decide +kernel)
def nZ:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nW:Lo iH fP 4:=by
  have f3:=S mc (nx:=B []) (nl:=0) (Z fP 2) rfl rfl
  have q3:L fP 3 nZ:=(f3 nZ (U 2 512 []) (by decide +kernel))
  exact ae js q3 (by decide +kernel)
def fQ:=0x7370737073707370
def iI:List Nat:=[0,1,2,3]
def n6:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8)]
theorem ju:Bp fQ iI n6:=by decide +kernel
def md:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jv:A iI fQ md :=
  bj
def n5:=(BC [])
def oM:=ag md n5
def n8:Tabs:=((Index.flatten n5).map (aJ true md),[],[],[4,5,6,8,9,12,13,14],[0,1,2,3,7,10,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9:aD true iI fQ n8 :=
  al (aj jv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem me:Cf iI fQ n6 n8 0 8 8 oM:=X ju n9 (I _ _) (by decide +kernel)
def oa:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7:Lo iI fQ 4:=by
  have f3:=S me (nx:=B []) (nl:=0) (Z fQ 2) rfl rfl
  have q3:L fQ 3 oa:=(f3 oa (U 2 512 []) (by decide +kernel))
  exact ae ju q3 (by decide +kernel)
def d6:=0x3377737033777370
def gK:List Nat:=[0,1,2,3,4]
def oc:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem mf:Bp d6 gK oc:=by decide +kernel
def oh:List af:=[(0x55555555,5,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xffff,4,[0,1,2,3],false)]
def mg:List af:=oh
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:A gK d6 mg :=
  (show A gK d6 oh from aq (ap (m:=0x86420) jn nH (by decide +kernel)) (aq (ap (m:=0x86412) jq nO (by decide +kernel)) (aq (ap (m:=0x86042) js nW (by decide +kernel)) (aq (ap (m:=0x8642) ju n7 (by decide +kernel)) (bj)))))
def ob:=(BC (JC 32 7 0x610028833059420))
def oO:=ag mg ob
def od:Tabs:=((Index.flatten ob).map (aJ true mg),[],[[]],[4,5,6,8,9,13,14,16,17,18,21,22,24,25,28,29],[0,1,2,3,7,10,11,15,19,23,26,27,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oe:aD true gK d6 od :=
  al (aj jw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eV:Cf gK d6 oc od 7 16 14 oO:=X mf oe (I _ _) (by decide +kernel)
def oX:cQ:=K 55 0x7b93227e499384 128 585 [0x619adda82e99a63ec9f272e3868bb362bc76220305271ab1d]
def oZ:cQ:=K 15 0x66a4 8 1365 [0xe19574]
def jx:=F Wd 86 ((U 128 73 [0x8cc539d]).take 4)
def oP:=(B jx)
def jy:=F Wd 86 (Y oX 102 128 [0x6bf21e54f7177759bc88559d5f9fd0ab2a84c81a2cc8dab2aea1321a])
def oQ:=(B jy)
def jz:=F Wd 86 (Y oX 102 128 [0x4ab3966e56bdcefced5f98e257e552bf21f4afc8bd2bf20f4afc81a564752bf21a])
def oR:=(B jz)
def og:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oN:Lo gK d6 7:=by
  have f3:=S eV (nx:=B []) (nl:=0) (Z d6 2) rfl rfl
  have q3:L d6 3 jx:=(f3 jx (U 2 512 []) (by decide +kernel))
  have e3:1 = jx.length:=by decide +kernel
  have f4:=S eV (nx:=oP) q3 e3 rfl
  have q4:L d6 4 jy:=(f4 jy (U 8 170 [0x3f]) (by decide +kernel))
  have e4:11 = jy.length:=by decide +kernel
  have f5:=S eV (nx:=oQ) q4 e4 rfl
  have q5:L d6 5 jz:=(f5 jz (U 32 102 [0x3128c7334210ac291b00542c0033c11519281046319dd0]) (by decide +kernel))
  have e5:12 = jz.length:=by decide +kernel
  have f6:=S eV (nx:=oR) q5 e5 rfl
  have q6:L d6 6 og:=(f6 og (Y oZ 7 32 [0xc4f1e447a5c3ccf3fc0f8815876178caaaaaadd55]) (by decide +kernel))
  exact ae mf q6 (by decide +kernel)
def fS:=0xb8b8b8b8b8b8b8b8
def iK:List Nat:=[0,1,2]
def oj:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem fR:Bp fS iK oj:=by decide +kernel
def mh:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:A iK fS mh :=
  bj
def oi:=(BC [])
def oS:=ag mh oi
def ok:Tabs:=((Index.flatten oi).map (aJ true mh),[],[],[3,4,5,7],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ol:aD true iK fS ok :=
  al (aj jA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mi:Cf iK fS oj ok 0 4 4 oS:=X fR ol (I _ _) (by decide +kernel)
def om:=F Wd 86 ((U 64 85 [0x309dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:Lo iK fS 3:=by
  have f2:=S mi (nx:=B []) (nl:=0) (Z fS 1) rfl rfl
  have q2:L fS 2 om:=(f2 om (U 2 512 []) (by decide +kernel))
  exact ae fR q2 (by decide +kernel)
def fT:=0xffb8ffb8ffb8ffb8
def iL:List Nat:=[0,1,2,3]
def oq:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem jB:Bp fT iL oq:=by decide +kernel
def mj:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jC:A iL fT mj :=
  bj
def oo:=(BC [])
def oT:=ag mj oo
def ot:Tabs:=((Index.flatten oo).map (aJ true mj),[],[],[3,4,5,7,8,9,10,11,12,13,14,15],[0,1,2,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ou:aD true iL fT ot :=
  al (aj jC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mk:Cf iL fT oq ot 0 12 4 oT:=X jB ou (I _ _) (by decide +kernel)
def ov:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem os:Lo iL fT 4:=by
  have f3:=S mk (nx:=B []) (nl:=0) (Z fT 2) rfl rfl
  have q3:L fT 3 ov:=(f3 ov (U 2 512 []) (by decide +kernel))
  exact ae jB q3 (by decide +kernel)
def fU:=0xfbf8fbf8fbf8fbf8
def iM:List Nat:=[0,1,2,3]
def ox:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem ml:Bp fU iM ox:=by decide +kernel
def mm:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:A iM fU mm :=
  bj
def ow:=(BC [])
def oV:=ag mm ow
def oy:Tabs:=((Index.flatten ow).map (aJ true mm),[],[],[3,4,5,6,7,8,9,11,12,13,14,15],[0,1,2,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oz:aD true iM fU oy :=
  al (aj jD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mn:Cf iM fU ox oy 0 12 4 oV:=X ml oz (I _ _) (by decide +kernel)
def oA:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oU:Lo iM fU 4:=by
  have f3:=S mn (nx:=B []) (nl:=0) (Z fU 2) rfl rfl
  have q3:L fU 3 oA:=(f3 oA (U 2 512 []) (by decide +kernel))
  exact ae ml q3 (by decide +kernel)
def dt:=0xfffffbf8fffffbf8
def ek:List Nat:=[0,1,2,3,4]
def jV:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem g0:Bp dt ek jV:=by decide +kernel
def jY:List af:=[(0xf0f0f0f,4,[0,1,3,4],false)]
def g1:List af:=jY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g2:A ek dt g1 :=
  (show A ek dt jY from aq (ap (m:=0x86042) jB os (by decide +kernel)) (bj))
def jU:=(BC (JC 16 1 0x0))
def mG:=ag g1 jU
def jW:Tabs:=((Index.flatten jU).map (aJ true g1),[],[],[3,4,5,6,7,8,9,11,12,13,14,15,16,17,18,26],[0,1,2,10])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lI:aD true ek dt jW :=
  al (aj g2 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:Cf ek dt jV jW 1 16 4 mG:=X g0 lI (I _ _) (by decide +kernel)
def jX:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mF:Lo ek dt 5:=by
  have f4:=S i3 (nx:=B []) (nl:=0) (Z dt 3) rfl rfl
  have q4:L dt 4 jX:=(f4 jX (U 2 512 [0x0]) (by decide +kernel))
  exact ae g0 q4 (by decide +kernel)
def dZ:=0xacacacacacacacac
def fm:List Nat:=[0,1,2]
def j0:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem g3:Bp dZ fm j0:=by decide +kernel
def g4:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g5:A fm dZ g4 :=
  bj
def jZ:=(BC [])
def mI:=ag g4 jZ
def j1:Tabs:=((Index.flatten jZ).map (aJ true g4),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lJ:aD true fm dZ j1 :=
  al (aj g5 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i4:Cf fm dZ j0 j1 0 4 4 mI:=X g3 lJ (I _ _) (by decide +kernel)
def j2:=F Wd 86 ((U 64 85 [0x309dd]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mH:Lo fm dZ 3:=by
  have f2:=S i4 (nx:=B []) (nl:=0) (Z dZ 1) rfl rfl
  have q2:L dZ 2 j2:=(f2 j2 (U 2 512 []) (by decide +kernel))
  exact ae g3 q2 (by decide +kernel)
def du:=0xafccafccafccafcc
def el:List Nat:=[0,1,2,3]
def j4:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,8,12),(3,0,8)]
theorem g6:Bp du el j4:=by decide +kernel
def j7:List af:=[(0x5555,3,[1,2,3],false)]
def g7:List af:=j7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g8:A el du g7 :=
  (show A el du j7 from aq (ap (m:=0x6420) iZ mB (by decide +kernel)) (bj))
def j3:=(BC (JC 16 1 0x0))
def mK:=ag g7 j3
def j5:Tabs:=((Index.flatten j3).map (aJ true g7),[],[],[2,3,6,7,8,9,10,11,13,15],[0,1,4,5,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lK:aD true el du j5 :=
  al (aj g8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:Cf el du j4 j5 1 10 6 mK:=X g6 lK (I _ _) (by decide +kernel)
def j6:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mJ:Lo el du 4:=by
  have f3:=S i5 (nx:=B []) (nl:=0) (Z du 2) rfl rfl
  have q3:L du 3 j6:=(f3 j6 (U 2 512 [0x0]) (by decide +kernel))
  exact ae g6 q3 (by decide +kernel)
def d0:=0xbf30bf30bf30bf30
def fn:List Nat:=[0,1,2,3]
def j9:List (Nat × Nat × Nat):=[(0,14,15),(1,4,6),(2,0,4),(3,0,8)]
theorem g9:Bp d0 fn j9:=by decide +kernel
def hA:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hD:A fn d0 hA :=
  bj
def j8:=(BC [])
def mM:=ag hA j8
def kc:Tabs:=((Index.flatten j8).map (aJ true hA),[],[],[4,5,8,9,10,11,12,13,15],[0,1,2,3,6,7,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lL:aD true fn d0 kc :=
  al (aj hD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i6:Cf fn d0 j9 kc 0 9 7 mM:=X g9 lL (I _ _) (by decide +kernel)
def kf:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mL:Lo fn d0 4:=by
  have f3:=S i6 (nx:=B []) (nl:=0) (Z d0 2) rfl rfl
  have q3:L d0 3 kf:=(f3 kf (U 2 512 []) (by decide +kernel))
  exact ae g9 q3 (by decide +kernel)
def d1:=0x440c440c440c440c
def fp:List Nat:=[0,1,2,3]
def kh:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,2,6),(3,3,11)]
theorem hF:Bp d1 fp kh:=by decide +kernel
def hG:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:A fp d1 hG :=
  bj
def kg:=(BC [])
def mO:=ag hG kg
def ki:Tabs:=((Index.flatten kg).map (aJ true hG),[],[],[2,3,10,14],[0,1,4,5,6,7,8,9,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lM:aD true fp d1 ki :=
  al (aj hH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:Cf fp d1 kh ki 0 4 12 mO:=X hF lM (I _ _) (by decide +kernel)
def kj:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mN:Lo fp d1 4:=by
  have f3:=S i7 (nx:=B []) (nl:=0) (Z d1 2) rfl rfl
  have q3:L d1 3 kj:=(f3 kj (U 2 512 []) (by decide +kernel))
  exact ae hF q3 (by decide +kernel)
def dv:=0xbbfff3f0bbfff3f0
def em:List Nat:=[0,1,2,3,4]
def kl:List (Nat × Nat × Nat):=[(0,26,27),(1,8,10),(2,0,4),(3,0,8),(4,0,16)]
theorem hJ:Bp dv em kl:=by decide +kernel
def ko:List af:=[(0x55555555,5,[1,2,3,4],false)]
def hK:List af:=ko
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hL:A em dv hK :=
  (show A em dv ko from aq (ap (m:=0x86420) jn nH (by decide +kernel)) (bj))
def kk:=(BC (JC 16 5 0x6616514314010))
def mQ:=ag hK kk
def km:Tabs:=((Index.flatten kk).map (aJ true hK),[],[],[4,5,6,7,8,9,14,15,16,17,18,19,22,24,27,28],[0,1,2,3,10,11,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lN:aD true em dv km :=
  al (aj hL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i8:Cf em dv kl km 5 16 8 mQ:=X hJ lN (I _ _) (by decide +kernel)
def kn:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mP:Lo em dv 6:=by
  have f5:=S i8 (nx:=B []) (nl:=0) (Z dv 4) rfl rfl
  have q5:L dv 5 kn:=(f5 kn (U 8 170 [0x8d1000000]) (by decide +kernel))
  exact ae hJ q5 (by decide +kernel)
def dw:=0xbbb8bbb8bbb8bbb8
def en:List Nat:=[0,1,2,3]
def kq:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem d2:Bp dw en kq:=by decide +kernel
def ku:List af:=[(0xf0f,3,[0,1,3],false)]
def hO:List af:=ku
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:A en dw hO :=
  (show A en dw ku from aq (ap (m:=0x6042) fR iJ (by decide +kernel)) (bj))
def kp:=(BC (JC 16 1 0x0))
def mR:=ag hO kp
def ks:Tabs:=((Index.flatten kp).map (aJ true hO),[],[],[3,4,5,7,8,9,11,12,13,15],[0,1,2,6,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lO:aD true en dw ks :=
  al (aj hR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:Cf en dw kq ks 1 10 6 mR:=X d2 lO (I _ _) (by decide +kernel)
def kt:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fq:Lo en dw 4:=by
  have f3:=S i9 (nx:=B []) (nl:=0) (Z dw 2) rfl rfl
  have q3:L dw 3 kt:=(f3 kt (U 2 512 [0x0]) (by decide +kernel))
  exact ae d2 q3 (by decide +kernel)
def dx:=0xbbbbbbb8bbbbbbb8
def eo:List Nat:=[0,1,2,3,4]
def kx:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
theorem hS:Bp dx eo kx:=by decide +kernel
def kB:List af:=[(0xf0f0f0f,4,[0,1,3,4],false)]
def hU:List af:=kB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hV:A eo dx hU :=
  (show A eo dx kB from aq (ap (m:=0x86042) d2 fq (by decide +kernel)) (bj))
def kv:=(BC (JC 16 2 0x6910))
def mT:=ag hU kv
def ky:Tabs:=((Index.flatten kv).map (aJ true hU),[],[],[3,4,5,7,8,9,11,12,15,16,17,19,20,23,24,27],[0,1,2,6,10,14,18,22,26,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lP:aD true eo dx ky :=
  al (aj hV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jc:Cf eo dx kx ky 2 16 10 mT:=X hS lP (I _ _) (by decide +kernel)
def kA:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mS:Lo eo dx 5:=by
  have f4:=S jc (nx:=B []) (nl:=0) (Z dx 3) rfl rfl
  have q4:L dx 4 kA:=(f4 kA (U 2 512 [0x4]) (by decide +kernel))
  exact ae hS q4 (by decide +kernel)
def d3:=0xab88ab88ab88ab88
def fr:List Nat:=[0,1,2,3]
def kD:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem gf:Bp d3 fr kD:=by decide +kernel
def hX:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hY:A fr d3 hX :=
  bj
def kC:=(BC [])
def mU:=ag hX kC
def kF:Tabs:=((Index.flatten kC).map (aJ true hX),[],[],[3,7,8,9,11,13,15],[0,1,2,4,5,6,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lQ:aD true fr d3 kF :=
  al (aj hY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:Cf fr d3 kD kF 0 7 9 mU:=X gf lQ (I _ _) (by decide +kernel)
def kG:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kE:Lo fr d3 4:=by
  have f3:=S jd (nx:=B []) (nl:=0) (Z d3 2) rfl rfl
  have q3:L d3 3 kG:=(f3 kG (U 2 512 []) (by decide +kernel))
  exact ae gf q3 (by decide +kernel)
def dy:=0xaab8aab8aab8aab8
def ep:List Nat:=[0,1,2,3]
def kI:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem h6:Bp dy ep kI:=by decide +kernel
def kL:List af:=[(0x3333,3,[0,2,3],false)]
def h7:List af:=kL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h8:A ep dy h7 :=
  (show A ep dy kL from aq (ap (m:=0x6402) g3 mH (by decide +kernel)) (bj))
def kH:=(BC (JC 16 1 0x0))
def mW:=ag h7 kH
def kJ:Tabs:=((Index.flatten kH).map (aJ true h7),[],[],[3,4,5,7,9,11,13,15],[0,1,2,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lR:aD true ep dy kJ :=
  al (aj h8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:Cf ep dy kI kJ 1 8 8 mW:=X h6 lR (I _ _) (by decide +kernel)
def kK:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mV:Lo ep dy 4:=by
  have f3:=S je (nx:=B []) (nl:=0) (Z dy 2) rfl rfl
  have q3:L dy 3 kK:=(f3 kK (U 2 512 [0x0]) (by decide +kernel))
  exact ae h6 q3 (by decide +kernel)
def dz:=0xaabbb8b8aabbb8b8
def es:List Nat:=[0,1,2,3,4]
def kN:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,16,24),(4,0,16)]
theorem ia:Bp dz es kN:=by decide +kernel
def kQ:List af:=[(0x55555555,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xff,3,[0,1,2],false)]
def ib:List af:=kQ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ic:A es dz ib :=
  (show A es dz kQ from aq (ap (m:=0x86420) jq nO (by decide +kernel)) (aq (ap (m:=0x86402) g6 mJ (by decide +kernel)) (aq (ap (m:=0x86042) gf kE (by decide +kernel)) (aq (ap (m:=0x80642) d2 fq (by decide +kernel)) (aq (ap (m:=0x81642) h6 mV (by decide +kernel)) (aq (ap (m:=0x642) fR iJ (by decide +kernel)) (bj)))))))
def kM:=(BC (JC 64 6 0x818428200))
def m8:=ag ib kM
def kO:Tabs:=((Index.flatten kM).map (aJ true ib),[],[],[3,4,5,7,11,12,13,15,16,17,19,20,23,25,27,29],[0,1,2,6,8,9,10,14,18,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lV:aD true es dz kO :=
  al (aj ic (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jg:Cf es dz kN kO 6 16 14 m8:=X ia lV (I _ _) (by decide +kernel)
def kP:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m7:Lo es dz 6:=by
  have f5:=S jg (nx:=B []) (nl:=0) (Z dz 4) rfl rfl
  have q5:L dz 5 kP:=(f5 kP (U 8 170 [0xb1a249240]) (by decide +kernel))
  exact ae ia q5 (by decide +kernel)
def dA:=0xbf80bf80bf80bf80
def et:List Nat:=[0,1,2,3]
def kS:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem gg:Bp dA et kS:=by decide +kernel
def kW:List af:=[(0xcccc,3,[0,2,3],false)]
def ie:List af:=kW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ig:A et dA ie :=
  (show A et dA kW from aq (ap (m:=0x6412) fR iJ (by decide +kernel)) (bj))
def kR:=(BC (JC 16 1 0x0))
def m9:=ag ie kR
def kU:Tabs:=((Index.flatten kR).map (aJ true ie),[],[],[7,8,9,10,11,12,13,15],[0,1,2,3,4,5,6,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lW:aD true et dA kU :=
  al (aj ig (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:Cf et dA kS kU 1 8 8 m9:=X gg lW (I _ _) (by decide +kernel)
def kV:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Lo et dA 4:=by
  have f3:=S jh (nx:=B []) (nl:=0) (Z dA 2) rfl rfl
  have q3:L dA 3 kV:=(f3 kV (U 2 512 [0x0]) (by decide +kernel))
  exact ae gg q3 (by decide +kernel)
def dB:=0x8f808f808f808f80
def ew:List Nat:=[0,1,2,3]
def kY:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem gh:Bp dB ew kY:=by decide +kernel
def k4:List af:=[(0xaaaa,3,[1,2,3],false)]
def ii:List af:=k4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ij:A ew dB ii :=
  (show A ew dB k4 from aq (ap (m:=0x6421) fR iJ (by decide +kernel)) (bj))
def kX:=(BC (JC 16 1 0x0))
def na:=ag ii kX
def k0:Tabs:=((Index.flatten kX).map (aJ true ii),[],[],[7,8,9,10,11,15],[0,1,2,3,4,5,6,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lX:aD true ew dB k0 :=
  al (aj ij (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:Cf ew dB kY k0 1 6 10 na:=X gh lX (I _ _) (by decide +kernel)
def k3:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kZ:Lo ew dB 4:=by
  have f3:=S ji (nx:=B []) (nl:=0) (Z dB 2) rfl rfl
  have q3:L dB 3 k3:=(f3 k3 (U 2 512 [0x0]) (by decide +kernel))
  exact ae gh q3 (by decide +kernel)
def cM:=0xafbf8f80afbf8f80
def ex:List Nat:=[0,1,2,3,4]
def k6:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem ik:Bp cM ex k6:=by decide +kernel
def k9:List af:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false)]
def il:List af:=k9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem im:A ex cM il :=
  (show A ex cM k9 from aq (ap (m:=0x86420) js nW (by decide +kernel)) (aq (ap (m:=0x86421) jB os (by decide +kernel)) (aq (ap (m:=0x86402) g9 mL (by decide +kernel)) (aq (ap (m:=0x86412) d2 fq (by decide +kernel)) (aq (ap (m:=0x86142) gf kE (by decide +kernel)) (aq (ap (m:=0x80642) gg kT (by decide +kernel)) (aq (ap (m:=0x8642) gh kZ (by decide +kernel)) (bj))))))))
def k5:=(BC (JC 64 8 0xc2844a60610200))
def nf:=ag il k5
def k7:Tabs:=((Index.flatten k5).map (aJ true il),[],[[]],[7,8,9,10,11,15,16,17,18,19,20,21,23,24,26,29],[0,1,2,3,4,5,6,12,13,14,22,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lY:aD true ex cM k7 :=
  al (aj im (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eT:Cf ex cM k6 k7 8 16 13 nf:=X ik lY (I _ _) (by decide +kernel)
def ng:cQ:=K 31 0x72e49964 128 585 [0x7cc9823343c6150c9eb1dcd5e3b4]
def gi:=F Wd 86 (Y ng 102 128 [0xf05d177a21])
def nh:=(B gi)
def gj:=F Wd 86 (Y ng 102 128 [0x30eee477798bbb995ddd15dd94aeee84aeee81])
def ni:=(B gj)
def k8:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ne:Lo ex cM 7:=by
  have f4:=S eT (nx:=B []) (nl:=0) (Z cM 3) rfl rfl
  have q4:L cM 4 gi:=(f4 gi (U 2 512 []) (by decide +kernel))
  have e4:2 = gi.length:=by decide +kernel
  have f5:=S eT (nx:=nh) q4 e4 rfl
  have q5:L cM 5 gj:=(f5 gj (U 16 128 [0x45222232444400108444004422869]) (by decide +kernel))
  have e5:7 = gj.length:=by decide +kernel
  have f6:=S eT (nx:=ni) q5 e5 rfl
  have q6:L cM 6 k8:=(f6 k8 (U 16 128 [0x76e64847494632323232a323d210101010b101c01010]) (by decide +kernel))
  exact ae ik q6 (by decide +kernel)
def dC:=0xbfbfbf80bfbfbf80
def ey:List Nat:=[0,1,2,3,4]
def lc:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem io:Bp dC ey lc:=by decide +kernel
def lg:List af:=[(0xcccccccc,4,[0,2,3,4],false)]
def ip:List af:=lg
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iq:A ey dC ip :=
  (show A ey dC lg from aq (ap (m:=0x86412) d2 fq (by decide +kernel)) (bj))
def lb:=(BC (JC 16 2 0x6910))
def nm:=ag ip lb
def ld:Tabs:=((Index.flatten lb).map (aJ true ip),[],[],[7,8,9,10,11,12,13,15,16,17,18,19,20,21,23,26],[0,1,2,3,4,5,6,14,22,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lZ:aD true ey dC ld :=
  al (aj iq (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jj:Cf ey dC lc ld 2 16 10 nm:=X io lZ (I _ _) (by decide +kernel)
def lf:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nj:Lo ey dC 5:=by
  have f4:=S jj (nx:=B []) (nl:=0) (Z dC 3) rfl rfl
  have q4:L dC 4 lf:=(f4 lf (U 2 512 [0x2]) (by decide +kernel))
  exact ae io q4 (by decide +kernel)
def d4:=0x4070407040704070
def fs:List Nat:=[0,1,2,3]
def li:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,4,12)]
theorem ir:Bp d4 fs li:=by decide +kernel
def it:List af:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:A fs d4 it :=
  bj
def lh:=(BC [])
def np:=ag it lh
def lj:Tabs:=((Index.flatten lh).map (aJ true it),[],[],[4,5,6,14],[0,1,2,3,7,8,9,10,11,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l0:aD true fs d4 lj :=
  al (aj iu (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jk:Cf fs d4 li lj 0 4 12 np:=X ir l0 (I _ _) (by decide +kernel)
def lk:=F Wd 86 ((U 64 85 [0xcb09dd]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nn:Lo fs d4 4:=by
  have f3:=S jk (nx:=B []) (nl:=0) (Z d4 2) rfl rfl
  have q3:L d4 3 lk:=(f3 lk (U 2 512 []) (by decide +kernel))
  exact ae ir q3 (by decide +kernel)
def dD:=0x5050407050504070
def ez:List Nat:=[0,1,2,3,4]
def lm:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,4,12),(4,5,21)]
theorem iv:Bp dD ez lm:=by decide +kernel
def lq:List af:=[(0x33333333,4,[0,2,3,4],false)]
def iw:List af:=lq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ix:A ez dD iw :=
  (show A ez dD lq from aq (ap (m:=0x86402) hF mN (by decide +kernel)) (bj))
def ll:=(BC (JC 16 1 0x0))
def nr:=ag iw ll
def ln:Tabs:=((Index.flatten ll).map (aJ true iw),[],[],[4,5,6,14,20,22,28,30],[0,1,2,7,10,12,13,15,16,18,21,23,24,26,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l3:aD true ez dD ln :=
  al (aj ix (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jl:Cf ez dD lm ln 1 8 16 nr:=X iv l3 (I _ _) (by decide +kernel)
def lp:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nq:Lo ez dD 5:=by
  have f4:=S jl (nx:=B []) (nl:=0) (Z dD 3) rfl rfl
  have q4:L dD 4 lp:=(f4 lp (U 2 512 [0x0]) (by decide +kernel))
  exact ae iv q4 (by decide +kernel)
def dE:=0xbf8fbf80bf8fbf80
def eA:List Nat:=[0,1,2,3,4]
def ls:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem iy:Bp dE eA ls:=by decide +kernel
def lw:List af:=[(0x55555555,4,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0,3,[0,1,3],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],true)]
def iz:List af:=lw
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iA:A eA dE iz :=
  (show A eA dE lw from aq (ap (m:=0x86420) ju n7 (by decide +kernel)) (aq (ap (m:=0x86421) ml oU (by decide +kernel)) (aq (ap (m:=0x86412) d2 fq (by decide +kernel)) (aq (ap (m:=0x6142) fR iJ (by decide +kernel)) (aq (ap (m:=0x80642) gh kZ (by decide +kernel)) (aq (ap (m:=0x8642) gg kT (by decide +kernel)) (aq (ap (m:=0x18642) ir nn (by decide +kernel)) (bj))))))))
def lr:=(BC (JC 64 7 0x20a30418200))
def nt:=ag iz lr
def lu:Tabs:=((Index.flatten lr).map (aJ true iz),[],[],[7,8,9,10,11,12,13,15,16,17,18,19,23,26,28,29],[0,1,2,3,4,5,6,14,20,21,22,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l4:aD true eA dE lu :=
  al (aj iA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jm:Cf eA dE ls lu 7 16 12 nt:=X iy l4 (I _ _) (by decide +kernel)
def lv:=F Wd 86 ((U 64 85 [0x3ecb09dd]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ns:Lo eA dE 6:=by
  have f5:=S jm (nx:=B []) (nl:=0) (Z dE 4) rfl rfl
  have q5:L dE 5 lv:=(f5 lv (U 8 170 [0x36b1a208]) (by decide +kernel))
  exact ae iy q5 (by decide +kernel)
def bK:=0xafafbfbfbf8fbf80
def d5:List Nat:=[0,1,2,3,4,5]
def ly:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16),(5,0,32)]
theorem iB:Bp bK d5 ly:=by decide +kernel
def lB:List af:=[(0x5555555555555555,7,[1,2,3,4,5],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4,5],false),(0x3333333333333333,6,[0,2,3,4,5],false),(0xcccccccccccccccc,5,[0,2,3,4,5],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4,5],false),(0xff00ff00ff00ff,7,[0,1,2,4,5],false),(0xffff0000ffff,5,[0,1,2,3,5],false),(0xffff0000ffff0000,5,[0,1,2,3,5],true)]
def lC:List af:=[(0xffffffff,6,[0,1,2,3,4],false)]
def iC:List af:=(lB ++ lC)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:A d5 bK iC :=
  (jQ (show A d5 bK lB from aq (ap (m:=0xa86420) mf oN (by decide +kernel)) (aq (ap (m:=0xa86421) g0 mF (by decide +kernel)) (aq (ap (m:=0xa86402) hJ mP (by decide +kernel)) (aq (ap (m:=0xa86412) hS mS (by decide +kernel)) (aq (ap (m:=0xa86142) ia m7 (by decide +kernel)) (aq (ap (m:=0xa80642) ik ne (by decide +kernel)) (aq (ap (m:=0xa08642) io nj (by decide +kernel)) (aq (ap (m:=0xa18642) iv nq (by decide +kernel)) (bj))))))))) (show A d5 bK lC from aq (ap (m:=0xa8642) iy ns (by decide +kernel)) (bj)))
def lx:=(IC 64 (IC 32 (IC 16 (BC (JC 16 16 0x6616516418318218116316216116012118a18912312010)) (BC (JC 128 16 0x8a43551226150a0438286a4411918f031c06340c60186030a06100b381))) (IC 16 (BC (JC 64 16 0x8a44aa1918f863513244c59c8024468a9911642009a112a44a50a2250ea89850e2aa)) (BC (JC 128 16 0x8a20051288a88e2414491892005130c4a1a24922412086048914aa148012245c2448d6516890a32251574312)))) (IC 32 (IC 16 (BC (JC 128 16 0xa36554caa6288c144918220890552ce499c8c4994783470a0a148c060e0c23a9)) (BC (JC 128 16 0x89832447060c8d1c2aaa683250aa6358b3a167535c400aa1955569002a46104ca868d9513191))) (IC 16 (BC (JC 64 16 0xad8aaab6182ae8aaaba1828aa6321aa8caa9a3026aa5a29b1600a35983890a0624289810ac4802)) (BC (JC 128 16 0x8f831aa6394c6c1898e0519120a3a24144a9865362ce0a2618142448286890513188a2e0c4c1)))))
def nw:=ag iC lx
def lz:Tabs:=((Index.flatten lx).map (aJ true iC),[],[[]],[7,8,9,10,11,12,16,17,18,23,28,32,34,36,44,53],[0,1,2,3,4,5,6,14,20,21,22,30,38,46,52,60])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l5:aD true d5 bK lz :=
  al (aj iD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cp:Cf d5 bK ly lz 128 16 16 nw:=X iB l5 (I _ _) (by decide +kernel)
def iE:cQ:=K 129 0x1e7e4c9930d6c1b64761c7c9939327264 128 585 [0x30a2b561e304050909115160772da3649ec40013cdda90fabab0d3a2d6b23c1663b50abb9afdcb86cd54244484e192848381a54264a92f57ae]
def ny:cQ:=K 257 0x1fb2631d711793264ee4a6592f262ac9f937264f264e4c9f932724e4c9e264f20 256 512 [0x21077d1509592840031a440142047f7b7a7500236261534c3b371d126d6a665a41574e3a2c1b267e254843726c5c4f1c3836322d200f303c190d78777670472e2b160a69686564605f5e5d5b56544d4b4a49463f3e3d3534332a292722171411100e0c0b0806057c7974736358515045392f1f716f6e5552311e6b671813022480]
def gk:=F Wd 86 ((U 128 73 [0x14a21d]).take 3)
def nz:=(B gk)
def gl:=F Wd 86 (Y iE 102 128 [0x17dbaf020b427c592920b44813a0b5d93eda2c])
def nA:=(B gl)
def gm:=F Wd 86 (Y iE 102 128 [0x942c0cb2728157455c5f820eae8d2d09f7e92914196bb27fdbde9f56a69ff66c6c8ed9d5f2f1d05a69f2f1d1ac2c])
def nB:=(B gm)
def gn:=F Wd 86 (Y iE 102 128 [0x24e2bf84f56d5f7969a27fb37a7dfac69f7a6cd3fea4ef4ffa8a86c9f28ae8fe3e00dabee1ca2941969a7dc3945e15d0614a0f58d3ed454b09ce2d34e76b1a5,0x2e768c34c0770a0ea71c055cee704d6cb4238ff6a0471fe92939dfa5027dfa7b273bf66c9e56e1db0fa9c7ab58238f56e408e38714b8fd36139da91027dfa83b,0x138ff7a0471feb409cefdbd9397871f0371ca071d1c3ae1f57dffbabef7dd5ced5ba])
def nC:=(B gn)
def go:=F Wd 86 (Y iE 102 128 [0xea6c273bf52764e77ea2a238ff50764f85228ff6a71f969a38ff58d1c7e9b344ff5150d93e14e557c656507fb538cb4d1c7ac68e3d454b09cefd408139dfa9a5,0xad968471fe9ec8e3fd9b273b9c6b95ae80ab2295986663fa9c7ea4cdd1c7fa80c609cefd4226139c2f04ff53471feb1bb273b9c6b202acc2331fd4e3f9855cef,0x6a99ae998e45722b71ce78670e517894ad835cb335906bc0385283fa9c7f01573bc02a71ffeea71fbeea71f0e3fd557385e09fadee8e3fd4a669cee7071fd4e3,0x2f285])
def nD:=(B go)
def gp:=F Wd 86 (Y iE 102 128 [0x2e7738d728ab22b1fd4e3f5bdd1c7e5a11c7fac11c7fa9bb238fea71fea6c238ff51511c7fa836471fea2c])
def nE:=(B gp)
def lA:=F Wd 86 ((U 128 73 [0x243e64c139d]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nu:Lo d5 bK 9:=by
  have f2:=S cp (nx:=B []) (nl:=0) (Z bK 1) rfl rfl
  have q2:L bK 2 gk:=(f2 gk (U 2 512 []) (by decide +kernel))
  have e2:1 = gk.length:=by decide +kernel
  have f3:=S cp (nx:=nz) q2 e2 rfl
  have q3:L bK 3 gl:=(f3 gl (U 256 64 [0x8080]) (by decide +kernel))
  have e3:6 = gl.length:=by decide +kernel
  have f4:=S cp (nx:=nA) q3 e3 rfl
  have q4:L bK 4 gm:=(f4 gm (U 256 64 [0x828434323385818381803180]) (by decide +kernel))
  have e4:16 = gm.length:=by decide +kernel
  have f5:=S cp (nx:=nB) q4 e4 rfl
  have q5:L bK 5 gn:=(f5 gn (U 256 64 [0x2b2b303030302b303030328b888f2c2c2d895b485f891e85481e4a8685862c2c85877c3183816d82803a3a3a3a8d2c82832c39398330828480818180693e8e22,0x878e59317131595972728d728a7272481e86484832328d328c]) (by decide +kernel))
  have e5:52 = gn.length:=by decide +kernel
  have f6:=S cp (nx:=nC) q5 e5 rfl
  have q6:L bK 6 go:=(f6 go (U 256 64 [0x8d89866c85768c88836e36368a38362e2e2e2e362e37373736351ca62b88892b2f2f2e2e1b852020871b201b842020121c83861f1f000082687f7e818078aeb0,0x8244af968f598e59599590937b7b917b23237a44aa5948487979959492932b1c2b91908e6a218b8221213a8a213a87217575752323ad598c8d59744448487373,0x2121211b9d21211e1b0303859d1db3190012841c9bb2191a9c482363a821594844404d904721214c4c214c48474b3c45479840994947483c48448f7a2303b18e,0x3b3b213b1ca5a32ba326a426262ba72a1c2626282828282928282827265c5c9f5e5c415d5c5ca11992424f9e4f4f5151504141504f4fa2191a04911b8021871b,0x23ac41011900aa944255a95555522828414128412853559a5352544128019b531900595944a42da3415601253f933881218a3821212121a43c3c3c3c3c3c3d3c,0x77a00396449521a9489e0359237a97216f706f6f2d2d426e6e6f2d6e6564a74645af716a6d6dad716d6d43716a43436a30a66a306c6c6c6d6a6ca58b2374ab60,0x2323485948ab483c44633c48483c9f486262629d6161617d7c]) (by decide +kernel))
  have e6:62 = go.length:=by decide +kernel
  have f7:=S cp (nx:=nD) q6 e6 rfl
  have q7:L bK 7 gp:=(f7 gp (Y ny 128 256 [0x9e3cbf161e9f94f63cd7d7e75c4cca5de92cf1e59e18f5ea203fa9993c113ebd4be8425f1a346bd419268d1a11cd912c296ee0b70e4b3f5ea7bb1cbbd259a34b,0x2a51fb681e5edbeccf3e7d916d2b5297125b75203a75044ccccae9d4ca8ba9513dbb30f3b4cdd3a9c0ca5de92d4545673ca75f5f8e0ebf124b2c691446078f1e,0x15fe8a258fc79e7cb879e79e79f3333333279e79ea5294a5294a528f52a54a5295fbb2a7e933b2874f3cf3fb225294a3e48fc5d2e9748f3cf3c8a488947ca94a,0x1b5305a9f2d2ebaebccda99b5360d013670833c415d75d75d75ad76a0ce96a5993b668eded2b1588ba5d21f1f1fed9807cfdb50f5b14fb7b67524cf77fab1f1f,0xcccccd313aebaebaea444444444445aeba96baa88bbefbefbefbefbefbd7bee7befbefbefbefb9b165113575d7a3175d75d75e60c999999995d75d75d79b6a84,0x1e91174a90eefaf7d7bebdfdfdf6d9f37e5aa20eac838399664f2db075da6707073519657d312bfa5d28183981815c0afc630a73c75d75a835d75d75d6610999,0x6df7b29edc03981cc0c0ef4381cf66bc91c8ce3b1c888bbd2a53bb97b97b97bb76e03a1376edc78f3a78d2d936cdb7436cdb66dadb3d9ecd69dac11918bbd1f,0xc32e4910ff5043befbefbefbefbefbefbef466fbefbefbefbef29e3dec794e70d986cc34f36e6c4860f6ea8e9748f6e4c96e58a727d73eb9f9f9f0da227cbb6,0xcf9b9c89025e1721e3839ce7fe00fec0fe203fe73ff207f564d90dd909cf0de87866886e8]) (by decide +kernel))
  have e7:13 = gp.length:=by decide +kernel
  have f8:=S cp (nx:=nE) q7 e7 rfl
  have q8:L bK 8 lA:=(f8 lA (Y ny 128 256 [0x4f0245879ce7184e739ce730049e6089882739cce514142851214e739c210614c384b5ad6b5ad6b5ae6b5c30b5ad6b5ad6b]) (by decide +kernel))
  exact ae iB q8 (by decide +kernel)

def raw:Nat:=12659547907835281280
def wit:Circuit:=⟨[⟨.not,[2]⟩,⟨.and,[6,4]⟩,⟨.and,[5,4]⟩,⟨.and,[2,1]⟩,⟨.or,[9,8]⟩,⟨.and,[10,0]⟩,⟨.or,[5,3]⟩,⟨.not,[10]⟩,⟨.and,[13,12]⟩,⟨.or,[11,7]⟩,⟨.or,[15,14]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (jT raw) 11 :=
  ⟨wit,legal,by decide,fC legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (jT raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dn (T:=raw) (Tp:=bK) (V:=11) (p0:=16) (p1:=20) (p2:=28) (p3:=30)
    (by decide +kernel) (by decide +kernel) iB nu h hlt
end PEqualNP.Outside.V_meta_128818__k11

theorem PEqualNP.Outside.V_meta_128818__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659547907835281280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659547907835281280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128818__k11.upper, PEqualNP.Outside.V_meta_128818__k11.lower⟩
