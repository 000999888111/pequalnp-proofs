import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128870__k12
open PEqualNP.CircuitLowerBounds
abbrev aJ:=BitVec 64
abbrev aT:=Fin 64
def zero:aJ:=0
def dh:aJ:=BitVec.allOnes 64
def fS (a:aJ):aJ := ~~~a
def bA (d:Nat) (a b:aJ):aJ :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aI (a:aJ):Prop:=a ≠ zero ∧ a ≠ dh
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dm (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fq {u d} (h:aL u d) (a b:aJ):bA d a b = bA (dm d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bA,dm,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem g1 {u d} (h:aL u d):aL u (dm d) ∧ dm (dm d) = d:=by
  rcases aM h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aB:aJ):Nat → Finset aJ → Prop
  | 0,S=>S = {aB} ∧ aI aB
  | k + 1,S => ∃ (U:Finset aJ) (a b:aJ) (d:Nat),aL u d ∧ S = insert a (insert b U) ∧
      aI a ∧ aI b ∧ a ≠ b ∧
      bA d a b ∉ insert a (insert b U) ∧ Live u aB k (insert (bA d a b) U)
theorem Live.stop {u} {aB:aJ} (hp:aI aB):Live u aB 0 {aB}:=⟨rfl,hp⟩
theorem Live.binary {u} {aB:aJ} {k:Nat} {U:Finset aJ} {a b:aJ} {d:Nat} (hd:aL u d)
    (ha:aI a) (hb:aI b) (hab:a ≠ b)
    (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aB k (insert (bA d a b) U)) :
    Live u aB (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aB:aJ} {be : ∀ (k:Nat) (S:Finset aJ),Live u aB k S → Prop}
    (stop : ∀ (hp:aI aB),be 0 {aB} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aJ} {a b:aJ} {d:Nat} (hd:aL u d)
      (ha:aI a) (hb:aI b) (hab:a ≠ b)
      (hfresh:bA d a b ∉ insert a (insert b U)) (tail:Live u aB k (insert (bA d a b) U)),
      be k (insert (bA d a b) U) tail →
      be (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aJ} (h:Live u aB k S):be k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dv {u aB k S} (h:Live u aB k S) : ∀ a ∈ S,aI a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma g6 {u aB k S} (h:Live u aB k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bA d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aT) (a:aJ):Bool:=a.getLsbD i.val
private lemma aZ (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bo (i):bit i dh = true:=by simp only [bit,dh,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma co (i) (a:aJ):bit i (fS a) = !(bit i a):=by simp only [bit,fS,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bY (i d) (a b:aJ):bit i (bA d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bA
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aX {a b:aJ} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cu (u:Bool) (a:aJ):aJ:=if u && bit 0 a then fS a else a
theorem hF (a:aJ):cu false a = a:=rfl
theorem j0 (a:aJ):bit 0 (cu true a) = false:=by
  cases h:bit 0 a <;> simp only [cu,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,co,Bool.not_true]
theorem gj {u} {a:aJ} (h:bit 0 a = false):cu u a = a:=by simp only [cu,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem je (a:aJ):fS (fS a) = a:=by simp only [fS,BitVec.not_not]
theorem gS (a:aJ):cu true (fS a) = cu true a:=by
  cases h:bit 0 a <;> simp only [cu,co,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,je]
theorem gl {a:aJ} (h:aI (fS a)):aI a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gm {u} {a:aJ} (h:aI (cu u a)):aI a:=by
  unfold cu at h
  split at h
  · exact gl h
  · exact h
def bU (d:Bool) (a b:aJ):=if d then a ||| b else a &&& b
theorem bQ (i) (d:Bool) (a b:aJ):bit i (bU d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bU,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bU,bit,ite_true,BitVec.getLsbD_or]]
theorem hG (d:Bool) (a b:aJ) :
    ∃ e,e < 4 ∧ cu true (bU d a b) = bA e (cu true a) (cu true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aX
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cu,bQ,ha,hb,bY,co,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aJ) (g:Gate):aJ :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bU false) dh
  | .or=>xs.foldr (bU true) zero
  | .not=>fS (xs.headD zero)
  | _=>zero
def bN:List Gate → List aJ → List aJ
  | [],w=>w
  | g :: gs,w=>bN gs (w ++ [gv w g])
def aS (w:List aJ) (v:aJ):Prop:=v ∈ w ∨ ¬aI v
def cK (u:Bool) (w:List aJ) (v:aJ):Prop:=aS w (cu u v)
private lemma fr (a:aJ) :
    bA 0 a dh = a ∧ bA 1 a zero = a ∧
    bA 0 a zero = zero ∧ bA 1 a dh = dh ∧
    bA 0 a a = a ∧ bA 1 a a = a ∧ bA 2 a a = zero ∧ bA 3 a a = zero ∧ bA 2 a zero = a ∧
    bA 3 zero a = a ∧ bA 2 zero a = zero ∧ bA 3 a zero = zero ∧ bA 0 zero a = zero ∧ bA 1 zero a = a ∧
    bA 0 dh a = a ∧ bA 1 dh a = dh:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aX <;> intro i <;>
    simp only [bY,aZ,bo,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma jd:fS zero = dh ∧ fS dh = zero:=by decide
private lemma cP {w:List aJ} {a:aJ} (h:aS w a) :
    a = zero ∨ a = dh ∨ a ∈ w ∧ aI a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dh
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cJ (u:Bool) (w:List aJ) (z:aJ):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aI a ∧ aI b ∧ a ≠ b ∧ z = bA d a b
private lemma gt {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dh ∧ b ≠ dh) :
    aS w (bA d a b) ∨ cJ u w (bA d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dh:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fr a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fr b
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
theorem dI (a:aJ):cu true a ≠ dh:=by
  intro h
  have:=j0 a
  rw [h,bo] at this
  exact Bool.noConfusion this
theorem eI {u w a b} (d:Bool) (ha:cK u w a) (hb:cK u w b) :
    cK u w (bU d a b) ∨ cJ u w (cu u (bU d a b)):=by
  cases u
  · have e:bU d a b = bA (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gt (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cK
    simp only [hF] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=hG d a b
    unfold cK
    rw [eq]
    exact gt e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dI a,dI b⟩)
theorem bV {u w} {v:aJ} (h:v = zero ∨ v = dh):cK u w v:=by
  refine Or.inr fun hp => ?_
  have:=gm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma c6 {u} (w:List aJ) (i:Nat):cK u (w.map (cu u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bV (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem jh {w a} (h:cK true w a):cK true w (fS a):=by
  unfold cK
  rwa [gS]
def aU (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma hY (u:Bool) (w:List aJ) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aU g = false) :
    cK u (w.map (cu u)) (gv w g) ∨ (aU g = false ∧ cJ u (w.map (cu u)) (cu u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cK u (w.map (cu u)) ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dh)) ∨
      cJ u (w.map (cu u)) (cu u ((l.map (fun i=>w.getD i zero)).foldr (bU d) (if d then zero else dh))):=by
    have unit (v:aJ):bU d v (if d then zero else dh) = v:=by
      apply aX
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bQ,bo,Bool.and_true];simp only [ite_true,bQ,aZ,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bV (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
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
          exact eI d (c6 w i) (c6 w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bV (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,jd]))
    | cons i l=>exact jh (c6 w i)
private lemma eJ {u aB} {w:List aJ} {z:aJ} {k S c} (h:Live u aB k S)
    (hz:aS w z ∨ (c = 1 ∧ cJ u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aB k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dv h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bA d a b)
        have ht:Live u aB k (insert (bA d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma jl {u aB} (gs:List Gate) (w:List aJ)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aU g = false)
    (hp:aI aB) (hout:aB ∈ (bN gs w).map (cu u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aU g) ∧ Live u aB k S ∧ ∀ a ∈ S,a ∈ w.map (cu u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aB},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=hY u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cu u)) (cu u (gv w g)) ∨
        ((if aU g then 0 else 1) = 1 ∧ cJ u (w.map (cu u)) (cu u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eJ ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aU g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma hR (i) (w:List aJ) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aZ _).symm
  | some a=>rfl
private lemma j4 (i) (g:Gate) (w:List aJ)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,hR]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bo _
    | cons a l ih =>
      change bit i (bU false _ _) = (_ && _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aZ _
    | cons a l ih =>
      change bit i (bU true _ _) = (_ || _)
      rw [bQ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (fS zero) = !false
      rw [co,aZ]
    | cons a l=>exact co _ _
private lemma eU (gs:List Gate) (i) (w:List aJ)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bN gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bN gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,j4 i g w (hg g (List.mem_cons_self ..))]
abbrev ay (R:Type):=R → Bool
def fp {R} (a:ay R):ay R:=fun r => !(a r)
def aG {R} (isOr:Bool) (a b:ay R):ay R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dl {R} (d:Nat) (a b:ay R):ay R :=
  if d = 0 then aG false a b else if d = 1 then aG true a b else
    if d = 2 then aG false a (fp b) else aG false (fp a) b
def an {R} (a:ay R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bM {R} (a:ay R):Nat:=by
  classical exact if an a then 1 else 0
noncomputable def dP {R} (xs:List (ay R)):Nat:=(xs.map bM).sum
def D {R} (u:Bool) (j3:List (ay R)) (v:ay R):Prop :=
  v ∈ j3 ∨ an v ∨ (u = true ∧ fp v ∈ j3)
def ec {R} (u:Bool) (j3 xs:List (ay R)) := ∀ a ∈ xs,D u j3 a
def Reach {R} (u:Bool) (ae:List (ay R)):Nat → List (ay R) → Prop
  | 0,b=>b = ae
  | p + 1,c => ∃ (op:Bool) (O:List (ay R)) (a b:ay R),Reach u ae p O ∧ D u O a ∧
      D u O b ∧ c = aG op a b :: O
theorem Reach.start {R u} {ae:List (ay R)}:Reach u ae 0 ae:=rfl
theorem Reach.two {R u} {ae:List (ay R)} {p O a b} (op:Bool) (h:Reach u ae p O)
    (ha:D u O a) (hb:D u O b):Reach u ae (p + 1) (aG op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ae:List (ay R)} {be : ∀ p O,Reach u ae p O → Prop}
    (start:be 0 ae Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ae p O) (ha:D u O a)
      (hb:D u O b),be p O h →
      be (p + 1) (aG op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ae p O):be p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aH {α:Type} (pt:Bool) (x:α) (xs:List α):=if pt then x :: xs else xs
def Run {R} (u:Bool) (bv:ay R):Nat → List (ay R) → Prop
  | 0,zs=>List.Perm [bv] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ay R) (ai:List (ay R)),aL u op ∧ (a :: b :: ai).Perm zs ∧
      Run u bv s (dl op a b :: aH ka a (aH kb b ai))
theorem Run.stop {R u} {bv:ay R}:Run u bv 0 [bv]:=List.Perm.refl _
theorem Run.perm {R u} {bv:ay R} {s:Nat} {xs zs:List (ay R)} (p:xs.Perm zs)
    (h:Run u bv s xs):Run u bv s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ai,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ai,hd,q.trans p,h⟩
theorem Run.two {R u} {bv:ay R} {s:Nat} {a b:ay R} {ai:List (ay R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bv s (dl op a b :: aH ka a (aH kb b ai))):Run u bv (s + 1) (a :: b :: ai) :=
  ⟨op,ka,kb,a,b,ai,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bv:ay R} {be : ∀ s ws,Run u bv s ws → Prop}
    (stop:be 0 [bv] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bv s xs),be s xs h → be s zs (Run.perm p h))
    (two : ∀ {s a b ai} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bv s (dl op a b :: aH ka a (aH kb b ai))),
      be s _ h → be (s + 1) (a :: b :: ai) (Run.two op hd ka kb h))
    {s ws} (h:Run u bv s ws):be s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ai,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ck {R} (a:ay R) (xs):dP (a :: xs) = bM a + dP xs:=by simp only [dP,List.map_cons,List.sum_cons]
theorem en {R} (a:ay R) (xs) (k:Bool):dP xs ≤ dP (aH k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bO {R} {a:ay R} (h:an a):an (fp a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ci {R} (a:ay R):fp (fp a) = a:=by funext r;simp only [fp,Bool.not_not]
theorem fs {R} (a:ay R):bM (fp a) = bM a:=by
  have:an (fp a) ↔ an a:=⟨fun h=>ci a ▸ bO h,bO⟩
  by_cases h:an a
  · simp only [bM,h,this.mpr h,ite_true]
  · simp only [bM,h,show ¬an (fp a) from fun x=>h (this.mp x),ite_false]
theorem bz {R u} {O:List (ay R)} {a} (hu:u = true) (h:D u O a):D u O (fp a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ci a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bO h))
  · exact Or.inl h
theorem ef {R} {a b:ay R} (op) (h:an a) (g:an b):an (aG op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem eg {R u} (op) {a b:ay R} {O}
    (h:an a ∨ an b) (ha:D u O a) (hb:D u O b):D u O (aG op a b):=by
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
theorem fU {R u} (ae:List (ay R)) {p O a b} (op) (hp:Reach u ae p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q aw,Reach u ae q aw ∧ D u aw (aG op a b) ∧
      (∀ v,D u O v → D u aw v) ∧ q + bM a + bM b ≤ p + 1 + bM (aG op a b):=by
  classical
  by_cases c:an a ∨ an b
  · refine ⟨p,O,hp,eg op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:an a <;> by_cases cb:an b
    · simp only [bM,ca,cb,ef op ca cb,ite_true];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · simp only [bM,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬an a:=fun h=>c (Or.inl h)
    have cb : ¬an b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bk _ h,?_⟩
    simp only [bM,ca,cb,ite_false];omega
theorem dY {R u} {O:List (ay R)} {d a b} (hd:aL u d) (ha:D u O a) (hb:D u O b) :
    ∃ op x y,dl d a b = aG op x y ∧ D u O x ∧ D u O y ∧ bM x = bM a ∧ bM y = bM b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fp b,rfl,ha,bz hu hb,rfl,fs b⟩
  · exact ⟨false,fp a,b,rfl,bz hu ha,hb,fs a,rfl⟩
theorem ft {R u} (ae:List (ay R)) {p O a b} (d) (hd:aL u d) (hp:Reach u ae p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q aw,Reach u ae q aw ∧ D u aw (dl d a b) ∧
      (∀ v,D u O v → D u aw v) ∧ q + bM a + bM b ≤ p + 1 + bM (dl d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dY hd ha hb
  rw [e,← cx,← cy]
  exact fU ae op hp hx hy
theorem c9 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aH k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dt {R u} {bv:ay R} (nc : ¬an bv) {s ws}
    (h:Run u bv s ws) (ae:List (ay R)) {p O}
    (hp:Reach u ae p O) (hs:ec u O ws) :
    ∃ q aw,Reach u ae q aw ∧ D u aw bv ∧ q + dP ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dP,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bM,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have h6:ec u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp h6
    exact ⟨q,W,hW,hv,by simpa only [dP,← (eq.map bM).sum_eq] using hl⟩
  | @two s a b ai op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=ft ae op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:ec u T (dl op a b :: aH ka a (aH kb b ai)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c9 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c9 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dN:=en a (aH kb b ai) ka
    have hlen' := en b ai kb
    rw [ck] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ck,ck]
    omega
def ac (a:aJ):ay aT:=fun r=>bit r a
def bL (f:ay aT):aJ:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bi (f:ay aT) (r:aT):bit r (bL f) = f r:=by
  simp only [bit,bL,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ch (v:aJ):bL (ac v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bi (ac v) ⟨j,hj⟩
theorem ej (f:ay aT):ac (bL f) = f:=by funext r;exact bi f r
theorem j1 (a:aJ):ac (fS a) = fp (ac a):=by funext r;exact co _ _
theorem gT (d:Nat) (a b:aJ):ac (bA d a b) = dl d (ac a) (ac b):=by
  funext r;simp only [ac,bY,dl];split_ifs <;> rfl
theorem fx {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aH d a l).map f = aH d (f a) (l.map f):=by cases d <;> rfl
theorem cG {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aH k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c7 (k:Bool) (a:aJ) (l:List aJ) :
    (aH k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bZ (a b:aJ) (U:Finset aJ) :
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
theorem fv {u} {T:aJ} {k S} (h:Live u T k S) (v:List aJ)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ac T) k (v.map ac):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let ai:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aH kb b ai
    let tail:=aH ka a mid
    have er:ai.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ai:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ai:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ai.Nodup:=Finset.nodup_toList _
    have bm:=cG kb b ai hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aH];rw [h];exact ar
      · dsimp only [mid,aH];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cG ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aH ka a (aH kb b ai)).toFinset = U
      rw [c7,c7,er]
      exact bZ a b U
    have hf:bA d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bA d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bA d a b :: aH ka a (aH kb b ai)).map ac) at progress
    rw [List.map_cons,fx,fx,gT] at progress
    have perm:(a :: b :: ai).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem hJ (f:ay aT):bL (fp f) = fS (bL f):=by
  rw [← ch (fS (bL f)),j1,ej]
theorem fP (d:Bool) (f g:ay aT):bL (aG d f g) = bU d (bL f) (bL g):=by
  apply aX;intro r;rw [bi,bQ,bi,bi];cases d <;> rfl
theorem ce {u} {O:List (ay aT)} {a} (h:D u O a) :
    cK u ((O.map bL).map (cu u)) (bL a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bV
    cases b
    · exact Or.inl (aX fun i=>(bi _ i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(bi _ i).trans (bo i).symm)
  · have:=hJ a
    refine Or.inl ?_
    rw [← gS,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem d9 {u} {ae:List (ay aT)} {p O}
    (h:Reach u ae p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bL).map (cu u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ae.map bL).map (cu u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,fP] at sub
    have rep:=eI d (ce ha) (ce hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eJ (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aW (a:aJ):Bool := !(bit 0 a)
theorem gR {u} {w:List aJ} (h:w.all aW = true):w.map (cu u) = w:=by
  have e:w.map (cu u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gj (by have hw:=List.all_eq_true.mp h a ha;simp only [aW,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gn {u} {ae:List aJ} {p O T} (hp:aI T) (nT:aW T = true) (nR:ae.all aW = true)
    (h:Reach u (ae.map ac) p O) (hit:D u O (ac T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ae:=by
  have hm:=ce hit
  rw [ch] at hm
  unfold cK at hm
  rw [gj (by simp only [aW,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=d9 h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ae.map ac).map bL = ae:=by simp only [List.map_map,Function.comp_def,ch,List.map_id']
  rw [e,gR nR] at hs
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
theorem df {u T k S} (h:Live u T k S) (ae:List aJ) (a:aJ)
    (sub : ∀ v ∈ S,v ∈ ae) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ae,v ≠ a → bit r v = bit s v):a ∈ S:=by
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
def kf (u:Bool) (ae:List aJ) (T:aJ) (L:Nat):Prop :=
  ∀ p O,Reach u (ae.map ac) p O → D u O (ac T) → L ≤ p
def aj (u:Bool) (T:aJ) (cap:Nat) (S:Finset aJ):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def di (T:aJ) (ae:List aJ) (a:aJ):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ ae,v ≠ a → bit r v = bit s v
theorem dn {u ae T L} (hp:aI T) (nT:aW T = true) (nR:ae.all aW = true)
    (essential : ∀ a ∈ ae,di T ae a)
    (noRun:aj u T L ae.toFinset):kf u ae T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=gn hp nT nR h ha
  have he:ae.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact df run ae a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bT {v:aJ} (hv:aI v) : ¬an (ac v):=by
  rintro ⟨b,h⟩
  have hr:cK false [] v:=by
    apply bV
    cases b
    · exact Or.inl (aX fun i=>(congrFun h i).trans (aZ i).symm)
    · exact Or.inr (aX fun i=>(congrFun h i).trans (bo i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aJ:=BitVec.ofNat 64 a
def bB:Nat:=18446744073709551615
def fj (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gr (w p:Nat):fj w p = w.testBit p:=by
  unfold fj
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fk (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bC (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cD (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem jZ {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cd (w p:Nat):fk w (Nat.pow 2 p) = w.testBit p:=by
  unfold fk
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
    rw [jZ hnz];rfl
theorem hL (o a b:Nat):W (nb o a b) = bA o (W a) (W b):=by
  apply aX;intro r;rw [bY,az,az,az]
  by_cases h0:o = 0
  · subst h0;exact aC a b _
  by_cases h1:o = 1
  · subst h1;exact bC a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cD,aC];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [jZ h0,jZ h1,jZ h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cD,aC];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem hS (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bA o a b = bA e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bA,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem lW:W bB = dh:=by
  apply aX;intro r;rw [az,bo];revert r;decide +kernel
theorem kg {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bf (R:List Nat):List aJ:=R.map fun i=>W (xN i)
def gX (u:Bool) (R:List Nat) (T L:Nat):Prop:=kf u (bf R) (W T) L
def bn (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev mJ (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aW (W T) = true ∧ (bf R).Nodup ∧ (bf R).all aW = true ∧
  (∀ a ∈ bf R,di (W T) (bf R) a) ∧ aI (W T)
theorem bP {T R E} (h:bn T R E = true):mJ T R:=by
  simp only [bn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bf R,di (W T) (bf R) a:=by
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
theorem mN {u T R E K} (hB:bn T R E = true) (h:aj u (W T) K (bf R).toFinset) :
    gX u R T (K + 1):=by
  have b:=bP hB
  exact dn b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem eN : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def ba (ws:List aJ) (a b:aJ) (d:Nat) (ka kb:Bool):List aJ :=
  bA d a b :: aH ka a (aH kb b ((ws.erase a).erase b))
theorem el {l:List aJ} (h:l.Nodup) (a:aJ):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem g0 {u} {T:aJ} {cap:Nat} {ws:List aJ} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bA d a b ∉ ws →
      aI (bA d a b) → (ba ws a b d ka kb).length ≤ cap →
      aj u T (cap - 1) (ba ws a b d ka kb).toFinset) :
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
    have hz:=dv tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ai:=(ws.erase a).erase b
    have er:ai.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ai = (ws.erase a).erase b by rfl,el (hn.erase _) b,el hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aH ka a (aH kb b ai)).toFinset = U:=by
      rw [c7,c7,er,he,her]
      exact bZ a b U
    have rn:ai.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ai:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ai:=(hn.erase a).not_mem_erase
    have nk:=cG kb b ai rn br
    have ax:a ∉ aH kb b ai:=by cases hkb:kb;exact ar;simp only [aH,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(ba ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cG ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(ba ws a b d ka kb).toFinset = insert (bA d a b) U:=by
      change (bA d a b :: aH ka a (aH kb b ai)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=g6 tail
    have len:(ba ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ff (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bE (ai:List Nat) (a b z:Nat) (ka kb:Bool):List aJ:=W z :: aH ka (W a) (aH kb (W b) (ai.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def bd (ai:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ai else ai) else bif kb then b :: ai else ai)
theorem d0 (ai:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bd ai a b z ka kb).map W).toFinset = (bE ai a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [bd,bE,aH,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem fY (ai:List Nat) (a b z:Nat) (ka kb:Bool) :
    (bd ai a b z ka kb).length = (bE ai a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [bd,bE,aH,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem fZ {ai:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ bd ai a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ai:=by
  cases ka <;> cases kb <;> simp only [bd,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem g5 {ai:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bE ai a b z ka kb).Nodup) :
    ((bd ai a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((bd ai a b z ka kb).map W).toFinset.card = (bE ai a b z ka kb).length:=by
    rw [d0,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,fY]
def oT:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>oT xs n
theorem fe : ∀ {l:List α} {n:Nat} {x:α},oT l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fe h)
def lX:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && lX (y :: l)
theorem hO {l:List Nat} (h:lX l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [lX,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [lX,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem gY {l:List Nat} (h:lX l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=hO h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>kg (h2 x hx) (h2 y hy) e⟩
def dj (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,aj u (W T) k (s.map W).toFinset
theorem fT (u T k):dj u T k []:=fun _ h=>by cases h
private lemma bj {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dh) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bB || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bB || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact lW))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ah {u R T E K W'} (hB:bn T R E = true) (hI:dj u T K W')
    (h:W'.contains (R.map xN) = true):gX u R T (K + 1):=by
  apply mN hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bf,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:ay R):ay S:=fun r=>a (rows r)
theorem ek {R S:Type} (rows:S → R) (k:Bool) (a:ay R) (ws) :
    (aH k a ws).map (X rows) = aH k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cQ {R S:Type} (rows:S → R) (d) (a b:ay R) :
    X rows (dl d a b) = dl d (X rows a) (X rows b):=by unfold dl;split_ifs <;> rfl
theorem fg {R S:Type} {u} (rows:S → R) {bv s ws} (h:Run u bv s ws) :
    Run u (X rows bv) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ek,cQ] at ih ⊢;exact Run.two op hd ka kb ih
theorem dR {R S:Type} {u} (rows:S → R) {bv s ws} (h:Run u bv s ws)
    (nc : ¬an (X rows bv)) {ae:List (ay S)} {p O L}
    (hp:Reach u ae p O) (hs:ec u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ae q bs → D u bs (X rows bv) → L ≤ q) :
    L + dP (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dt nc (fg rows h) ae hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev ad:=Nat × Nat × List Nat × Bool
def cE (u:Bool) (R:List Nat) (T:Nat) (s:ad):Prop :=
  (∃ (f:aT → aT) (ae:List aJ),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bf R,D u (ae.map ac) (X f (ac a))) ∧
    ¬an (X f (ac (W T))) ∧
    ∀ p O,Reach u (ae.map ac) p O → D u O (X f (ac (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def fN (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (fN d l)
def f0 (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>f0 u (bif ff u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fu (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):ay aT:=X f (ac (W v))
def PS (u:Bool) (f:aT → aT) (O:List (ay aT)) (P:List Nat):Prop := ∀ v ∈ P,D u O (RF f v)
theorem cC (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=az _ _
theorem dV {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [az] at h;rw [cC,cC]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fh {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cC];exact Nat.zero_testBit _
theorem ji {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gq {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fp (RF f m):=by
  funext r;have h:=dom r;rw [az] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cC,cC]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem hV {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bM (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:an (RF f v):=by
      rw [← dV dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fh];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,ji dom];exact ⟨true,rfl⟩
    simp only [bM,c,↓reduceIte];exact Nat.le_refl 1
theorem mK {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):D u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dV dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fh];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,ji dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gq dom] at e
    have e' := bz hu e;rwa [ci] at e'
theorem jf {u} {f:aT → aT} {ae O p P} (o a b:Nat) (ho:ff u o = true) (hr:Reach u ae p O) (hP:PS u f O P)
    (ha:D u O (RF f a)) (hb:D u O (RF f b)) :
    ∃ aw,Reach u ae (p + 1) aw ∧ PS u f aw P ∧ D u aw (RF f (nb o a b)) ∧ ∀ v,D u O v → D u aw v:=by
  obtain ⟨e,he,heq⟩:=hS u o ho
  have hn:RF f (nb o a b) = dl e (RF f a) (RF f b):=by unfold RF;rw [hL,heq,gT,cQ]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dY (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bk _ (hP v hv),?_,fun v hv=>bk _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gu {u} {f:aT → aT} {O P} (hP:PS u f O P) (i:Nat):D u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fh⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem g7 {u} {f:aT → aT} {ae} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ae p O)
    (hP:PS u f O P) : ∃ aw,Reach u ae (p + cs.length) aw ∧ PS u f aw (f0 u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aw,Reach u ae (p + 1) aw ∧ PS u f aw (bif ff u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:ff u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bk _ (hP v hv)⟩
      · obtain ⟨aw,h1,h2,h3,_⟩:=jf c.1 _ _ ho hr hP (gu hP c.2.1) (gu hP c.2.2)
        refine ⟨aw,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aw,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bS:=Nat × Nat × Nat × List Nat
def cF (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cF u d m)
def cp (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cp u d P vs (Nat.add acc 1)
    else if avD u d P m then cp u d P vs acc
    else none
def du (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def eS (u:Bool) (k:Nat) (ai:List Nat) (a b z:Nat) (ka kb:Bool) (c:bS):Bool :=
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
theorem cS {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact mK dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cF u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dV dom v]
    unfold cF at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gq dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bz hn.1 got
      rwa [ci] at out
    · exact got
theorem cT {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),cp u d P l acc = some s0 →
      (∀ v ∈ l,D u O (RF f v)) ∧ acc + fN d l = s0
  | [],acc,s0,h=>by
    simp only [cp,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [fN,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cp at h;dsimp only at h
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fN d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cT dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cS dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (fN d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem j8 {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    fN d l ≤ dP (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ck];exact Nat.add_le_add (hV dom v) ih
theorem em {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ay aT)) :
    du d ka a + dP l ≤ dP (aH ka (RF f a) l):=by
  cases ka
  · simp only [du,aH,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (hV dom a) _
theorem gx (f:aT → aT) (ai:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bE ai a b z ka kb).map ac).map (X f) =
      RF f z :: aH ka (RF f a) (aH kb (RF f b) (ai.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bE,aH,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def jk (u:Bool) (_R:List Nat) (T:Nat) (c:bS):Prop :=
  ∃ (f:aT → aT) (ae:List aJ) (O:List (ay aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬an (X f (ac (W T))) ∧ Reach u (ae.map ac) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ae.map ac) p O → D u O (X f (ac (W T))) → c.2.1 ≤ p
theorem gZ {u R T c k ai a b o ka kb} (hc:jk u R T c) (ho:ff u o = true)
    (nd:(bE ai a b (nb o a b) ka kb).Nodup)
    (h:eS u k ai a b (nb o a b) ka kb c = true) :
    aj u (W T) k (bE ai a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ae,O,dom,nc,hr,hP,lo⟩:=hc
  unfold eS at h
  cases hr0:cp u c.1 c.2.2.2 ai 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cT dom hP ai 0 s0 hr0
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
        (fN c.1 ai + cn c.1 (nb o a b)) + (du c.1 ka a + du c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = du c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = du c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ae.map ac) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u O v → D u bank' v) ∧
        k + q < c.2.1 + ((fN c.1 ai + cn c.1 (nb o a b)) + (du c.1 ka a + du c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aw,n1,n2,n3,n4⟩:=jf o a b ho hr hP (cS dom hP ha') (cS dom hP hb')
        refine ⟨_,aw,n1,n2,n3,n4,?_⟩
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
    have supp:ec u bank' (((bE ai a b (nb o a b) ka kb).map ac).map (X f)):=by
      rw [gx]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aH kb (RF f b) (ai.map (RF f)),D u bank' v:=by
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
    have cW:=dR f (fv run _ nd rfl) nc r1 supp lo
    rw [gx,ck] at cW
    have m1:=em dom ka a (aH kb (RF f b) (ai.map (RF f)))
    have m2:=em dom kb b (ai.map (RF f))
    have m3:=j8 dom ai
    have m4:=hV dom (nb o a b)
    omega
def aK (u:Bool) (Z:List ad) (c:Nat × List (Nat × Nat × Nat)):bS :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(f0 u (fu s.1 s.2.2.1) c.2).map (cF u s.1))
theorem eT {u d} {f:aT → aT} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cF u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cF
  dsimp only
  split
  · rename_i hn
    rw [gq dom]
    simp only [Bool.and_eq_true] at hn
    exact bz hn.1 (hP x hx)
  · exact hP x hx
theorem al {u R T} {Z:List ad} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cE u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aK u Z),jk u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ae,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ae.map ac) (fu (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dV dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=g7 q.2 (Reach.start (u:=u) (ae:=ae.map ac)) ps
  exact ⟨f,ae,O,dom,nc,by simpa only [aK,Nat.zero_add] using b1,
    by simpa only [aK] using eT dom b2,lo⟩
def bu (f:aT → aT) (a:aJ):=bL fun r=>bit (f r) a
theorem aY (f:aT → aT) (a:aJ) (r:aT):bit r (bu f a) = bit (f r) a:=bi _ _
theorem go (f:aT → aT) (d:Nat) (a b:aJ):bu f (bA d a b) = bA d (bu f a) (bu f b):=by
  apply aX;intro r;simp only [aY,bY]
theorem gp (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bu f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aY,aY,hr] at he
  exact he
theorem dr (f:aT → aT):bu f zero = zero ∧ bu f dh = dh:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aY f zero ⟨j,hj⟩).trans ((aZ _).trans (aZ ⟨j,hj⟩).symm)
  · exact (aY f dh ⟨j,hj⟩).trans ((bo _).trans (bo ⟨j,hj⟩).symm)
theorem fw {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bu f T) k (S.image (bu f)):=by
  have inj:=gp f onto
  obtain ⟨fz,fo⟩:=dr f
  have pp (v) (p:aI v):aI (bu f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bu f (bA d a b) ∉ (insert a (insert b U)).image (bu f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,go] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def jn:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def jo:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def mL:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dg:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cm (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (mL i)) (Nat.land v (jn i) <<< dg i)) (Nat.land v (jo i) >>> dg i)
def gV (i:Nat) (r:aT):aT :=
  if (jn i).testBit r.val then Fin.ofNat 64 (r.val + dg i) else
    if (jo i).testBit r.val then Fin.ofNat 64 (r.val - dg i) else r
def eM (i:Nat) (r:aT):Prop :=
  ((mL i).testBit r.val = true ∧ (gV i r).val = r.val ∧ (decide (dg i ≤ r.val) && (jn i).testBit (r.val - dg i)) = false ∧ (jo i).testBit (dg i + r.val) = false) ∨
  ((mL i).testBit r.val = false ∧ dg i ≤ r.val ∧ (gV i r).val = r.val - dg i ∧ (jn i).testBit (r.val - dg i) = true ∧ (jo i).testBit (dg i + r.val) = false) ∨
  ((mL i).testBit r.val = false ∧ (gV i r).val = dg i + r.val ∧ (decide (dg i ≤ r.val) && (jn i).testBit (r.val - dg i)) = false ∧ (jo i).testBit (dg i + r.val) = true)
theorem cU : ∀ (i:Fin 5) (r:aT),eM i.val r ∧ gV i.val (gV i.val r) = r:=by
  unfold eM;decide +kernel
theorem dW (i:Nat) (hi:i < 5) (v:Nat):W (cm i v) = bu (gV i) (W v):=by
  apply aX;intro r;rw [az,aY,az]
  have e:(cm i v).testBit r.val = (((v.testBit r.val && (mL i).testBit r.val) ||
      (decide (dg i ≤ r.val) && (v.testBit (r.val - dg i) && (jn i).testBit (r.val - dg i)))) ||
      (v.testBit (dg i + r.val) && (jo i).testBit (dg i + r.val))):=by
    have s1:((Nat.land v (jn i) <<< dg i).testBit r.val) =
        (decide (dg i ≤ r.val) && (Nat.land v (jn i)).testBit (r.val - dg i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (jn i))
    have s2:((Nat.land v (jo i) >>> dg i).testBit r.val) =
        (Nat.land v (jo i)).testBit (dg i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (jo i))
    unfold cm;rw [bC,bC,s1,s2,aC,aC,aC]
  rw [e]
  rcases (cU ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (gV i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dg i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (gV i r).val = r.val - dg i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (gV i r).val = dg i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dg i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bH (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cm i v) v
theorem eH : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bH l a) = W (bH l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cm i a) = W (cm i b):=eH l hl' h
    rw [dW i hi a,dW i hi b] at e
    apply aX;intro r
    have e' := congrArg (bit (gV i r)) e
    rw [aY,aY,(cU ⟨i,hi⟩ r).2] at e'
    exact e'
def fO (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bH l T) T
theorem gk {u T k} (l:List Nat) (hT:fO T l = true) (s:List Nat)
    (h:aj u (W T) k ((s.map (bH l)).map W).toFinset):aj u (W T) k (s.map W).toFinset:=by
  simp only [fO,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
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
      have onto:Function.Surjective (gV i):=fun r=>⟨gV i r,(cU ⟨i,hi⟩ r).2⟩
      have r2:=fw run (gV i) onto
      rw [← dW i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cm i)).map W).toFinset = (s.map W).toFinset.image (bu (gV i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dW i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev oW:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev hK:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bF (q:oW):hK :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def mM (T:Nat) (q:oW):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fj T q.1 && fj T q.2.2.2.1 && fj T q.2.2.2.2.2 &&
  !(fj T q.2.1) && !(fj T q.2.2.1) && !(fj T q.2.2.2.2.1)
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
theorem dX (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
  have he:=dX b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dK {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem eP {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aC,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dL {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← eP hv]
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
def bt (bX bc:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fk w m then bX else 0) (Nat.mul (bt bX bc w ms) bc)
theorem fJ (N w:Nat) : ∀ P:List Nat,
    bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bt,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=fJ N w ps
    simp only [List.map_cons,bt,List.length_cons,Nat.succ_mul,cd]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem fK (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bt,bC,cd]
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
      have h6:i' * N + N + j - N = i' * N + j:=by omega
      rw [h6]
      exact fK N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aA (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fk w m then 1 else 0) (Nat.mul (aA w ms) 2)
theorem cB (w:Nat) : ∀ Q:List Nat,aA w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aA,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cB w qs
    simp only [List.map_cons,aA,List.length_cons,Nat.pow_succ,cd]
    change ((bif w.testBit q then 1 else 0) ||| (aA w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dJ (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aA w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aA,bC,cd]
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
      exact dJ w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d1 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cM run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [az];exact hpi.2) (by rw [az];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [az] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bK run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [az,az,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [az,az];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dp:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dp fuel mid (xs.take mid)) (dp fuel (Nat.sub n mid) (xs.drop mid))
def bx (l:List α):Index α:=dp 16 l.length l
def cZ:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>oT xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cZ l i else cZ r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cN {fm:Index α} {i:Nat} {x:α} (h:cZ fm i = some x) :
    x ∈ Index.flatten fm:=by
  induction fm generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fe h
    | inr mid =>
      simp only [cZ] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bS × List oW × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bS:=t.1
def Tabs.kws (t:Tabs):List oW:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def eV (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bS) (_kwms:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ai:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cZ cuts i with
    | some c=>eS u k ai a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match oT perms (Nat.div d nl),cZ nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=bd ai a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bH l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cX (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aF:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aE) then some hs
  else match hs with
    | h :: hs' => if eV u k n0 n1 nl cuts aO perms nx (H ++ aF) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cO dS aq kz:Nat) (H aF hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor aq kz
  match cX u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z true true (Nat.lor m0 (Nat.lor cO dS)) hs with
  | none=>none
  | some hs1 =>
  match cX u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z true false (Nat.lor m0 cO) hs1 with
  | none=>none
  | some hs2 =>
  match cX u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z false true (Nat.lor m0 dS) hs2 with
  | none=>none
  | some hs3 =>
  cX u aE k rlen n0 n1 nl cuts aO perms nx H aF a b z false false m0 hs3
def bG (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cO b ub vb dS aq:Nat) (H aF hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z0 cO dS aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aF hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z1 cO dS aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aF hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bB || mem1 z2 s then some hs2
      else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z2 cO dS aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aF hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bB || mem1 z3 s then some hs3
    else aQ true aE k rlen n0 n1 nl cuts aO perms nx a b z3 cO dS aq (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aF hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bB || mem1 z0 s then some hs
      else aQ false aE k rlen n0 n1 nl cuts aO perms nx a b z0 cO dS aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aF hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bB || mem1 z1 s then some hs1
    else aQ false aE k rlen n0 n1 nl cuts aO perms nx a b z1 cO dS aq (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aF hs1
def fW (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cO:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dS) :: bs,_ :: aF,_ :: sfs,aR,hs =>
    let j6:=match sfs with | x :: _=>x | []=>0
    let aq:=Nat.lor aR j6
    match bG u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO b ub vb dS aq H aF hs with
    | none=>none
    | some hs' => fW u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO (b :: H) bs aF sfs (Nat.lor aR dS) hs'
  | _,_,_,_,hs=>some hs
def g3 (u:Bool) (aE k rlen n0 n1 nl:Nat) (cuts:Index bS) (aO:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cO) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match fW u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO H as asWs sfs aR hs with
    | none=>none
    | some hs' => g3 u aE k rlen n0 n1 nl cuts aO perms nx s (a :: H) as asWs sfs (Nat.lor aR cO) hs'
  | _,_,_,_,hs=>some hs
def mO (u:Bool) (bX bc cr aE:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bt bX bc w PM
  let vw:=Nat.mul (aA w QM) cr
  let vw' := bif u then vw else Nat.sub aE vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def j7 (u:Bool) (T:Nat) (k n0 n1 nl bX bc cr aE:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aO:Index hK)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(lX s && !(mem1 T s)) then none
  else
    let cR:=s.map (mO u bX bc cr aE PM QM)
    g3 u aE k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cR s (aP cR) 0 hs
def cj (u:Bool) (T k n0 n1 nl bX bc cr aE:Nat) (PM QM:List Nat)
    (cuts:Index bS) (aO:Index hK) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match j7 u T k n0 n1 nl bX bc cr aE PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => cj u T k n0 n1 nl bX bc cr aE PM QM cuts aO perms nx ss hs'
abbrev aD (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,jk u R T c) ∧ t.kws.all (mM T) = true ∧ t.perms.all (fO T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def ed (T:Nat) (t:Tabs):Bool :=
  t.kws.all (mM T) && t.perms.all (fO T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fj T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fj T n))
theorem ao {u R T t} (hc : ∀ c ∈ t.cuts,jk u R T c) (h:ed T t = true):aD u R T t:=by
  simp only [ed,gr,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem fX {u R T t k aw o ai a b ja jb i} {ct:Index bS} {nx:Index (List Nat)} (ht:aD u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ s ∈ aw,aj u (W T) k (s.map W).toFinset)
    (ho4:ff u o = true) (nk:(bE ai a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ bd ai a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:eV u k t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx ai a b (nb o a b) ja jb i = true) :
    aj u (W T) k (bE ai a b (nb o a b) ja jb).toFinset:=by
  unfold eV at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:oT t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aw.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cZ nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aw.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dN,hall0⟩:=hi
        have hall : ∀ x ∈ bd ai a b (nb o a b) ja jb,mem1 (bH l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fe hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [fO,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d0]
        apply gk l hsym
        have h6:(((bd ai a b (nb o a b) ja jb).map (bH l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((bd ai a b (nb o a b) ja jb).map (bH l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bH l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eH l hlt5 he⟩
          exact hgen _ (g5 nk)
        have hcard:(s.map W).toFinset.card ≤ (((bd ai a b (nb o a b) ja jb).map (bH l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dN]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le h6 hcard]
        exact hn s (hnx ▸ cN hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cZ ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact gZ (ht.1 q (hct ▸ cN hg)) ho4 nk hi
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
theorem d2 (u:Bool) (P Q:List Nat):ap u P Q 0 [] :=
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
theorem kc (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aA w (Q.map (Nat.pow 2))) (aV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cV u P Q (w,bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aA w (Q.map (Nat.pow 2))) (aV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=fJ N w P
  have hvw:vw < 2 ^ (M * N):=da N M (aA w (Q.map (Nat.pow 2))) (cB w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dK
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=fK N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [db N M (aA w (Q.map (Nat.pow 2))) (cB w Q) i j hi hj,dJ w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dL hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aC,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cD,etu,etv']
    simp only [↓reduceIte]
theorem eL (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cV u P Q x) →
    ap u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d2 u P Q
  | x :: xs,hxs=>by
    have ih:=eL u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem d3 {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem eW {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ap u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dK
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aC,dL hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cD,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bg (ai:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ai ++ z :: aH ja a (aH jb b [])).map W).toFinset = (bE ai a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bE,aH,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cY {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aF hs hs' : List Nat} {extra:List Nat}
    (ht:aD u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,aj u (W T0) k (sx.map W).toFinset)
    (ho4:ff u o = true) (nk:(bE (H ++ aF) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ bd (H ++ aF) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aF).length) (hfit:(H ++ aF).length + (bl ja + bl jb) ≤ k)
    (hmc:ap u t.mts t.xts m ((H ++ aF) ++ extra))
    (hefin:(((H ++ aF) ++ extra).map W).toFinset = (bE (H ++ aF) a b (nb o a b) ja jb).toFinset)
    (hbr:cX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
      H aF a b (nb o a b) ja jb m hs = some hs') :
    aj u (W T0) k (bE (H ++ aF) a b (nb o a b) ja jb).toFinset:=by
  unfold cX at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:eV u k t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx (H ++ aF) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact fX ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d1 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem eQ {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cO dS aq kz:Nat} {H aF hs hs' : List Nat}
    (ht:aD u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,aj u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (H ++ aF)).Perm s)
    (hfit:(H ++ aF).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ap u t.mts t.xts aq (H ++ aF))
    (hka:ap u t.mts t.xts cO [a]) (hkb:ap u t.mts t.xts dS [b])
    (hkz:ap u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
      a b (nb o a b) cO dS aq kz H aF hs = some hs') :
    aj u (W T0) k (bE (H ++ aF) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:ff u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [ff,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aF)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bE (H ++ aF) a b z ja jb).Nodup:=by
    have n1:=cG jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aH jb (W b) ((H ++ aF).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aH,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cG ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aF)).map W:=by
      rcases c9 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c9 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ bd (H ++ aF) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases fZ hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
  set aO:=bx (t.kws.map bF)
  set m0:=Nat.lor aq kz
  cases h1:cX u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx H aF a b z true true (Nat.lor m0 (Nat.lor cO dS)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cX u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx H aF a b z true false (Nat.lor m0 cO) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cX u aE k (s.length - 2) n0 n1 nl cuts aO t.perms nx H aF a b z false true (Nat.lor m0 dS) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bg (H ++ aF) a b z false false) hchk
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bg (H ++ aF) a b z false true) h3
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bg (H ++ aF) a b z true false) h2
        · exact cY ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bg (H ++ aF) a b z true true) h1
theorem fL {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aw:List (List Nat)} {ct:Index bS} {nx:Index (List Nat)} {s:List Nat} {a ua va cO b ub vb dS aq o:Nat} {ja jb:Bool}
    {H aF hs hs_out:List Nat}
    (ht:aD u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw) (hn : ∀ sx ∈ aw,aj u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (H ++ aF)).Perm s) (hfit:(H ++ aF).length + (bl ja + bl jb) ≤ k)
    (ha:cV u t.mts t.xts (a,ua,va,cO)) (hb:cV u t.mts t.xts (b,ub,vb,dS))
    (hkR:ap u t.mts t.xts aq (H ++ aF))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dh)
    (hpk:bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
      s a ua va cO b ub vb dS aq H aF hs = some hs_out) :
    aj u (W T) k (bE (H ++ aF) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    eQ ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bq ha) (bq hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cO dS aq (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aF hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=d3 (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aC,aC,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aC,aC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=d3 (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aC,bC,aC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bC,bC];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s then some hs
        else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
          a b (Nat.land a b) cO dS aq (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aF hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
            a b (Nat.lor a b) cO dS aq (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aF hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cO dS aq (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aF hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bB || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eW (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aC,aC];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bB || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eW (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bC,bC];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bB || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eW (u:=true) (z:=nb 2 a b) (@cc ua ub _ ha.1) (@cc va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bI,bI,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cD,aC,cD,aC]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bB || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eW (u:=true) (z:=nb 3 a b) (@cc ub ua _ hb.1) (@cc vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bI,bI,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cD,aC,cD,aC]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gw {u:Bool} {aE k rlen n0 n1 nl:Nat} {cuts:Index bS} {aO:Index hK}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cO:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ap u P Q aR H →
    fW u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO H ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      ap u P Q aq (pW ++ bW) ∧
      bG u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO w.1 w.2.1 w.2.2.1 w.2.2.2 aq pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cV u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eL u P Q tl htl
      unfold fW at hgo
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
        cases hpk_eq:bG u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: H):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : fW u aE k rlen n0 n1 nl cuts aO perms nx s a ua va cO (hd.1 :: H) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,aq,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem jm {u:Bool} {aE k rlen n0 n1 nl:Nat} {cuts:Index bS} {aO:Index hK}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cV u P Q x) → ap u P Q aR H →
    g3 u aE k rlen n0 n1 nl cuts aO perms nx s H ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ap u P Q aq (pW ++ bW) ∧
        bG u aE k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 aq pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (aq:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ap u P Q aq (pW ++ bW) ∧
        bG u aE k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 aq pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aR hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cV u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cV u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold g3 at hgo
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
        cases hbk0:fW u aE k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:fW u aE k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gw tl tlWs H aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩:=gw tl tlWs H aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,aq,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ap u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: H):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : g3 u aE k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: H) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,aq,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,aq,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem mI {u R T E t k aw s hs hs_out} {ct:Index bS} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:aD u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ sx ∈ aw,aj u (W T) k (sx.map W).toFinset)
    (h:j7 u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx s hs = some hs_out) :
    aj u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bP hB
  unfold j7 at h
  dsimp only at h
  cases hpre:lX s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=gY ha
    have lt:=(hO ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=kg (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cR:=s.map (mO u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cR.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cR,cV u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact kc u t.mts t.xts (lt w hw)
    apply g0 ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dN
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
    have hgo' : g3 u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
        s [] cR s (aP cR) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=jm cR s [] 0 hs hs_out hfst.symm hwinfo (d2 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb},
        cV u t.mts t.xts (p1,u1,v1,k1) → cV u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ap u t.mts t.xts aq (pW ++ bW) →
        bG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aw.length ct (bx (t.kws.map bF)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 aq pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bA d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        aj u (W T) k (bE (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW aq hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact fL ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,aq,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dN;unfold ba at h
        cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (hL d a c) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold ba bE;rw [hL];ext v;cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dN;unfold ba at h
        cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=g1 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [hL];exact (fq hd _ _).symm) fits
      have e:(ba (s.map W) (W a) (W c) d ka kb).toFinset = (bE (pW ++ bW) c a (nb (dm d) c a) kb ka).toFinset:=by
        unfold ba bE;rw [hL,fq hd];ext v;cases ka <;> cases kb <;> simp only [aH,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c8 {u R T E t k aw} {ct:Index bS} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:aD u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aw)
    (hn : ∀ sx ∈ aw,aj u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cj u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bx (t.kws.map bF)) t.perms nx Ws hs = true →
    dj u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cj at hl
    cases h1:j7 u T k t.cuts.length (t.cuts.length + t.kws.length) aw.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bx (t.kws.map bF)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact mI hB ht hct hnx hn h1
      · exact c8 hB ht hct hnx hn ss hs' hl st hst
def hU (t:Tabs) (n0 n1 bX M N bc cr aE:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bc (Nat.pow 2 t.xts.length) &&
  Nat.beq bX (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cr (aV t.xts.length t.mts.length) &&
  Nat.beq aE (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def eO (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bX M N bc cr aE:Nat) (PM QM:List Nat) (cuts:Index bS) (aO:Index hK):Prop :=
  bn T R E = true ∧ aD u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bc = Nat.pow 2 t.xts.length ∧
  bX = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cr = aV t.xts.length t.mts.length ∧
  aE = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bx (t.kws.map bF)
theorem ab {u R T E t n0 n1 bX M N bc cr aE PM QM cuts} (hB:bn T R E = true) (ht:aD u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:hU t n0 n1 bX M N bc cr aE PM QM = true) :
    eO u R T E t n0 n1 bX M N bc cr aE PM QM cuts (bx (t.kws.map bF)):=by
  simp only [hU,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dO {u R T E t k aw Wpart n0 n1 nl bX M N bc cr aE PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:eO u R T E t n0 n1 bX M N bc cr aE PM QM cuts aO)
    (hI:dj u T k aw) (hnl:nl = aw.length) (hnx:(Index.flatten nx) = aw)
    (h:cj u T k n0 n1 nl bX bc cr aE PM QM cuts aO t.perms nx Wpart hs = true) :
    dj u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c8 hB ht ecuts hnx hI Wpart hs h
def kh (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def j2 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bB else T
def au:List aJ:=bf [0,1,2,3,4,5]
def cg (r:aT) (i:Fin 6):Bool:=bit r (au.getD i.val zero)
theorem j9:List.ofFn (fun i:Fin 6=>au.getD i.val zero) = au:=rfl
theorem j5 (r:aT):List.ofFn (cg r) = au.map (bit r):=by rw [← j9,List.map_ofFn];rfl
theorem jj : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eK (r:aT) (i:Fin 6):cg r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (az r (xN 0)).trans (eN 0 r)
  | ⟨1,_⟩=>exact (az r (xN 1)).trans (eN 1 r)
  | ⟨2,_⟩=>exact (az r (xN 2)).trans (eN 2 r)
  | ⟨3,_⟩=>exact (az r (xN 3)).trans (eN 3 r)
  | ⟨4,_⟩=>exact (az r (xN 4)).trans (eN 4 r)
  | ⟨5,_⟩=>exact (az r (xN 5)).trans (eN 5 r)
theorem hH (r:aT):PEqualNP.MetaComplexity.tableIndex (cg r) = r.val:=by
  have he:cg r = fun i:Fin 6=>r.val.testBit i.val:=funext (eK r)
  rw [he];exact jj r
theorem fQ (T:Nat) : ∀ r:aT,bit r (W T) = kh T (cg r):=by
  intro r;rw [az];simp only [kh,hH]
theorem gW (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bN C.gates au).getD i zero) = (C.wires (List.ofFn (cg r))).getD i false:=by
  rw [← hR,eU _ _ _ (fun g hg=>(h g hg).1),j5];rfl
def gU (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fi (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cg (gU b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eK]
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
theorem fM (x:Fin 6 → Bool) :
    cg (gU (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fi]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem fR {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bN C.gates au).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kh T x:=by
  have heq' : (bN C.gates au).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← fM x]
  change (C.wires (List.ofFn (cg (gU (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← gW C h C.output (gU (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',fQ]
theorem jg {T_raw:Nat} {E} (hB:bn (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aU g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = kh T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aU g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bB else T_raw)) k au.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bB else T_raw
  have b:=bP hB
  have goalEq:(bN C.gates au).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (gW C legal C.output r).trans ((computes (cg r)).trans (fQ T_raw r).symm)
  have hnorm:cu u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(az 0 T_raw).trans hb0
      rw [ht,gj hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bB:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(az 0 T_raw).trans hb0
      rw [ht];unfold cu;simp only [hbw,Bool.true_and,ite_true]
      apply aX;intro r;rw [co,az,az]
      have hfr:bB.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=c6 (u:=u) (bN C.gates au) C.output
  unfold cK at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=jl (u:=u) C.gates au legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold au at sub
  rw [gR b.2.2.2.1] at sub
  have eq:S = au.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact df run au a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem hX {u:Bool} {T L:Nat} {E} (hB:bn T [0,1,2,3,4,5] E = true) (low:gX u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k au.toFinset:=by
  intro k small run
  have nd:au.Nodup:=(bP hB).2.2.1
  have steps:=fv run au nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dt (bT (bP hB).2.2.2.2.2) steps (au.map ac) Reach.start (fun _ h=>Or.inl h)
  have cW:=low q O built hit
  omega
theorem g2 (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bD (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dN:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dN]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dN ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dN,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact g2 g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma dM (gs:List Gate) (h:gs.countP aU = 1) :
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
private lemma d4 {wa wb:List Bool} {va vb:Bool} (dN:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dN ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dN,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma eR (gs:List Gate) :
    gs.countP aU + gs.countP (fun q => !aU q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aU g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def lV (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem ds {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (j2 T) Tp = true)
    (hnm:lV T p0 p1 p2 p3 = true)
    (hB:bn Tp [0,1,2,3,4,5] E = true)
    (hf:gX true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kh T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bB else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bn (if T.testBit 0 then T ^^^ bB else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [lV,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold kh;have:=jj ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aU) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aU g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bD C.gates (cl C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cH p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aU = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dM C.gates h1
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
        bD pre (cl pre lgpre hpre) (x p0) (x p1) rfl (cH p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p1) (x p2) rfl (cH p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bD pre (cl pre lgpre hpre) (x p2) (x p3) rfl (cH p2 p3 h23)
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
        have hstep23:=d4 l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bD post (cl post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cf g hgop hpre01 hv1
        have hstep01:=d4 l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bD post (cl post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=eR C.gates
  have lt:C.gates.countP (fun q => !aU q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=jg hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact hX hB hf k (by omega) (hTpEq ▸ run)
def dZ (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dZ base n (Nat.div w base)
def g4 (base oU:Nat) (oV:List Nat):List Nat :=
  oV.flatMap (dZ base oU)
def eX (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cv (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fj (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fj c 0
def eY (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cv (eX m i) r then Nat.pow 2 i else 0)) 0) 64

def dw (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eX m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fj (xN i) (eY m r) == cv c r)) &&
  (List.range 64).all (fun r=>let q:=eY m r;fj d q && ((fj T q ^^ fl) == fj G r))
theorem af {R T R' E' G d k vs m fl} (b:bn G R' E' = true) (lo:gX true R' G k)
    (h:dw R T R' G d vs m fl = true):cE true R T (d,k,vs,fl):=by
  have bp:=bP b
  simp only [dw,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gr] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨eY m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(az _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bf R,D true ((bf R').map ac) (X f (ac a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eX m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cv c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [az]
      exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bf R').map ac) (ac (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:X f (ac (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fj c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fj c 0)
        rw [az,az]
        exact (he r.val r.isLt).trans (by simp only [cv,hc,Bool.cond_false,j,gr])
      rw [e]
      cases hp:fj c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bz rfl av
  have e:X f (ac (W T)) = if fl then fp (ac (W G)) else ac (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [az]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (az _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (eY m r.val) = !(bit r (W G))
      rw [az,← hr,Bool.not_not]
  refine ⟨⟨f,bf R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bT bp.2.2.2.2.2
    · intro hc
      apply bT bp.2.2.2.2.2
      rw [← ci (ac (W G))]
      exact bO hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change D true O (fp (ac (W G))) at ha
      have hh:=bz rfl ha
      rw [ci] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=g4 b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bx ((U b n ws).take len)
def fV (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ai:=Nat.div w base
    let gates:=(dZ 256 count ai).map fV
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ai (Nat.pow 256 count))
def ee (dict:Index Nat) (cW:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cW then ee dict cW xs ((cZ dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: ee dict cW xs ((row.take (Nat.sub x cW)).reverse)
def F (dict:Index Nat) (cW:Nat) (ws:List Nat):List (List Nat) :=
  ee dict cW ws []
abbrev L:=dj true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=fT true
theorem S {T R E t n0 n1 bX M N bc cr aE PM QM cuts aO k mH nl} {nx:Index (List Nat)}
    (hc:eO true R T E t n0 n1 bX M N bc cr aE PM QM cuts aO)
    (hp:L T k mH) (hn:nl = mH.length) (hx:Index.flatten nx = mH)
    (d:List (List Nat)) (hs:List Nat)
    (h:cj true T k n0 n1 nl bX bc cr aE PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dO hs hc hp hn hx h
abbrev bR:=BinaryTree (Option Nat)
abbrev V (value:Nat):bR := .node (some value) .nil .nil
abbrev J (left right:bR):bR := .node none left right
def dk:Nat → Nat → List Nat → List bR → bR
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ai:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dk fuel ai more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dk fuel ai xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bR :=
  dk len shape (U b n ws) []
def ea:bR → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then ea l (Nat.div w 2) else ea r (Nat.div w 2)
def dq (fm:bR) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ai):=ea fm w
      if Nat.beq v escape then Nat.mod ai b :: dq fm escape b fuel (Nat.div ai b)
      else v :: dq fm escape b fuel ai
def Y (fm:bR) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dq fm escape b 512)
abbrev A R T (ss:List ad) := ∀ s ∈ ss,cE true R T s
theorem bh {R T}:A R T []:=fun _ h=>by cases h
theorem ag {R T s ss} (h:cE true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem fn {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bn T R E = true
abbrev Lo R T k:=gX true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  eO true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aV n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ak (z:List ad):Index (Nat × List (Nat × Nat × Nat)) → Index bS
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aK true z))
  | .node (.inr k) l r=>Index.branch k (ak z l) (ak z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem I (z b):Index.flatten (ak z b) = (Index.flatten b).map (aK true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ak,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 84 18446744073709551616 32 [0xa000a000a000a0008a8a8a8a8a8a8a8a888888888888888850f050f050f050f0505050505050505050005000500050003f3f3f3f000000003f3f0000ffff00003f3f00003f3f000033330000ffff00003300ff00ff00ff0030303030f0f0f0f02a2a2a2a2a2a2a2a22222222222222220f0fffff000000000f0f0f0f000000000f0f00000f0f00000f00ff00ff00ff000f00ff000f00ff000c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0c0c0c0c000000000ace0ace0ace0ace0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a00f0f0f000f0f0f000cc00cc00cc00cc0000ff00ff00ff000000f0f0f0f0f0f00000cccccccccccc0000cc00cc00cc0000000000cccccccc,0xf030f030f030f030f000ff00f000ff00f000f000f000f000eeeeeeeeeeeeeeeee0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdcccccccccccccccccccccccccc0c0c0c0cccccccc00000000ccccc0c0c0c0c0c0cccc00cc00cc00cccccc0000cccc0000cccc0000c0c00000cccc000000000000cc40cc40cc40cc40cc00cc00cc00cc00cc00cc00c000c000c444c444c444c444c0c0ccccc0c0ccccc0c0c0c0ccccccccc0c0c0c0c0c0c0c0c0c0c0c000000000c0c00000c0c00000c000ff00c000ff00c000cc00c000cc00af00af00af00af00aaaaaaaaaaaaaaaaaaaa0000aaaa0000aa00aa00aa00aa00a2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0a0a0a0a0a0a0a0,0xfffffffff0f0f0f0ffffffffc0c0c0c0ffffffff00000000ffffc0c0c0c0c0c0ffff0000ffff0000ffff000000000000ff50ff50ff50ff50ff00ff00ff00ff00fcfcfcfcf0f0f0f0fcfc0000f0f00000fc00fc00f000f000faaafaaafaaafaaaf3f30000f3f30000f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0f0f0f000000000f0f000f000f000f0f0f00000ffff0000f0f00000f0f00000f0f0000000000000]
def e9:=0x6e6e6e6e6e6e6e6e
def h7:List Nat:=[0,1,2]
def mQ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem eZ:Bp e9 h7 mQ:=by decide +kernel
def lY:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jp:A h7 e9 lY :=
  bh
def mP:=(BC [])
def oX:=ak lY mP
def mR:Tabs:=((Index.flatten mP).map (aK true lY),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mS:aD true h7 e9 mR :=
  ao (al jp (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gb:Cf h7 e9 mQ mR 0 5 3 oX:=ab eZ mS (I _ _) (by decide +kernel)
def pw:bR:=K 15 0x7914 128 585 [0x8a890077297254]
def jq:=F Wd 84 ((U 64 85 [0xe62]).take 2)
def oY:=(B jq)
def jr:=F Wd 84 (Y pw 100 128 [0xb5863])
def oZ:=(B jr)
def mT:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ga:Lo h7 e9 4:=by
  have f1:=S gb (nx:=B []) (nl:=0) (Z e9 0) rfl rfl
  have q1:L e9 1 jq:=(f1 jq (U 2 512 []) (by decide +kernel))
  have e1:1 = jq.length:=by decide +kernel
  have f2:=S gb (nx:=oY) q1 e1 rfl
  have q2:L e9 2 jr:=(f2 jr (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = jr.length:=by decide +kernel
  have f3:=S gb (nx:=oZ) q2 e2 rfl
  have q3:L e9 3 mT:=(f3 mT (U 4 256 [0xb1]) (by decide +kernel))
  exact ah eZ q3 (by decide +kernel)
def gc:=0x2e2e2e2e2e2e2e2e
def iE:List Nat:=[0,1,2]
def nr:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem dQ:Bp gc iE nr:=by decide +kernel
def md:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:A iE gc md :=
  bh
def nq:=(BC [])
def o5:=ak md nq
def ns:Tabs:=((Index.flatten nq).map (aK true md),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nt:aD true iE gc ns :=
  ao (al jA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem me:Cf iE gc nr ns 0 4 4 o5:=ab dQ nt (I _ _) (by decide +kernel)
def nu:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eh:Lo iE gc 3:=by
  have f2:=S me (nx:=B []) (nl:=0) (Z gc 1) rfl rfl
  have q2:L gc 2 nu:=(f2 nu (U 2 512 []) (by decide +kernel))
  exact ah dQ q2 (by decide +kernel)
def fb:=0x2c2c2c2c2c2c2c2c
def i5:List Nat:=[0,1,2]
def n5:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem i4:Bp fb i5 n5:=by decide +kernel
def mq:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jG:A i5 fb mq :=
  bh
def nZ:=(BC [])
def o6:=ak mq nZ
def n6:Tabs:=((Index.flatten nZ).map (aK true mq),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7:aD true i5 fb n6 :=
  ao (al jG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gd:Cf i5 fb n5 n6 0 3 5 o6:=ab i4 n7 (I _ _) (by decide +kernel)
def px:bR:=K 21 0x1f2164 128 585 [0x9501b25522b9c8f1dba]
def jH:=F Wd 84 ((U 128 73 [0x457551db9]).take 5)
def o7:=(B jH)
def jI:=F Wd 84 (Y px 100 128 [0x1526cf6d76c7])
def o8:=(B jI)
def n8:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mo:Lo i5 fb 4:=by
  have f1:=S gd (nx:=B []) (nl:=0) (Z fb 0) rfl rfl
  have q1:L fb 1 jH:=(f1 jH (U 2 512 []) (by decide +kernel))
  have e1:2 = jH.length:=by decide +kernel
  have f2:=S gd (nx:=o7) q1 e1 rfl
  have q2:L fb 2 jI:=(f2 jI (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = jI.length:=by decide +kernel
  have f3:=S gd (nx:=o8) q2 e2 rfl
  have q3:L fb 3 n8:=(f3 n8 (U 4 256 [0x63]) (by decide +kernel))
  exact ah i4 q3 (by decide +kernel)
def ei:=0x2ac82ac82ac82ac8
def g8:List Nat:=[0,1,2,3]
def oa:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem jJ:Bp ei g8 oa:=by decide +kernel
def og:List ad:=[(0xaaaa,4,[1,3,2],false),(0xcccc,3,[0,2,3],false),(0xf0f0,4,[0,1,3],false)]
def mr:List ad:=og
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:A g8 ei mr :=
  (show A g8 ei og from ag (af (m:=0x4621) eZ ga (by decide +kernel)) (ag (af (m:=0x6412) dQ eh (by decide +kernel)) (ag (af (m:=0x6142) i4 mo (by decide +kernel)) (bh))))
def n9:=(BC (JC 32 4 0x400c008))
def o9:=ak mr n9
def oc:Tabs:=((Index.flatten n9).map (aK true mr),[],[[]],[3,6,7,9,11,13],[0,1,2,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem od:aD true g8 ei oc :=
  ao (al jK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ge:Cf g8 ei oa oc 4 6 10 o9:=ab jJ od (I _ _) (by decide +kernel)
def pu:bR:=K 21 0x1d9318 128 585 [0xe7255604ea054b155cc]
def jL:=F Wd 84 (Y pu 100 128 [0x2743d115])
def pc:=(B jL)
def jM:=F Wd 84 (Y pu 100 128 [0x1379ace8e9b95])
def pd:=(B jM)
def oe:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ob:Lo g8 ei 6:=by
  have f3:=S ge (nx:=B []) (nl:=0) (Z ei 2) rfl rfl
  have q3:L ei 3 jL:=(f3 jL (U 2 512 []) (by decide +kernel))
  have e3:2 = jL.length:=by decide +kernel
  have f4:=S ge (nx:=pc) q3 e3 rfl
  have q4:L ei 4 jM:=(f4 jM (U 8 170 [0x401075c]) (by decide +kernel))
  have e4:3 = jM.length:=by decide +kernel
  have f5:=S ge (nx:=pd) q4 e4 rfl
  have q5:L ei 5 oe:=(f5 oe (U 8 170 [0x1248418242a249249201]) (by decide +kernel))
  exact ah jJ q5 (by decide +kernel)
def fc:=0x2828282828282828
def i6:List Nat:=[0,1,2]
def oi:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem mt:Bp fc i6 oi:=by decide +kernel
def mu:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:A i6 fc mu :=
  bh
def oh:=(BC [])
def pf:=ak mu oh
def oj:Tabs:=((Index.flatten oh).map (aK true mu),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ok:aD true i6 fc oj :=
  ao (al jN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gf:Cf i6 fc oi oj 0 2 6 pf:=ab mt ok (I _ _) (by decide +kernel)
def py:bR:=K 17 0x1d264 128 585 [0x25404aa4572743e4]
def jO:=F Wd 84 ((U 128 73 [0x203b50907]).take 5)
def pg:=(B jO)
def jP:=F Wd 84 (Y py 100 128 [0x27abbc])
def ph:=(B jP)
def ol:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pe:Lo i6 fc 4:=by
  have f1:=S gf (nx:=B []) (nl:=0) (Z fc 0) rfl rfl
  have q1:L fc 1 jO:=(f1 jO (U 2 512 []) (by decide +kernel))
  have e1:2 = jO.length:=by decide +kernel
  have f2:=S gf (nx:=pg) q1 e1 rfl
  have q2:L fc 2 jP:=(f2 jP (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = jP.length:=by decide +kernel
  have f3:=S gf (nx:=ph) q2 e2 rfl
  have q3:L fc 3 ol:=(f3 ol (U 4 256 [0x39]) (by decide +kernel))
  exact ah mt q3 (by decide +kernel)
def fG:=0x28a828a828a828a8
def g9:List Nat:=[0,1,2,3]
def oo:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
theorem jQ:Bp fG g9 oo:=by decide +kernel
def ov:List ad:=[(0xaaaa,4,[1,2,3],false)]
def mv:List ad:=ov
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:A g9 fG mv :=
  (show A g9 fG ov from ag (af (m:=0x6421) eZ ga (by decide +kernel)) (bh))
def om:=(BC (JC 16 5 0x4614414214010))
def pi:=ak mv om
def os:Tabs:=((Index.flatten om).map (aK true mv),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ot:aD true g9 fG os :=
  ao (al jR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mw:Cf g9 fG oo os 5 5 11 pi:=ab jQ ot (I _ _) (by decide +kernel)
def ou:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oq:Lo g9 fG 5:=by
  have f4:=S mw (nx:=B []) (nl:=0) (Z fG 3) rfl rfl
  have q4:L fG 4 ou:=(f4 ou (U 8 170 [0x23440000]) (by decide +kernel))
  exact ah jQ q4 (by decide +kernel)
def gh:=0x8a808a808a808a8
def i8:List Nat:=[0,1,2,3]
def ox:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem gg:Bp gh i8 ox:=by decide +kernel
def mx:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:A i8 gh mx :=
  bh
def ow:=(BC [])
def pj:=ak mx ow
def oy:Tabs:=((Index.flatten ow).map (aK true mx),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oz:aD true i8 gh oy :=
  ao (al jS (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem my:Cf i8 gh ox oy 0 4 12 pj:=ab gg oz (I _ _) (by decide +kernel)
def oA:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:Lo i8 gh 4:=by
  have f3:=S my (nx:=B []) (nl:=0) (Z gh 2) rfl rfl
  have q3:L gh 3 oA:=(f3 oA (U 2 512 []) (by decide +kernel))
  exact ah gg q3 (by decide +kernel)
def fH:=0x8a008a008a008a0
def hA:List Nat:=[0,1,2,3]
def oC:List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem jT:Bp fH hA oC:=by decide +kernel
def oH:List ad:=[(0xaaaa,4,[1,2,3],false)]
def mA:List ad:=oH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:A hA fH mA :=
  (show A hA fH oH from ag (af (m:=0x6421) i4 mo (by decide +kernel)) (bh))
def oB:=(BC (JC 16 5 0x4314012212110))
def pk:=ak mA oB
def oE:Tabs:=((Index.flatten oB).map (aK true mA),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oF:aD true hA fH oE :=
  ao (al jU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mB:Cf hA fH oC oE 5 3 13 pk:=ab jT oF (I _ _) (by decide +kernel)
def oG:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:Lo hA fH 5:=by
  have f4:=S mB (nx:=B []) (nl:=0) (Z fH 3) rfl rfl
  have q4:L fH 4 oG:=(f4 oG (U 8 170 [0x23440000]) (by decide +kernel))
  exact ah jT q4 (by decide +kernel)
def fI:=0x888a0800888a080
def hD:List Nat:=[0,1,2,3,4]
def oJ:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,5,13),(4,3,19)]
theorem mC:Bp fI hD oJ:=by decide +kernel
def oN:List ad:=[(0xaaaaaaaa,6,[1,2,3,4],false),(0xcccccccc,5,[0,2,4,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false)]
def mD:List ad:=oN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:A hD fI mD :=
  (show A hD fI oN from ag (af (m:=0x86421) jJ ob (by decide +kernel)) (ag (af (m:=0x68412) jQ oq (by decide +kernel)) (ag (af (m:=0x86142) gg i7 (by decide +kernel)) (ag (af (m:=0x81642) jT oD (by decide +kernel)) (bh)))))
def oI:=(BC (JC 32 7 0x3305902881c0208))
def pm:=ak mD oI
def oK:Tabs:=((Index.flatten oI).map (aK true mD),[],[],[7,13,15,19,23,27],[0,1,2,3,4,5,6,8,9,10,11,12,14,16,17,18,20,21,22,24,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oL:aD true hD fI oK :=
  ao (al jV (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mE:Cf hD fI oJ oK 7 6 26 pm:=ab mC oL (I _ _) (by decide +kernel)
def pz:bR:=K 15 0x6b24 8 1365 [0x7eb1a]
def oM:=F Wd 84 ((U 128 73 [0x4f9915ca5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pl:Lo hD fI 7:=by
  have f6:=S mE (nx:=B []) (nl:=0) (Z fI 5) rfl rfl
  have q6:L fI 6 oM:=(f6 oM (Y pz 7 8 [0x35553636a86ffffedc002a882d0ff3]) (by decide +kernel))
  exact ah mC q6 (by decide +kernel)
def fd:=0x7e7e7e7e7e7e7e7e
def jc:List Nat:=[0,1,2]
def oP:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem i9:Bp fd jc oP:=by decide +kernel
def mG:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:A jc fd mG :=
  bh
def oO:=(BC [])
def pn:=ak mG oO
def oQ:Tabs:=((Index.flatten oO).map (aK true mG),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oR:aD true jc fd oQ :=
  ao (al jW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gi:Cf jc fd oP oQ 0 6 2 pn:=ab i9 oR (I _ _) (by decide +kernel)
def pv:bR:=K 19 0x764c4 128 585 [0x12e48c783bc3b522b9]
def jX:=F Wd 84 (Y pv 100 128 [0xace6266d5])
def po:=(B jX)
def jY:=F Wd 84 (Y pv 100 128 [0x1b4e63a98e3])
def pq:=(B jY)
def oS:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mF:Lo jc fd 5:=by
  have f2:=S gi (nx:=B []) (nl:=0) (Z fd 1) rfl rfl
  have q2:L fd 2 jX:=(f2 jX (U 2 512 []) (by decide +kernel))
  have e2:3 = jX.length:=by decide +kernel
  have f3:=S gi (nx:=po) q2 e2 rfl
  have q3:L fd 3 jY:=(f3 jY (U 16 128 [0xa5]) (by decide +kernel))
  have e3:3 = jY.length:=by decide +kernel
  have f4:=S gi (nx:=pq) q3 e3 rfl
  have q4:L fd 4 oS:=(f4 oS (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact ah i9 q4 (by decide +kernel)
def cw:=0x6eea6eea6eea6eea
def eo:List Nat:=[0,1,2,3]
def kj:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem h8:Bp cw eo kj:=by decide +kernel
def km:List ad:=[(0xcccc,5,[0,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def h9:List ad:=km
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ia:A eo cw h9 :=
  (show A eo cw km from ag (af (m:=0x6412) i9 mF (by decide +kernel)) (ag (af (m:=0x6142) eZ ga (by decide +kernel)) (ag (af (m:=0x1642) eZ ga (by decide +kernel)) (bh))))
def ki:=(BC (JC 32 11 0x220599094cc8624249185012811200c008))
def mV:=ak h9 ki
def kk:Tabs:=((Index.flatten ki).map (aK true h9),[],[[],[2]],[1,3,5,6,7,9,10,11,13,14],[0,2,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lZ:aD true eo cw kk :=
  ao (al ia (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dT:Cf eo cw kj kk 11 10 6 mV:=ab h8 lZ (I _ _) (by decide +kernel)
def mW:bR:=K 43 0x726e4c9e498 128 585 [0x26454ae6a56ab364315c9909f38684577a8321b]
def o0:bR:=K 23 0x7646e0 16 1024 [0x163a5027984b]
def gy:=F Wd 84 ((U 128 73 [0x4c8ab92d48ac529b]).take 9)
def mX:=(B gy)
def gz:=F Wd 84 (Y mW 100 128 [0x1e53377a76685bb37cdd9ae6a9d390f4cc55ae6e03766d9bb34c])
def mY:=(B gz)
def gA:=F Wd 84 (Y mW 100 128 [0x1ec86eecdc6ecd0])
def mZ:=(B gA)
def kl:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mU:Lo eo cw 7:=by
  have f3:=S dT (nx:=B []) (nl:=0) (Z cw 2) rfl rfl
  have q3:L cw 3 gy:=(f3 gy (U 16 128 [0x94]) (by decide +kernel))
  have e3:2 = gy.length:=by decide +kernel
  have f4:=S dT (nx:=mX) q3 e3 rfl
  have q4:L cw 4 gz:=(f4 gz (U 16 128 [0x488855b542274054702c1]) (by decide +kernel))
  have e4:11 = gz.length:=by decide +kernel
  have f5:=S dT (nx:=mY) q4 e4 rfl
  have q5:L cw 5 gA:=(f5 gA (Y o0 11 32 [0xb955769b3f3f3d19e2c1654904ad6ada2bc3690b45feb55e6f6ed569f3c38db4060b4dffb5]) (by decide +kernel))
  have e5:3 = gA.length:=by decide +kernel
  have f6:=S dT (nx:=mZ) q5 e5 rfl
  have q6:L cw 6 kl:=(f6 kl (U 16 128 [0x20d112211110011e22fb00c1111]) (by decide +kernel))
  exact ah h8 q6 (by decide +kernel)
def d6:=0xacacacacacacacac
def fA:List Nat:=[0,1,2]
def ko:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem d5:Bp d6 fA ko:=by decide +kernel
def ib:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ic:A fA d6 ib :=
  bh
def kn:=(BC [])
def m5:=ak ib kn
def kp:Tabs:=((Index.flatten kn).map (aK true ib),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l0:aD true fA d6 kp :=
  ao (al ic (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem js:Cf fA d6 ko kp 0 4 4 m5:=ab d5 l0 (I _ _) (by decide +kernel)
def kq:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fy:Lo fA d6 3:=by
  have f2:=S js (nx:=B []) (nl:=0) (Z d6 1) rfl rfl
  have q2:L d6 2 kq:=(f2 kq (U 2 512 []) (by decide +kernel))
  exact ah d5 q2 (by decide +kernel)
def dx:=0xacccacccacccaccc
def ep:List Nat:=[0,1,2,3]
def kt:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem fB:Bp dx ep kt:=by decide +kernel
def kx:List ad:=[(0xf0f0,3,[0,1,3],false)]
def ig:List ad:=kx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ii:A ep dx ig :=
  (show A ep dx kx from ag (af (m:=0x6142) d5 fy (by decide +kernel)) (bh))
def ks:=(BC (JC 16 1 0x0))
def m6:=ak ig ks
def ku:Tabs:=((Index.flatten ks).map (aK true ig),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l3:aD true ep dx ku :=
  ao (al ii (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:Cf ep dx kt ku 1 8 8 m6:=ab fB l3 (I _ _) (by decide +kernel)
def kv:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ie:Lo ep dx 4:=by
  have f3:=S jt (nx:=B []) (nl:=0) (Z dx 2) rfl rfl
  have q3:L dx 3 kv:=(f3 kv (U 2 512 [0x0]) (by decide +kernel))
  exact ah fB q3 (by decide +kernel)
def dy:=0x2cec2cec2cec2cec
def es:List Nat:=[0,1,2,3]
def kA:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
theorem d7:Bp dy es kA:=by decide +kernel
def kD:List ad:=[(0xaaaa,4,[1,2,3],false),(0xf0f0,3,[0,1,3],false)]
def ij:List ad:=kD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ik:A es dy ij :=
  (show A es dy kD from ag (af (m:=0x6421) eZ ga (by decide +kernel)) (ag (af (m:=0x6142) dQ eh (by decide +kernel)) (bh)))
def ky:=(BC (JC 16 4 0x42140180))
def m7:=ak ij ky
def kB:Tabs:=((Index.flatten ky).map (aK true ij),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l4:aD true es dy kB :=
  ao (al ik (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:Cf es dy kA kB 4 8 8 m7:=ab d7 l4 (I _ _) (by decide +kernel)
def kC:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fC:Lo es dy 5:=by
  have f4:=S ju (nx:=B []) (nl:=0) (Z dy 3) rfl rfl
  have q4:L dy 4 kC:=(f4 kC (U 4 256 [0x5e50]) (by decide +kernel))
  exact ah d7 q4 (by decide +kernel)
def dz:=0x2aec2aec2aec2aec
def et:List Nat:=[0,1,2,3]
def kF:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem il:Bp dz et kF:=by decide +kernel
def kI:List ad:=[(0xaaaa,5,[1,2,3],false),(0xf0f,3,[0,1,3],false),(0xf0f0,3,[0,1,3],false)]
def im:List ad:=kI
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem io:A et dz im :=
  (show A et dz kI from ag (af (m:=0x6421) i9 mF (by decide +kernel)) (ag (af (m:=0x6042) d5 fy (by decide +kernel)) (ag (af (m:=0x6142) dQ eh (by decide +kernel)) (bh))))
def kE:=(BC (JC 32 7 0x21850828214008208))
def m9:=ak im kE
def kG:Tabs:=((Index.flatten kE).map (aK true im),[],[],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l5:aD true et dz kG :=
  ao (al io (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jv:Cf et dz kF kG 7 8 8 m9:=ab il l5 (I _ _) (by decide +kernel)
def kH:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m8:Lo et dz 6:=by
  have f5:=S jv (nx:=B []) (nl:=0) (Z dz 4) rfl rfl
  have q5:L dz 5 kH:=(f5 kH (U 8 170 [0x82358c1212482250492]) (by decide +kernel))
  exact ah il q5 (by decide +kernel)
def dA:=0x2acc2acc2acc2acc
def ew:List Nat:=[0,1,2,3]
def kK:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem ip:Bp dA ew kK:=by decide +kernel
def kN:List ad:=[(0xaaaa,4,[1,3,2],false),(0xf0f,3,[0,1,3],false)]
def iq:List ad:=kN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ir:A ew dA iq :=
  (show A ew dA kN from ag (af (m:=0x4621) eZ ga (by decide +kernel)) (ag (af (m:=0x6042) d5 fy (by decide +kernel)) (bh)))
def kJ:=(BC (JC 16 4 0x46142108))
def ne:=ak iq kJ
def kL:Tabs:=((Index.flatten kJ).map (aK true iq),[],[],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l6:aD true ew dA kL :=
  ao (al ir (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:Cf ew dA kK kL 4 7 9 ne:=ab ip l6 (I _ _) (by decide +kernel)
def kM:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem na:Lo ew dA 5:=by
  have f4:=S jw (nx:=B []) (nl:=0) (Z dA 3) rfl rfl
  have q4:L dA 4 kM:=(f4 kM (U 4 256 [0xc854]) (by decide +kernel))
  exact ah ip q4 (by decide +kernel)
def dc:=0x3e3e3e3e3e3e3e3e
def fE:List Nat:=[0,1,2]
def kP:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem fD:Bp dc fE kP:=by decide +kernel
def iu:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iv:A fE dc iu :=
  bh
def kO:=(BC [])
def nf:=ak iu kO
def kQ:Tabs:=((Index.flatten kO).map (aK true iu),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l7:aD true fE dc kQ :=
  ao (al iv (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fa:Cf fE dc kP kQ 0 5 3 nf:=ab fD l7 (I _ _) (by decide +kernel)
def o3:bR:=K 15 0x7914 128 585 [0x8cf12877317254]
def gB:=F Wd 84 ((U 128 73 [0x2339]).take 2)
def ng:=(B gB)
def gC:=F Wd 84 (Y o3 100 128 [0xce893])
def nh:=(B gC)
def kR:=F Wd 84 ((U 128 73 [0x115ca5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem it:Lo fE dc 4:=by
  have f1:=S fa (nx:=B []) (nl:=0) (Z dc 0) rfl rfl
  have q1:L dc 1 gB:=(f1 gB (U 2 512 []) (by decide +kernel))
  have e1:1 = gB.length:=by decide +kernel
  have f2:=S fa (nx:=ng) q1 e1 rfl
  have q2:L dc 2 gC:=(f2 gC (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gC.length:=by decide +kernel
  have f3:=S fa (nx:=nh) q2 e2 rfl
  have q3:L dc 3 kR:=(f3 kR (U 4 256 [0x39]) (by decide +kernel))
  exact ah fD q3 (by decide +kernel)
def dB:=0x3efc3efc3efc3efc
def ex:List Nat:=[0,1,2,3]
def kT:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem iw:Bp dB ex kT:=by decide +kernel
def kW:List ad:=[(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0xff00,4,[0,1,2],false)]
def ix:List ad:=kW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iy:A ex dB ix :=
  (show A ex dB kW from ag (af (m:=0x6420) eZ ga (by decide +kernel)) (ag (af (m:=0x6421) i9 mF (by decide +kernel)) (ag (af (m:=0x1642) fD it (by decide +kernel)) (bh))))
def kS:=(BC (JC 32 7 0x11a4892429204c100))
def nj:=ak ix kS
def kU:Tabs:=((Index.flatten kS).map (aK true ix),[],[],[2,3,4,5,6,7,9,10,11,12,13],[0,1,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l8:aD true ex dB kU :=
  ao (al iy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jx:Cf ex dB kT kU 7 11 5 nj:=ab iw l8 (I _ _) (by decide +kernel)
def o4:bR:=K 15 0x6e48 8 1365 [0x5ac678]
def kV:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ni:Lo ex dB 6:=by
  have f5:=S jx (nx:=B []) (nl:=0) (Z dB 4) rfl rfl
  have q5:L dB 5 kV:=(f5 kV (Y o4 7 8 [0x3ffffd6d4b804824]) (by decide +kernel))
  exact ah iw q5 (by decide +kernel)
def dC:=0xafc0afc0afc0afc
def ey:List Nat:=[0,1,2,3]
def kY:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem iz:Bp dC ey kY:=by decide +kernel
def k3:List ad:=[(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def iA:List ad:=k3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:A ey dC iA :=
  (show A ey dC k3 from ag (af (m:=0x6421) fD it (by decide +kernel)) (ag (af (m:=0x6042) d5 fy (by decide +kernel)) (bh)))
def kX:=(BC (JC 16 4 0x42141108))
def nn:=ak iA kX
def kZ:Tabs:=((Index.flatten kX).map (aK true iA),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem l9:aD true ey dC kZ :=
  ao (al iB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jy:Cf ey dC kY kZ 4 8 8 nn:=ab iz l9 (I _ _) (by decide +kernel)
def k0:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nm:Lo ey dC 5:=by
  have f4:=S jy (nx:=B []) (nl:=0) (Z dC 3) rfl rfl
  have q4:L dC 4 k0:=(f4 k0 (U 4 256 [0xe050]) (by decide +kernel))
  exact ah iz q4 (by decide +kernel)
def dD:=0xaac0aac0aac0aac0
def ez:List Nat:=[0,1,2,3]
def k5:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem gD:Bp dD ez k5:=by decide +kernel
def k9:List ad:=[(0xcccc,3,[0,2,3],false)]
def iC:List ad:=k9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:A ez dD iC :=
  (show A ez dD k9 from ag (af (m:=0x6412) d5 fy (by decide +kernel)) (bh))
def k4:=(BC (JC 16 1 0x0))
def np:=ak iC k4
def k7:Tabs:=((Index.flatten k4).map (aK true iC),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mc:aD true ez dD k7 :=
  ao (al iD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:Cf ez dD k5 k7 1 6 10 np:=ab gD mc (I _ _) (by decide +kernel)
def k8:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k6:Lo ez dD 4:=by
  have f3:=S jz (nx:=B []) (nl:=0) (Z dD 2) rfl rfl
  have q3:L dD 3 k8:=(f3 k8 (U 2 512 [0x0]) (by decide +kernel))
  exact ah gD q3 (by decide +kernel)
def d8:=0xeac8eac8eac8eac8
def fF:List Nat:=[0,1,2,3]
def lc:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem eA:Bp d8 fF lc:=by decide +kernel
def iF:List ad:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iG:A fF d8 iF :=
  bh
def lb:=(BC [])
def nw:=ak iF lb
def ld:Tabs:=((Index.flatten lb).map (aK true iF),[],[],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mf:aD true fF d8 ld :=
  ao (al iG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jB:Cf fF d8 lc ld 0 8 8 nw:=ab eA mf (I _ _) (by decide +kernel)
def lf:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:Lo fF d8 4:=by
  have f3:=S jB (nx:=B []) (nl:=0) (Z d8 2) rfl rfl
  have q3:L d8 3 lf:=(f3 lf (U 2 512 []) (by decide +kernel))
  exact ah eA q3 (by decide +kernel)
def dE:=0xeaaac080eaaac080
def eB:List Nat:=[0,1,2,3,4]
def lh:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,6,14),(4,1,17)]
theorem iH:Bp dE eB lh:=by decide +kernel
def lk:List ad:=[(0xcccccccc,4,[0,2,3,4],false)]
def iI:List ad:=lk
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iJ:A eB dE iI :=
  (show A eB dE lk from ag (af (m:=0x86412) eA gE (by decide +kernel)) (bh))
def lg:=(BC (JC 16 1 0x0))
def nz:=ak iI lg
def li:Tabs:=((Index.flatten lg).map (aK true iI),[],[],[7,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,3,4,5,6,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mg:aD true eB dE li :=
  ao (al iJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jC:Cf eB dE lh li 1 12 20 nz:=ab iH mg (I _ _) (by decide +kernel)
def lj:=F Wd 84 ((U 128 73 [0x4f9915ca5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ny:Lo eB dE 5:=by
  have f4:=S jC (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 lj:=(f4 lj (U 2 512 [0x0]) (by decide +kernel))
  exact ah iH q4 (by decide +kernel)
def dF:=0xaca0aca0aca0aca
def eC:List Nat:=[0,1,2,3]
def lm:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem iK:Bp dF eC lm:=by decide +kernel
def lq:List ad:=[(0xcccc,3,[0,2,3],false)]
def iL:List ad:=lq
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:A eC dF iL :=
  (show A eC dF lq from ag (af (m:=0x6412) dQ eh (by decide +kernel)) (bh))
def ll:=(BC (JC 16 1 0x0))
def nB:=ak iL ll
def ln:Tabs:=((Index.flatten ll).map (aK true iL),[],[],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mh:aD true eC dF ln :=
  ao (al iM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:Cf eC dF lm ln 1 6 10 nB:=ab iK mh (I _ _) (by decide +kernel)
def lp:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nA:Lo eC dF 4:=by
  have f3:=S jD (nx:=B []) (nl:=0) (Z dF 2) rfl rfl
  have q3:L dF 3 lp:=(f3 lp (U 2 512 [0x0]) (by decide +kernel))
  exact ah iK q3 (by decide +kernel)
def dG:=0xac00ac00ac00ac0
def eD:List Nat:=[0,1,2,3]
def ls:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem gF:Bp dG eD ls:=by decide +kernel
def lx:List ad:=[(0xaaaa,4,[1,3,2],false)]
def iN:List ad:=lx
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:A eD dG iN :=
  (show A eD dG lx from ag (af (m:=0x4621) i4 mo (by decide +kernel)) (bh))
def lr:=(BC (JC 16 5 0x2212114314010))
def nC:=ak iN lr
def lv:Tabs:=((Index.flatten lr).map (aK true iN),[],[],[6,7,9,11],[0,1,2,3,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mi:aD true eD dG lv :=
  ao (al iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jE:Cf eD dG ls lv 5 4 12 nC:=ab gF mi (I _ _) (by decide +kernel)
def lw:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lu:Lo eD dG 5:=by
  have f4:=S jE (nx:=B []) (nl:=0) (Z dG 3) rfl rfl
  have q4:L dG 4 lw:=(f4 lw (U 8 170 [0x8d1000]) (by decide +kernel))
  exact ah gF q4 (by decide +kernel)
def dd:=0x2eea2eea2eea2eea
def eE:List Nat:=[0,1,2,3]
def lz:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem iP:Bp dd eE lz:=by decide +kernel
def lC:List ad:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def iQ:List ad:=lC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:A eE dd iQ :=
  (show A eE dd lC from ag (af (m:=0x6420) mt pe (by decide +kernel)) (ag (af (m:=0x6412) fD it (by decide +kernel)) (ag (af (m:=0x6142) dQ eh (by decide +kernel)) (ag (af (m:=0x1642) dQ eh (by decide +kernel)) (bh)))))
def ly:=(BC (JC 32 4 0x6208))
def nE:=ak iQ ly
def lA:Tabs:=((Index.flatten ly).map (aK true iQ),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mj:aD true eE dd lA :=
  ao (al iR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gG:Cf eE dd lz lA 4 9 7 nE:=ab iP mj (I _ _) (by decide +kernel)
def gH:=F Wd 84 ((U 128 73 [0x4c8af5ca5]).take 5)
def nF:=(B gH)
def lB:=F Wd 84 ((U 128 73 [0x9915ca5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nD:Lo eE dd 6:=by
  have f4:=S gG (nx:=B []) (nl:=0) (Z dd 3) rfl rfl
  have q4:L dd 4 gH:=(f4 gH (U 2 512 [0x1]) (by decide +kernel))
  have e4:1 = gH.length:=by decide +kernel
  have f5:=S gG (nx:=nF) q4 e4 rfl
  have q5:L dd 5 lB:=(f5 lB (U 8 170 [0x28c01200024069364b000]) (by decide +kernel))
  exact ah iP q5 (by decide +kernel)
def dH:=0xaac0c0c0aac0c0c0
def eF:List Nat:=[0,1,2,3,4]
def lE:List (Nat × Nat × Nat):=[(0,24,25),(1,4,6),(2,2,6),(3,17,25),(4,9,25)]
theorem iS:Bp dH eF lE:=by decide +kernel
def lH:List ad:=[(0xcccccccc,4,[0,2,3,4],false)]
def iT:List ad:=lH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:A eF dH iT :=
  (show A eF dH lH from ag (af (m:=0x86412) fB ie (by decide +kernel)) (bh))
def lD:=(BC (JC 16 2 0x6810))
def nH:=ak iT lD
def lF:Tabs:=((Index.flatten lD).map (aK true iT),[],[],[6,7,14,15,22,23,25,27,29,31],[0,1,2,3,4,5,8,9,10,11,12,13,16,17,18,19,20,21,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mk:aD true eF dH lF :=
  ao (al iU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jF:Cf eF dH lE lF 2 10 22 nH:=ab iS mk (I _ _) (by decide +kernel)
def lG:=F Wd 84 ((U 128 73 [0x4f9915ca5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nG:Lo eF dH 5:=by
  have f4:=S jF (nx:=B []) (nl:=0) (Z dH 3) rfl rfl
  have q4:L dH 4 lG:=(f4 lG (U 2 512 [0x2]) (by decide +kernel))
  exact ah iS q4 (by decide +kernel)
def cA:=0xac0fac00ac0fac0
def eG:List Nat:=[0,1,2,3,4]
def lJ:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,12,28)]
theorem iV:Bp cA eG lJ:=by decide +kernel
def lM:List ad:=[(0x55555555,4,[2,1,3,4],false),(0xaaaaaaaa,5,[1,3,2,4],false),(0x33333333,4,[3,0,2,4],false),(0xcccccccc,5,[0,2,3,4],false),(0x50505050,3,[1,3,4],false),(0x33003300,3,[0,2,4],false),(0xffff,4,[2,3,0,1],false),(0xffff0000,5,[0,1,2,3],false)]
def iW:List ad:=lM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:A eG cA iW :=
  (show A eG cA lM from ag (af (m:=0x86240) gg i7 (by decide +kernel)) (ag (af (m:=0x84621) d7 fC (by decide +kernel)) (ag (af (m:=0x82604) gg i7 (by decide +kernel)) (ag (af (m:=0x86412) d7 fC (by decide +kernel)) (ag (af (m:=0x64120) dQ eh (by decide +kernel)) (ag (af (m:=0x61402) dQ eh (by decide +kernel)) (ag (af (m:=0x4286) eA gE (by decide +kernel)) (ag (af (m:=0x18642) gF lu (by decide +kernel)) (bh)))))))))
def lI:=(BC (JC 64 12 0x6465a09e1866e4889230428020))
def nJ:=ak iW lI
def lK:Tabs:=((Index.flatten lI).map (aK true iW),[],[[],[0,2]],[6,7,9,11,12,13,14,15,22,23,25,27],[0,1,2,3,4,5,8,10,16,17,18,19,20,21,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ml:aD true eG cA lK :=
  ao (al iX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dU:Cf eG cA lJ lK 12 12 20 nJ:=ab iV ml (I _ _) (by decide +kernel)
def nL:bR:=K 35 0x7593c9898 128 585 [0x2654c95aabf7a8c6890e1a0b90b3d2c5]
def nK:bR:=K 25 0x1c9a564 16 1024 [0x2c315948ba76]
def gI:=F Wd 84 ((U 128 73 [0x4f99144d48a94685]).take 9)
def nM:=(B gI)
def gJ:=F Wd 84 (Y nL 100 128 [0x1dc0d5f252b7c2a8f7351])
def nN:=(B gJ)
def gK:=F Wd 84 (Y nL 100 128 [0x7854f73d957b92edee21])
def nO:=(B gK)
def lL:=F Wd 84 ((U 128 73 [0x4f9915ca5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nI:Lo eG cA 7:=by
  have f3:=S dU (nx:=B []) (nl:=0) (Z cA 2) rfl rfl
  have q3:L cA 3 gI:=(f3 gI (U 2 512 []) (by decide +kernel))
  have e3:2 = gI.length:=by decide +kernel
  have f4:=S dU (nx:=nM) q3 e3 rfl
  have q4:L cA 4 gJ:=(f4 gJ (U 16 128 [0xecd]) (by decide +kernel))
  have e4:4 = gJ.length:=by decide +kernel
  have f5:=S dU (nx:=nN) q4 e4 rfl
  have q5:L cA 5 gK:=(f5 gK (Y nK 12 32 [0x65678db87e87fe428cc7d4dfffb7fbdbecdc0dadb2804b2fa49]) (by decide +kernel))
  have e5:4 = gK.length:=by decide +kernel
  have f6:=S dU (nx:=nO) q5 e5 rfl
  have q6:L cA 6 lL:=(f6 lL (Y nK 12 32 [0x1844e76422efb3beeb0c16ca619883e34cd5aab36dde1757c756]) (by decide +kernel))
  exact ah iV q6 (by decide +kernel)
def bw:=0x2e2ecc00ea2ac000
def de:List Nat:=[0,1,2,3,4,5]
def lO:List (Nat × Nat × Nat):=[(0,16,17),(1,12,14),(2,10,14),(3,6,14),(4,1,17),(5,10,42)]
theorem iY:Bp bw de lO:=by decide +kernel
def lR:List ad:=[(0x5555555555555555,7,[1,3,5,4,2],false),(0xf0f0f0f0f0f0f0f,5,[4,1,5,3,0],false),(0xffffffff,5,[3,0,4,1,2],false),(0xffffffff00000000,7,[0,3,1,4,2],false),(0x4444444444444444,6,[3,5,4,2],false),(0x8888888888888888,6,[3,4,5,2],false),(0xa0a0a0a0a0a0a0a0,5,[3,4,5,1],false),(0x5500550055005500,5,[1,2,5,4],false)]
def lS:List ad:=[(0xaa00aa00aa00aa00,7,[4,1,2,5],false),(0x5555000055550000,5,[1,3,5,2],false),(0xaaaaaaaa,4,[3,4,1,2],false),(0x5555555500000000,4,[1,3,4,2],false),(0xaaaaaaaa00000000,5,[3,4,1,2],false),(0xc0c0c0c0c0c0c0c,4,[4,5,3,0],false),(0xcc00cc00cc00cc00,6,[0,2,5,4],false),(0xcccc0000cccc0000,5,[3,0,5,2],false)]
def lT:List ad:=[(0xcccccccc,4,[3,0,4,2],false),(0x4444444400000000,3,[3,4,2],false),(0xf000f000f000f000,5,[0,1,4,5],false),(0xf0f00000f0f00000,4,[0,3,1,5],false),(0xf0f0f0f0,4,[3,0,4,1],false),(0xf0f0f0f00000000,4,[1,4,0,3],false),(0xf0f0f0f000000000,5,[0,3,1,4],false),(0xff000000ff000000,6,[0,1,2,5],false)]
def lU:List ad:=[(0xff00ff00000000,4,[4,0,1,2],false),(0xff00ff0000000000,5,[0,1,4,2],false),(0xffff0000,4,[3,0,1,2],false),(0xff000000000000,3,[0,1,2],false)]
def iZ:List ad:=((lR ++ lS) ++ (lT ++ lU))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i0:A de bw iZ :=
  (fn (fn (show A de bw lR from ag (af (m:=0x684a20) mC pl (by decide +kernel)) (ag (af (m:=0x62804a) iH ny (by decide +kernel)) (ag (af (m:=0x62a84) iS nG (by decide +kernel)) (ag (af (m:=0x184a62) iV nI (by decide +kernel)) (ag (af (m:=0x462810) jJ ob (by decide +kernel)) (ag (af (m:=0x642811) il m8 (by decide +kernel)) (ag (af (m:=0x642181) ip na (by decide +kernel)) (ag (af (m:=0x681420) jQ oq (by decide +kernel)) (bh))))))))) (show A de bw lS from ag (af (m:=0x821641) h8 mU (by decide +kernel)) (ag (af (m:=0x614820) jT oD (by decide +kernel)) (ag (af (m:=0x42861) fB ie (by decide +kernel)) (ag (af (m:=0x164820) gg i7 (by decide +kernel)) (ag (af (m:=0x142861) d7 fC (by decide +kernel)) (ag (af (m:=0x426018) eA gE (by decide +kernel)) (ag (af (m:=0x681412) iw ni (by decide +kernel)) (ag (af (m:=0x612814) iz nm (by decide +kernel)) (bh)))))))))) (fn (show A de bw lT from ag (af (m:=0x62814) gD k6 (by decide +kernel)) (ag (af (m:=0x142610) dQ eh (by decide +kernel)) (ag (af (m:=0x861142) d7 fC (by decide +kernel)) (ag (af (m:=0x814162) iK nA (by decide +kernel)) (ag (af (m:=0x62184) gD k6 (by decide +kernel)) (ag (af (m:=0x148026) eA gE (by decide +kernel)) (ag (af (m:=0x184162) gF lu (by decide +kernel)) (ag (af (m:=0x811642) iP nD (by decide +kernel)) (bh))))))))) (show A de bw lU from ag (af (m:=0x120864) gg i7 (by decide +kernel)) (ag (af (m:=0x161842) d7 fC (by decide +kernel)) (ag (af (m:=0x12864) fB ie (by decide +kernel)) (ag (af (m:=0x110642) dQ eh (by decide +kernel)) (bh)))))))
def lN:=(IC 48 (IC 16 (BC (JC 256 16 0x4041902840d86098c07848381068085058)) (IC 16 (BC (JC 256 16 0x8a0144116841642188d060b1b86071206019006041c870b0)) (BC (JC 256 16 0x6629826a2282662a800160496471a83044216839680144a144818a680240916621)))) (IC 32 (IC 16 (BC (JC 256 16 0x881940203a68d18c11685180ae881a607967716491a0440968314080028082026a21)) (BC (JC 256 16 0x692982442268716a2964c988661a46496829203968618c19682164296b29447118))) (IC 16 (BC (JC 256 16 0x403968196031441944b140612049669922396a61427982442a4429462980692a4571)) (BC (JC 256 6 0x6619aa661a6891644942394001)))))
def nQ:=ak iZ lN
def lP:Tabs:=((Index.flatten lN).map (aK true iZ),[],[[]],[14,15,17,19,21,25,27,29,30,31,42,43,46,47,49,50,51,53,57,58,59,61],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,16,18,20,22,23,24,26,28,32,33,34,35,36,37,38,39,40,41,44,45,48,52,54,55,56,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mm:aD true de bw lP :=
  ao (al i0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cq:Cf de bw lO lP 102 22 42 nQ:=ab iY mm (I _ _) (by decide +kernel)
def i3:bR:=K 127 0x7cb4cb252f726393279319386bb18aa4 128 585 [0x6f52b175ea120b094a1c06ce55d59f059982238181b34254784d562a4e64b14182813e5aa4a9088e27579895900c96a5c9696180fb74e8c5]
def mn:bR:=K 205 0x1f633e361b2724b493742d711df05c529c7be4c9c939279262c8 128 585 [0x35dbd22685af3a4caa1c971f2ea33a5ca890e126c465412296982006103904e3000e7418f498b363c66809cb26ce028a557d1985a3f33c026d4b52d8f0d7ad529d298c511f2f96f5da13d2e0b7624415966aa438dc4335701f89]
def gL:=F Wd 84 ((U 128 73 [0x192f4a5ea384a5cad47094b84]).take 14)
def nS:=(B gL)
def gM:=F Wd 84 (Y i3 100 128 [0x1bca9e63bfa749a7e63caf7f4f59df58ce87f9d6789780a2c1ec3f9d6787])
def nU:=(B gM)
def gN:=F Wd 84 (Y i3 100 128 [0x1aa41a53fbddf01ef77fb9bdcc795ec547e9e63b98fd24707362a3f3271d1fc90cd3ee63fba3be1dfe53bdfcc9eb3befe7512f9664f48efbf9d0e0b0cb9d6787,0x1aa5e6fe3ecdc1b9b21])
def nV:=(B gN)
def gO:=F Wd 84 (Y i3 100 128 [0xc2bddf9d0d1c2f1c25f77e7504f945d172f974e8d2f974eb3a3beefceb52f9420f77a2ff7945e66f2c528b9d0e222f1c745d048e5ba47877dc3f4a97ca2e939,0x7f3491ca2ef2c528b9938e5177945e48669f77e75e97cbae74dcbe2385de23ac30cae8ae1f9de516196e64f59df74570fce9d2f945de8bfd44beefcead2f9412,0x6e6cc554806ed2f21a0a6fe3945e647282cdde51c49421dc3f923b87d3239d9b83294ddea38376906ee21bbc86e8ae0c7f7bbfca63bbf38c8ee])
def nW:=(B gO)
def gP:=F Wd 84 (Y i3 100 128 [0x4592bca2e15e5d73a1cb85e384bee17fbca2e15e5d73a827cb85d1a5f2a3832eac865de6ef2e9d23bee17fad4be58a5445d43be5c2eb397cb85d2a5f70f375b2,0xddee17fbcbae7191cb85de5d7349a7c470bcb871bc77cb85de5d73af4be5c2ef2e8a5c2e759df2e177b85fe9d2f970bbdc2ff5697cb85d572fa8e177b85fef2e,0x6c751d15da40370e21902b879bf8e5c38d921cb85dee17fe439510194710ca3cdde504a10e5c2f2472e16991ca8e0ca8e0197710cbbcdde0e6e0c32b87e63970,0x1975645e5c0b3797081ef2829])
def nX:=(B gP)
def gQ:=F Wd 84 (Y i3 100 128 [0x65470bcb871bcb879b1c32b85fc72e1648728b84397065c2e74f970bc77cb85d04be5c2ea09f2e0cb85d23bee175b2])
def nY:=(B gQ)
def lQ:=F Wd 84 ((U 128 73 [0x28cf9915ca5]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem nP:Lo de bw 10:=by
  have f3:=S cq (nx:=B []) (nl:=0) (Z bw 2) rfl rfl
  have q3:L bw 3 gL:=(f3 gL (U 2 512 []) (by decide +kernel))
  have e3:3 = gL.length:=by decide +kernel
  have f4:=S cq (nx:=nS) q3 e3 rfl
  have q4:L bw 4 gM:=(f4 gM (U 128 73 [0x341bd19f467cf9b366]) (by decide +kernel))
  have e4:9 = gM.length:=by decide +kernel
  have f5:=S cq (nx:=nU) q4 e4 rfl
  have q5:L bw 5 gN:=(f5 gN (U 128 73 [0x355cccdbb366ddeed5b0d9bddaf6d1366cd9ba26e89bdae1c2e5ab96ae5ae176bd8f3339686f4ec686df2d5da5ebcd4edebc7939de67af253b7af1e4e77a3367,0xdb336d5a9b66e1c35]) (by decide +kernel))
  have e5:24 = gN.length:=by decide +kernel
  have f6:=S cq (nx:=nV) q5 e5 rfl
  have q6:L bw 6 gO:=(f6 gO (Y mn 102 128 [0x12c16153edc4cc8a7443a33d6fc88a8d1a398a39846a28d45191a8af4575e8d15d191a645ec7b07273332582c7b13293266215aee23399084ce689995e6575e68,0x1dfbd3bacef85bddf700774a5dda68b1fae17c9da520c83bd7ca407debe4be4ed233c821e49edbe52fef94a83a26745249fb1262dcce66894e8a94c8a7cd45894,0x10a0502814084210a077840f296f5f29337b24c9324c906529325be5be5468d1a28d451919191a8d15e8ab451a8d16b844dd4483e4043e69d910f33a249125a9c,0xe43d9b2d06d3eba88c1b4ebe4be5c5ebf8bd7af5fc9b89497f17f17af0f17857ff7afdef6e2f5fc0a20721ec6927322de666755249a498b7339908693f110214,0x1cf5f6e57356dafb77376d7dbed26325caa53efe68c6eca5e15e11818fb6eadd83fcf07f9c21e3431ae8ce799c60625ce497afe7f7fcfbdedc83843c29d82881,0xb66cda85d7a286cdb8d72a6cdb4d366cd9b69e0da78370ad35a78350d975db366d42ebd146fa2b62ada7e71296f5f29337b24c9324c906529325be5be4bc23c,0x877efb55fbe5293da5bff2df2b5de10c82bc2bc36c04ce190421debe520842f60eff87784215e1e3043ceb43c6099c320f0210eef2764e1085ec1e7c3bc3436,0x15fdeb8799f9ceb4ce39ced5c67010eeae752948320d38e6f7b739fe6fe739ca70edd28324084217b647269497c92325f2d5491948f33ca5296ca5f2ed520f8a,0xaf4f748799d13d53b20433391cde9bf889cc85e15e1ea13384219064108421084219077af0efde19482140f182670865c0842108421647743cde1e4ec9c21e2f,0x2bd11d911db7d05343aaa6ea241f20cc33a193316e67f291b79a46cd9b00366da78ec94b4549227c8cf294a5294b6d2f907e506411bf7daafdf2dfbe5295aef4,0xfbae27dae7113d52738942647113ed32289e691b366d42366c892acf333334160b098]) (by decide +kernel))
  have e6:57 = gO.length:=by decide +kernel
  have f7:=S cq (nx:=nW) q6 e6 rfl
  have q7:L bw 7 gP:=(f7 gP (Y mn 102 256 [0xf727072727775f5f2bc2e95d7995ce59e8e65799995f96abf0e656553990b56565e659aa89e09e33544256ed7b5ef6e8b7b8bbbbbbbbbbbddb56655976acab6c,0x1108dce2dc50dc88905c88a45c89d141af46f437d2251354db532cd547222150667b99d0668688726732732213556e23108d7358d7993eee4ebbbbbe5d7c4fb95,0x7bad85942c2c2c2c376ec2c26665c292773763b3339316e67b9ee6ec6c634396a93338e0467f1199d141b4d1a4b8434dd218e5c4cb751cef258968a496ca6ba3,0x526c2c2c2c2eeeeeeeeeec02c02c2c2eeec2eeee6c2c2c2c2eeeeeeeec02c02c2c2ec2efb818088c621400a9cce71ae0e2f17918c48f1c03c47294a5ef11e3c7,0xca514b113e2252eddeeef02211e585805ddd85df5b9575801aaa9d858585876dddf5f72a212b332133c9eb32d152912cddc4ccdcdcccef2d7793c3b8909b0b99,0x537512ee6e9d910f6322224bd6a5eda21a21f04245d75ed7bdddddd5d7d2eecd144ddaebeddec3d50529e7968e10e43f135d29377575c0175c03760f1e58c9ee,0x194ccabcaf484703b19dcc964b2593372b2cc992c964d1075aa21acfbaa0a804fb801f59c0e00710b7000005c16055503870150ab8577b4b476dd4474a4d44d,0xa4ee6ec7c67d262dccf73dcdd8d8c6872d5267b6667c7a6662311bbd30c0ec36187133737332ef5321c4c979c01eee66a579a266ee6893e79243cb25932976a,0x349f88896969696677b61b9ac296821581b0cf8fa4e666441dc06a9b0d878f19aa7d2766231181b4d1fdc199f1f49cccc884eb4023303e3c4cd730393999976a,0xefbf39ce71f29eeb9b9ee7cdf7e737df7df733df9bf2d12f7bbe6fbeff16e28e39b9f77275ddddf527e69f72bdc9c1c9c9ddd7d7caf0b92eec36f141bb3b3b4,0x461f6a227c4460636ef521239f08fce11363907ee7fa71aee83fcf1145ed48e08e6c1efb9f37df9cdf7e739ce6fbe9eeaabb999d1cde8e00edeed556616e2595,0x1fb7d923923860637777777774d554fba2aa87ea59658628ded0048edbb056617ce259583ec1568c6ec0540d6eeeefdbec91c91c3031ae35bb07f9e58c9ee89a,0x1dc27e6fb84e216ea84eab0d867c7d2733322dfb98606c361ef19aa7d26a988c46c964ca616a53333d3d2837007633b992c964b2676e5659932592c9d83ad18,0x2aab6b468daa3235ad1467392746b55d1ad7308d6b6a4e28abb3ab466a2afd7a2baa49d5270ae615e2a8cad1a20aaa001b806ebeeb6eaaa13efba61e74c04e98,0x1de5b959b85d77174cbbbe67724771bafa799dbdc6e88f3955f776ef771b1dcff047b1c68d173aaab9e8d16aa5dcebd175aa2aecead1a398cc51cc127cc2f4767,0x6ccececf73dced83631d9f5b33316e6671c18be62395c654aeefba7afa7a12b923ad8e88f75beee76131ddc6c773fc11ee672471baeeeef8f95edea396eeebed,0x42e149254919417fa0e84f0bb077429306223a83fc8ddf1fc87676ffc3f4fa7c29e3ffc840f8fff203dc7d67777c7dbf0751cb7775f0b7e5b85370baec371941,0x7ff4631118c476a9204204211246a4146231188cbb42848124932a155819905664623189ff1bd37b1118c76dd3dd29343a921413d0f09e8785ee9350f476478a,0x164a76164c08e4bf2feffeffcbfbd7eff1cdfcdfc978dffdf2dfe39fdec3f74f7cadd8da3cf3cf80add8ba3cf3cf70a088fa8cafff77c7fffffffe3ffffffe3ff,0x6799dbdc6e88f5dc8532eef9cabafafb99dc1cbf77763ddd7dbbdc08f776c8219ac93a91f23d87b0f94a75ebcfdd92f92f9725c942d4821810c8ca940d317b0f,0x329b9b99990882ad9e95ae94de5aef278119b55b86ba2c844f17910d783adcf97eb5c453dd7923baf447a572352bbbeebd7d7ddcaf7774dddd7cec263b811eee,0x255a1ea886ae0480ded00dd8fa25a0eacd1c4ab25933736732d47332509993995957ae42592c9672b33bd2671c0e2544accca44cb252332d952913e62332993a,0x3315abafbabafbbbbbbbabaebae7aebeaeb9eb9ebadabeeaff5d7ac6d63575fc6feb1fac7eb1b58dac2f58fafd4a909052a6cbd26eeee943434d554f42fa8596,0x19966a9a0f95e6575f96abf278bcddcdcd8716bddddddcc55ddddddd01c5d95d84c5f087bb5eed7b9ba2f6eeeeef6eeeeed7bba0fbb2eedf087b5d75d777a5d7,0x1a0cd658cf8c3a4c42b5dc46b18a6311ccccc6d2499ee69133493dcde6922667b18cecd0d9ea4ccc42b5dc46671c18be6239995e668995e6d7b9995ee6e6657,0x4ceccccf4ccecc5b98846676c89df0d8ce0e30ec63ddef7c6b4be35b1aeeeec372141bbbbbb9cab3e1db3745c15f2764f315dd779307ba44cd24e6664cf737aa,0x1303333c4ccd73309310ad77118846669ba4f521ec6449da76449ca33e7352d2e2138892549ce2712eececf8991c120b889b9ee7d4d8c767761b91a0d9f53b3b3,0x800251422e014140284eb4513748d801b362804a5168295b43d50945091e27008689ca0113d1139688f13b689f7336ea3489e6c633b43367a393b3999993a493,0x376161777db77d777777777d76002544a99b3760001aaaf1983019ca873372ccd032c2d8002544af71f1f6fce754772cb777759dddf75df0b7e10b8280404040,0x1355530b0b0bb0]) (by decide +kernel))
  have e7:63 = gP.length:=by decide +kernel
  have f8:=S cq (nx:=nX) q7 e7 rfl
  have q8:L bw 8 gQ:=(f8 gQ (Y mn 102 256 [0x10c6ca05b5816b286edfcb6b5cc135ac187dd3faeeb3575c3e1cfdddddfe1f7ffdff5dffff36cde3f361e6fcdd66fcdb37e226d9b0f361e6eb3759bf11f9a69a6,0x18e50ea08852a1400a50eb650eb650dbd06dab2816ca05bbebd6fe9617b652dfca5dbdb6ca2fed23c748f1c03c47294a58f6502847b8f771fadcc13594292af1,0x94a5580f58a52863884a5174374a0b63304c55837aeb7d17a94f2ee9fbfebbffeeeeefcbbffc7eb1fff8fbbe3f1ca5fc7ddff52f52b756e94a5297ed95f8e5,0x25358531cc258c3a82214a8500287542826250c40a0502814a9d7aeb9d26806e94bae545d28038d15318e91f10086c4b8971280631f1dc7aa4c1321400c50a1a,0x265630a65002cc54980a600000c061f59978a390977a92965da8b250975a6188471c40274a8e2288a201305228fd4a7474189e20532b163598539a6093a9d3d9,0xc3630b50cb1aac6ab62b1aba56cfb3c2543638c31aacb1aef8d9f7c78d86c71f1ba6ab2de0ae37c78df1e2875b675bffc565965a875a875a875b563eac079a3,0xfff7b7b7f2dfffbcd945fd976e0e99374cc8aae81a7fac7b1d87ae3cf5b9629fdbbc52dc7633ff8fbbe3f1ca5fffbe5f97fd1eeff3750fe16ffff3475ba1b1,0x7ff82a080888a80add86a3cf3cffb657ffffffffddf1fffffffeefffe3fffff58c91a2b1879774f75a6047043242b9c68bbdbb1f5c794fe3ca7f7efecb8ba8ca,0x4b396797a72add96adfff7fffeeecad6efffbff9e79e79fba79e79e7fcffffffffffbbe3fffffffddffffffe846c951e79e79fba7ff7ffd8da8eafff77777ffd,0x4fddddddddc71c771ddddd95a3f77777777766d9b66ab7777756d5b4fddd2eeec3d6e38e3fc7f8ee3b8e3e37f8ff1fe3fc7f8ee3b8cdab6336ad8e967d98a76a,0x279e7eeeeefffbffff7ffd8da8baffdf6b76668f3cf3dee9aea7ea26bf11ffff77c7ffffffffffffbbfff8fffffc771d3cf3cfdc71d77a1702e26eb71c74f3cf,0xe1e7fffcfd263aa32bffdd37eadf13c779aa33f8b1adc3cdf290a6548aa39a69f9fc5f17cfe2dc5e382e0b824170522e4c743f8585ffcc258cfdd3dceb76728f,0xf6f3855edc3d74763310362010d8c7c4b8f0074dcb04c0b747bbc74e237dde828cf33f87f0f3c3efb9ef1471091093d469ba4ed261d0fd3889bf336ccef3b3f,0x3372c2984b70ac4ec030218ac6018a000606479910e2863d89400c1c006e7aa09ba60a2ae29400c0b72c006ec71eb66a65ce54ed585ed818b72d5c6e6dabb8fa,0x77dde729cdd315139393938a53ebbe3d8ef455dd7aadcb15e7e9a6e3eb373d477bdcdd5bce5b97ab63baddc8576f75bdb8aae3108de716e284a79c4513cfc82e,0xa4314da290a9454698745ce2266828e779dd367a9d99aa3973e1e6629796fa4992a91a3108dce273ee285a8673e331ac2984b18b112e24162291626c619b1865,0xe2736f363be389cd36e6e75d7739afbeebac6d54d34e75cf73acbb9cde68d2210d37]) (by decide +kernel))
  have e8:15 = gQ.length:=by decide +kernel
  have f9:=S cq (nx:=nY) q8 e8 rfl
  have q9:L bw 9 lQ:=(f9 lQ (U 128 73 [0x3100c74223088c223088cd502073d260c72184488c1b9a00de1c46981bbc68c22377111ba338ddbb068c1a3060d183758c1a4468c1a3068c1a3468d]) (by decide +kernel))
  exact ah iY q9 (by decide +kernel)

def raw:Nat:=3327821478974111744
def wit:Circuit:=⟨[⟨.and,[5,1]⟩,⟨.and,[2,1]⟩,⟨.or,[7,6]⟩,⟨.or,[6,0]⟩,⟨.not,[7]⟩,⟨.and,[8,3]⟩,⟨.and,[9,4]⟩,⟨.and,[12,5]⟩,⟨.not,[13]⟩,⟨.and,[14,11]⟩,⟨.and,[12,10]⟩,⟨.or,[16,15]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (kh raw) 12 :=
  ⟨wit,legal,by decide,fR legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (kh raw) t):12 ≤ t:=by
  by_contra! hlt
  exact ds (T:=raw) (Tp:=bw) (V:=12) (p0:=17) (p1:=23) (p2:=31) (p3:=63)
    (by decide +kernel) (by decide +kernel) iY nP h hlt
end PEqualNP.Outside.V_meta_128870__k12

theorem PEqualNP.Outside.V_meta_128870__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327821478974111744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3327821478974111744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128870__k12.upper, PEqualNP.Outside.V_meta_128870__k12.lower⟩
