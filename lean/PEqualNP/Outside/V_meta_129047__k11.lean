import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129047__k11
open PEqualNP.CircuitLowerBounds
abbrev aC:=BitVec 64
abbrev aN:=Fin 64
def zero:aC:=0
def dd:aC:=BitVec.allOnes 64
def eT (a:aC):aC := ~~~a
def bw (d:Nat) (a b:aC):aC :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aB (a:aC):Prop:=a ≠ zero ∧ a ≠ dd
def aD (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dh (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aE {u d} (h:aD u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eA {u d} (h:aD u d) (a b:aC):bw d a b = bw (dh d) b a:=by
  rcases aE h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bw,dh,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fI {u d} (h:aD u d):aD u (dh d) ∧ dh (dh d) = d:=by
  rcases aE h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aq:aC):Nat → Finset aC → Prop
  | 0,S=>S = {aq} ∧ aB aq
  | k + 1,S => ∃ (U:Finset aC) (a b:aC) (d:Nat),aD u d ∧ S = insert a (insert b U) ∧
      aB a ∧ aB b ∧ a ≠ b ∧
      bw d a b ∉ insert a (insert b U) ∧ Live u aq k (insert (bw d a b) U)
theorem Live.stop {u} {aq:aC} (hp:aB aq):Live u aq 0 {aq}:=⟨rfl,hp⟩
theorem Live.binary {u} {aq:aC} {k:Nat} {U:Finset aC} {a b:aC} {d:Nat} (hd:aD u d)
    (ha:aB a) (hb:aB b) (hab:a ≠ b)
    (hfresh:bw d a b ∉ insert a (insert b U)) (tail:Live u aq k (insert (bw d a b) U)) :
    Live u aq (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aq:aC} {ba : ∀ (k:Nat) (S:Finset aC),Live u aq k S → Prop}
    (stop : ∀ (hp:aB aq),ba 0 {aq} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aC} {a b:aC} {d:Nat} (hd:aD u d)
      (ha:aB a) (hb:aB b) (hab:a ≠ b)
      (hfresh:bw d a b ∉ insert a (insert b U)) (tail:Live u aq k (insert (bw d a b) U)),
      ba k (insert (bw d a b) U) tail →
      ba (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aC} (h:Live u aq k S):ba k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dq {u aq k S} (h:Live u aq k S) : ∀ a ∈ S,aB a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fN {u aq k S} (h:Live u aq k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bw d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aN) (a:aC):Bool:=a.getLsbD i.val
private lemma aV (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bj (i):bit i dd = true:=by simp only [bit,dd,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cl (i) (a:aC):bit i (eT a) = !(bit i a):=by simp only [bit,eT,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bU (i d) (a b:aC):bit i (bw d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bw
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aT {a b:aC} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cp (u:Bool) (a:aC):aC:=if u && bit 0 a then eT a else a
theorem fS (a:aC):cp false a = a:=rfl
theorem gT (a:aC):bit 0 (cp true a) = false:=by
  cases h:bit 0 a <;> simp only [cp,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cl,Bool.not_true]
theorem fi {u} {a:aC} (h:bit 0 a = false):cp u a = a:=by simp only [cp,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem go (a:aC):eT (eT a) = a:=by simp only [eT,BitVec.not_not]
theorem fy (a:aC):cp true (eT a) = cp true a:=by
  cases h:bit 0 a <;> simp only [cp,cl,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,go]
theorem fk {a:aC} (h:aB (eT a)):aB a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fm {u} {a:aC} (h:aB (cp u a)):aB a:=by
  unfold cp at h
  split at h
  · exact fk h
  · exact h
def bR (d:Bool) (a b:aC):=if d then a ||| b else a &&& b
theorem bO (i) (d:Bool) (a b:aC):bit i (bR d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bR,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bR,bit,ite_true,BitVec.getLsbD_or]]
theorem fT (d:Bool) (a b:aC) :
    ∃ e,e < 4 ∧ cp true (bR d a b) = bw e (cp true a) (cp true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aT
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cp,bO,ha,hb,bU,cl,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aC) (g:Gate):aC :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bR false) dd
  | .or=>xs.foldr (bR true) zero
  | .not=>eT (xs.headD zero)
  | _=>zero
def bL:List Gate → List aC → List aC
  | [],w=>w
  | g :: gs,w=>bL gs (w ++ [gv w g])
def aM (w:List aC) (v:aC):Prop:=v ∈ w ∨ ¬aB v
def cH (u:Bool) (w:List aC) (v:aC):Prop:=aM w (cp u v)
private lemma eB (a:aC) :
    bw 0 a dd = a ∧ bw 1 a zero = a ∧
    bw 0 a zero = zero ∧ bw 1 a dd = dd ∧
    bw 0 a a = a ∧ bw 1 a a = a ∧ bw 2 a a = zero ∧ bw 3 a a = zero ∧ bw 2 a zero = a ∧
    bw 3 zero a = a ∧ bw 2 zero a = zero ∧ bw 3 a zero = zero ∧ bw 0 zero a = zero ∧ bw 1 zero a = a ∧
    bw 0 dd a = a ∧ bw 1 dd a = dd:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aT <;> intro i <;>
    simp only [bU,aV,bj,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gn:eT zero = dd ∧ eT dd = zero:=by decide
private lemma cM {w:List aC} {a:aC} (h:aM w a) :
    a = zero ∨ a = dd ∨ a ∈ w ∧ aB a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dd
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cG (u:Bool) (w:List aC) (z:aC):Prop :=
  ∃ d a b,aD u d ∧ a ∈ w ∧ b ∈ w ∧ aB a ∧ aB b ∧ a ≠ b ∧ z = bw d a b
private lemma ft {u w a b} (d:Nat) (hd:aD u d) (ha:aM w a) (hb:aM w b)
    (no:u = true → a ≠ dd ∧ b ≠ dd) :
    aM w (bw d a b) ∨ cG u w (bw d a b):=by
  have rz:aM w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aM w dd:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eB a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eB b
  by_cases he:a = b
  · subst b
    left
    rcases aE hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cM ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aE hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aE hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cM hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aE hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aE hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem ds (a:aC):cp true a ≠ dd:=by
  intro h
  have:=gT a
  rw [h,bj] at this
  exact Bool.noConfusion this
theorem d4 {u w a b} (d:Bool) (ha:cH u w a) (hb:cH u w b) :
    cH u w (bR d a b) ∨ cG u w (cp u (bR d a b)):=by
  cases u
  · have e:bR d a b = bw (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=ft (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cH
    simp only [fS] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=fT d a b
    unfold cH
    rw [eq]
    exact ft e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨ds a,ds b⟩)
theorem bS {u w} {v:aC} (h:v = zero ∨ v = dd):cH u w v:=by
  refine Or.inr fun hp => ?_
  have:=fm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cY {u} (w:List aC) (i:Nat):cH u (w.map (cp u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bS (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gr {w a} (h:cH true w a):cH true w (eT a):=by
  unfold cH
  rwa [fy]
def aP (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gb (u:Bool) (w:List aC) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aP g = false) :
    cH u (w.map (cp u)) (gv w g) ∨ (aP g = false ∧ cG u (w.map (cp u)) (cp u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cH u (w.map (cp u)) ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dd)) ∨
      cG u (w.map (cp u)) (cp u ((l.map (fun i=>w.getD i zero)).foldr (bR d) (if d then zero else dd))):=by
    have unit (v:aC):bR d v (if d then zero else dd) = v:=by
      apply aT
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bO,bj,Bool.and_true];simp only [ite_true,bO,aV,Bool.or_false]]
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
          exact d4 d (cY w i) (cY w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bS (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gn]))
    | cons i l=>exact gr (cY w i)
private lemma d5 {u aq} {w:List aC} {z:aC} {k S c} (h:Live u aq k S)
    (hz:aM w z ∨ (c = 1 ∧ cG u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aq k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dq h z hm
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
private lemma gx {u aq} (gs:List Gate) (w:List aC)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aP g = false)
    (hp:aB aq) (hout:aq ∈ (bL gs w).map (cp u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aP g) ∧ Live u aq k S ∧ ∀ a ∈ S,a ∈ w.map (cp u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aq},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gb u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aM (w.map (cp u)) (cp u (gv w g)) ∨
        ((if aP g then 0 else 1) = 1 ∧ cG u (w.map (cp u)) (cp u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=d5 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aP g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma fZ (i) (w:List aC) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aV _).symm
  | some a=>rfl
private lemma gX (i) (g:Gate) (w:List aC)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,fZ]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bj _
    | cons a l ih =>
      change bit i (bR false _ _) = (_ && _)
      rw [bO];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aV _
    | cons a l ih =>
      change bit i (bR true _ _) = (_ || _)
      rw [bO];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (eT zero) = !false
      rw [cl,aV]
    | cons a l=>exact cl _ _
private lemma eh (gs:List Gate) (i) (w:List aC)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bL gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bL gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,gX i g w (hg g (List.mem_cons_self ..))]
abbrev an (R:Type):=R → Bool
def ez {R} (a:an R):an R:=fun r => !(a r)
def az {R} (isOr:Bool) (a b:an R):an R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dg {R} (d:Nat) (a b:an R):an R :=
  if d = 0 then az false a b else if d = 1 then az true a b else
    if d = 2 then az false a (ez b) else az false (ez a) b
def af {R} (a:an R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bK {R} (a:an R):Nat:=by
  classical exact if af a then 1 else 0
noncomputable def dz {R} (xs:List (an R)):Nat:=(xs.map bK).sum
def D {R} (u:Bool) (gW:List (an R)) (v:an R):Prop :=
  v ∈ gW ∨ af v ∨ (u = true ∧ ez v ∈ gW)
def dQ {R} (u:Bool) (gW xs:List (an R)) := ∀ a ∈ xs,D u gW a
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
def aA {α:Type} (j6:Bool) (x:α) (xs:List α):=if j6 then x :: xs else xs
def Run {R} (u:Bool) (bt:an R):Nat → List (an R) → Prop
  | 0,zs=>List.Perm [bt] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:an R) (ad:List (an R)),aD u op ∧ (a :: b :: ad).Perm zs ∧
      Run u bt s (dg op a b :: aA ka a (aA kb b ad))
theorem Run.stop {R u} {bt:an R}:Run u bt 0 [bt]:=List.Perm.refl _
theorem Run.perm {R u} {bt:an R} {s:Nat} {xs zs:List (an R)} (p:xs.Perm zs)
    (h:Run u bt s xs):Run u bt s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ad,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ad,hd,q.trans p,h⟩
theorem Run.two {R u} {bt:an R} {s:Nat} {a b:an R} {ad:List (an R)} (op:Nat) (hd:aD u op) (ka kb:Bool)
    (h:Run u bt s (dg op a b :: aA ka a (aA kb b ad))):Run u bt (s + 1) (a :: b :: ad) :=
  ⟨op,ka,kb,a,b,ad,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bt:an R} {ba : ∀ s ws,Run u bt s ws → Prop}
    (stop:ba 0 [bt] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bt s xs),ba s xs h → ba s zs (Run.perm p h))
    (two : ∀ {s a b ad} (op:Nat) (hd:aD u op) (ka kb:Bool) (h:Run u bt s (dg op a b :: aA ka a (aA kb b ad))),
      ba s _ h → ba (s + 1) (a :: b :: ad) (Run.two op hd ka kb h))
    {s ws} (h:Run u bt s ws):ba s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ad,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ch {R} (a:an R) (xs):dz (a :: xs) = bK a + dz xs:=by simp only [dz,List.map_cons,List.sum_cons]
theorem d1 {R} (a:an R) (xs) (k:Bool):dz xs ≤ dz (aA k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bM {R} {a:an R} (h:af a):af (ez a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cf {R} (a:an R):ez (ez a) = a:=by funext r;simp only [ez,Bool.not_not]
theorem eC {R} (a:an R):bK (ez a) = bK a:=by
  have:af (ez a) ↔ af a:=⟨fun h=>cf a ▸ bM h,bM⟩
  by_cases h:af a
  · simp only [bK,h,this.mpr h,ite_true]
  · simp only [bK,h,show ¬af (ez a) from fun x=>h (this.mp x),ite_false]
theorem bv {R u} {O:List (an R)} {a} (hu:u = true) (h:D u O a):D u O (ez a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cf a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bM h))
  · exact Or.inl h
theorem dV {R} {a b:an R} (op) (h:af a) (g:af b):af (az op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dW {R u} (op) {a b:an R} {O}
    (h:af a ∨ af b) (ha:D u O a) (hb:D u O b):D u O (az op a b):=by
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
theorem bh {R u} {O v} (w:an R) (h:D u O v):D u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem eV {R u} (ac:List (an R)) {p O a b} (op) (hp:Reach u ac p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q al,Reach u ac q al ∧ D u al (az op a b) ∧
      (∀ v,D u O v → D u al v) ∧ q + bK a + bK b ≤ p + 1 + bK (az op a b):=by
  classical
  by_cases c:af a ∨ af b
  · refine ⟨p,O,hp,dW op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:af a <;> by_cases cb:af b
    · simp only [bK,ca,cb,dV op ca cb,ite_true];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · simp only [bK,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬af a:=fun h=>c (Or.inl h)
    have cb : ¬af b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bh _ h,?_⟩
    simp only [bK,ca,cb,ite_false];omega
theorem dG {R u} {O:List (an R)} {d a b} (hd:aD u d) (ha:D u O a) (hb:D u O b) :
    ∃ op x y,dg d a b = az op x y ∧ D u O x ∧ D u O y ∧ bK x = bK a ∧ bK y = bK b:=by
  rcases aE hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,ez b,rfl,ha,bv hu hb,rfl,eC b⟩
  · exact ⟨false,ez a,b,rfl,bv hu ha,hb,eC a,rfl⟩
theorem eD {R u} (ac:List (an R)) {p O a b} (d) (hd:aD u d) (hp:Reach u ac p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q al,Reach u ac q al ∧ D u al (dg d a b) ∧
      (∀ v,D u O v → D u al v) ∧ q + bK a + bK b ≤ p + 1 + bK (dg d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dG hd ha hb
  rw [e,← cx,← cy]
  exact eV ac op hp hx hy
theorem c7 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aA k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dn {R u} {bt:an R} (nc : ¬af bt) {s ws}
    (h:Run u bt s ws) (ac:List (an R)) {p O}
    (hp:Reach u ac p O) (hs:dQ u O ws) :
    ∃ q al,Reach u ac q al ∧ D u al bt ∧ q + dz ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dz,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bK,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gc:dQ u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gc
    exact ⟨q,W,hW,hv,by simpa only [dz,← (eq.map bK).sum_eq] using hl⟩
  | @two s a b ad op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eD ac op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dQ u T (dg op a b :: aA ka a (aA kb b ad)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c7 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c7 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dx:=d1 a (aA kb b ad) ka
    have hlen' := d1 b ad kb
    rw [ch] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ch,ch]
    omega
def ab (a:aC):an aN:=fun r=>bit r a
def bJ (f:an aN):aC:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bf (f:an aN) (r:aN):bit r (bJ f) = f r:=by
  simp only [bit,bJ,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ce (v:aC):bJ (ab v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bf (ab v) ⟨j,hj⟩
theorem dX (f:an aN):ab (bJ f) = f:=by funext r;exact bf f r
theorem gU (a:aC):ab (eT a) = ez (ab a):=by funext r;exact cl _ _
theorem fA (d:Nat) (a b:aC):ab (bw d a b) = dg d (ab a) (ab b):=by
  funext r;simp only [ab,bU,dg];split_ifs <;> rfl
theorem eH {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aA d a l).map f = aA d (f a) (l.map f):=by cases d <;> rfl
theorem cD {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aA k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cZ (k:Bool) (a:aC) (l:List aC) :
    (aA k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bV (a b:aC) (U:Finset aC) :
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
theorem eF {u} {T:aC} {k S} (h:Live u T k S) (v:List aC)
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
    have bm:=cD kb b ad hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aA];rw [h];exact ar
      · dsimp only [mid,aA];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cD ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aA ka a (aA kb b ad)).toFinset = U
      rw [cZ,cZ,er]
      exact bV a b U
    have hf:bw d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bw d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bw d a b :: aA ka a (aA kb b ad)).map ab) at progress
    rw [List.map_cons,eH,eH,fA] at progress
    have perm:(a :: b :: ad).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem fV (f:an aN):bJ (ez f) = eT (bJ f):=by
  rw [← ce (eT (bJ f)),gU,dX]
theorem eQ (d:Bool) (f g:an aN):bJ (az d f g) = bR d (bJ f) (bJ g):=by
  apply aT;intro r;rw [bf,bO,bf,bf];cases d <;> rfl
theorem bZ {u} {O:List (an aN)} {a} (h:D u O a) :
    cH u ((O.map bJ).map (cp u)) (bJ a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bS
    cases b
    · exact Or.inl (aT fun i=>(bf _ i).trans (aV i).symm)
    · exact Or.inr (aT fun i=>(bf _ i).trans (bj i).symm)
  · have:=fV a
    refine Or.inl ?_
    rw [← fy,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dO {u} {ac:List (an aN)} {p O}
    (h:Reach u ac p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bJ).map (cp u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ac.map bJ).map (cp u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eQ] at sub
    have rep:=d4 d (bZ ha) (bZ hb)
    obtain ⟨k',S',hk,run',sub'⟩:=d5 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aS (a:aC):Bool := !(bit 0 a)
theorem fx {u} {w:List aC} (h:w.all aS = true):w.map (cp u) = w:=by
  have e:w.map (cp u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fi (by have hw:=List.all_eq_true.mp h a ha;simp only [aS,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fn {u} {ac:List aC} {p O T} (hp:aB T) (nT:aS T = true) (nR:ac.all aS = true)
    (h:Reach u (ac.map ab) p O) (hit:D u O (ab T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ac:=by
  have hm:=bZ hit
  rw [ce] at hm
  unfold cH at hm
  rw [fi (by simp only [aS,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dO h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ac.map ab).map bJ = ac:=by simp only [List.map_map,Function.comp_def,ce,List.map_id']
  rw [e,fx nR] at hs
  exact hs
theorem bH {u T k S} (h:Live u T k S) {r s:aN}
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
theorem db {u T k S} (h:Live u T k S) (ac:List aC) (a:aC)
    (sub : ∀ v ∈ S,v ∈ ac) (r s:aN) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ac,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bH h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cJ {u T k S} (h:Live u T k S) (none:u = false) {r s:aN}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bU] at hp hn
      subst none
      rcases aE hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def g4 (u:Bool) (ac:List aC) (T:aC) (L:Nat):Prop :=
  ∀ p O,Reach u (ac.map ab) p O → D u O (ab T) → L ≤ p
def ae (u:Bool) (T:aC) (cap:Nat) (S:Finset aC):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def de (T:aC) (ac:List aC) (a:aC):Prop :=
  ∃ r s:aN,bit r T ≠ bit s T ∧ ∀ v ∈ ac,v ≠ a → bit r v = bit s v
theorem di {u ac T L} (hp:aB T) (nT:aS T = true) (nR:ac.all aS = true)
    (essential : ∀ a ∈ ac,de T ac a)
    (noRun:ae u T L ac.toFinset):g4 u ac T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fn hp nT nR h ha
  have he:ac.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact db run ac a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bQ {v:aC} (hv:aB v) : ¬af (ab v):=by
  rintro ⟨b,h⟩
  have hr:cH false [] v:=by
    apply bS
    cases b
    · exact Or.inl (aT fun i=>(congrFun h i).trans (aV i).symm)
    · exact Or.inr (aT fun i=>(congrFun h i).trans (bj i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aC:=BitVec.ofNat 64 a
def bx:Nat:=18446744073709551615
def ew (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fs (w p:Nat):ew w p = w.testBit p:=by
  unfold ew
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def ex (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem ao (r:aN) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem au (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bz (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cw (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem gS {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bY (w p:Nat):ex w (Nat.pow 2 p) = w.testBit p:=by
  unfold ex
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
    rw [gS hnz];rfl
theorem fX (o a b:Nat):W (nb o a b) = bw o (W a) (W b):=by
  apply aT;intro r;rw [bU,ao,ao,ao]
  by_cases h0:o = 0
  · subst h0;exact au a b _
  by_cases h1:o = 1
  · subst h1;exact bz a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cw,au];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [gS h0,gS h1,gS h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cw,au];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem f0 (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aD u e ∧ ∀ a b,bw o a b = bw e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bw,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem hG:W bx = dd:=by
  apply aT;intro r;rw [ao,bj];revert r;decide +kernel
theorem g5 {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bc (R:List Nat):List aC:=R.map fun i=>W (xN i)
def fE (u:Bool) (R:List Nat) (T L:Nat):Prop:=g4 u (bc R) (W T) L
def bi (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bc R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev iv (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aS (W T) = true ∧ (bc R).Nodup ∧ (bc R).all aS = true ∧
  (∀ a ∈ bc R,de (W T) (bc R) a) ∧ aB (W T)
theorem bN {T R E} (h:bi T R E = true):iv T R:=by
  simp only [bi,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bc R,de (W T) (bc R) a:=by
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
      · intro hh;rw [hh,aV,aV] at hd;exact hd rfl
      · intro hh;rw [hh,bj,bj] at hd;exact hd rfl
theorem iz {u T R E K} (hB:bi T R E = true) (h:ae u (W T) K (bc R).toFinset) :
    fE u R T (K + 1):=by
  have b:=bN hB
  exact di b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem d9 : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aW (ws:List aC) (a b:aC) (d:Nat) (ka kb:Bool):List aC :=
  bw d a b :: aA ka a (aA kb b ((ws.erase a).erase b))
theorem dZ {l:List aC} (h:l.Nodup) (a:aC):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fH {u} {T:aC} {cap:Nat} {ws:List aC} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aD u d → ∀ ka kb,a ≠ b → bw d a b ∉ ws →
      aB (bw d a b) → (aW ws a b d ka kb).length ≤ cap →
      ae u T (cap - 1) (aW ws a b d ka kb).toFinset) :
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
    have hz:=dq tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ad:=(ws.erase a).erase b
    have er:ad.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ad = (ws.erase a).erase b by rfl,dZ (hn.erase _) b,dZ hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aA ka a (aA kb b ad)).toFinset = U:=by
      rw [cZ,cZ,er,he,her]
      exact bV a b U
    have rn:ad.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ad:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ad:=(hn.erase a).not_mem_erase
    have nk:=cD kb b ad rn br
    have ax:a ∉ aA kb b ad:=by cases hkb:kb;exact ar;simp only [aA,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aW ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cD ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aW ws a b d ka kb).toFinset = insert (bw d a b) U:=by
      change (bw d a b :: aA ka a (aA kb b ad)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fN tail
    have len:(aW ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def eo (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bB (ad:List Nat) (a b z:Nat) (ka kb:Bool):List aC:=W z :: aA ka (W a) (aA kb (W b) (ad.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aZ (ad:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ad else ad) else bif kb then b :: ad else ad)
theorem dI (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aZ ad a b z ka kb).map W).toFinset = (bB ad a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aZ,bB,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem eZ (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aZ ad a b z ka kb).length = (bB ad a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aZ,bB,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem e7 {ad:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aZ ad a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ad:=by
  cases ka <;> cases kb <;> simp only [aZ,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fM {ad:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bB ad a b z ka kb).Nodup) :
    ((aZ ad a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aZ ad a b z ka kb).map W).toFinset.card = (bB ad a b z ka kb).length:=by
    rw [dI,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,eZ]
def jB:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>jB xs n
theorem en : ∀ {l:List α} {n:Nat} {x:α},jB l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (en h)
def hH:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && hH (y :: l)
theorem fY {l:List Nat} (h:hH l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [hH,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [hH,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fF {l:List Nat} (h:hH l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=fY h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>g5 (h2 x hx) (h2 y hy) e⟩
def ck (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ae u (W T) k (s.map W).toFinset
theorem eU (u T k):ck u T k []:=fun _ h=>by cases h
theorem dU {u T k D1 D2} (h1:ck u T k D1) (h2:ck u T k D2):ck u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma bg {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dd) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bx || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bx || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact hG))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aQ {u R T E K W'} (hB:bi T R E = true) (hI:ck u T K W')
    (h:W'.contains (R.map xN) = true):fE u R T (K + 1):=by
  apply iz hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bc,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:an R):an S:=fun r=>a (rows r)
theorem dY {R S:Type} (rows:S → R) (k:Bool) (a:an R) (ws) :
    (aA k a ws).map (X rows) = aA k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cN {R S:Type} (rows:S → R) (d) (a b:an R) :
    X rows (dg d a b) = dg d (X rows a) (X rows b):=by unfold dg;split_ifs <;> rfl
theorem ep {R S:Type} {u} (rows:S → R) {bt s ws} (h:Run u bt s ws) :
    Run u (X rows bt) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dY,cN] at ih ⊢;exact Run.two op hd ka kb ih
theorem dB {R S:Type} {u} (rows:S → R) {bt s ws} (h:Run u bt s ws)
    (nc : ¬af (X rows bt)) {ac:List (an S)} {p O L}
    (hp:Reach u ac p O) (hs:dQ u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ac q bs → D u bs (X rows bt) → L ≤ q) :
    L + dz (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dn nc (ep rows h) ac hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aO:=Nat × Nat × List Nat × Bool
def cB (u:Bool) (R:List Nat) (T:Nat) (s:aO):Prop :=
  (∃ (f:aN → aN) (ac:List aC),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bc R,D u (ac.map ab) (X f (ab a))) ∧
    ¬af (X f (ab (W T))) ∧
    ∀ p O,Reach u (ac.map ab) p O → D u O (X f (ab (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def eO (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eO d l)
def e8 (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>e8 u (bif eo u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eE (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aN → aN) (v:Nat):an aN:=X f (ab (W v))
def PS (u:Bool) (f:aN → aN) (O:List (an aN)) (P:List Nat):Prop := ∀ v ∈ P,D u O (RF f v)
theorem cv (f:aN → aN) (v:Nat) (r:aN):RF f v r = v.testBit (f r).val:=ao _ _
theorem dD {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [ao] at h;rw [cv,cv]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem es {f:aN → aN}:RF f 0 = fun _=>false:=by funext r;rw [cv];exact Nat.zero_testBit _
theorem gt {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fr {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = ez (RF f m):=by
  funext r;have h:=dom r;rw [ao] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cv,cv]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem f9 {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bK (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:af (RF f v):=by
      rw [← dD dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,es];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gt dom];exact ⟨true,rfl⟩
    simp only [bK,c,↓reduceIte];exact Nat.le_refl 1
theorem iw {u} {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):D u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dD dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,es];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gt dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fr dom] at e
    have e' := bv hu e;rwa [cf] at e'
theorem gp {u} {f:aN → aN} {ac O p P} (o a b:Nat) (ho:eo u o = true) (hr:Reach u ac p O) (hP:PS u f O P)
    (ha:D u O (RF f a)) (hb:D u O (RF f b)) :
    ∃ al,Reach u ac (p + 1) al ∧ PS u f al P ∧ D u al (RF f (nb o a b)) ∧ ∀ v,D u O v → D u al v:=by
  obtain ⟨e,he,heq⟩:=f0 u o ho
  have hn:RF f (nb o a b) = dg e (RF f a) (RF f b):=by unfold RF;rw [fX,heq,fA,cN]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dG (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bh _ (hP v hv),?_,fun v hv=>bh _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fu {u} {f:aN → aN} {O P} (hP:PS u f O P) (i:Nat):D u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,es⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem fO {u} {f:aN → aN} {ac} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ac p O)
    (hP:PS u f O P) : ∃ al,Reach u ac (p + cs.length) al ∧ PS u f al (e8 u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ al,Reach u ac (p + 1) al ∧ PS u f al (bif eo u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:eo u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bh _ (hP v hv)⟩
      · obtain ⟨al,h1,h2,h3,_⟩:=gp c.1 _ _ ho hr hP (fu hP c.2.1) (fu hP c.2.2)
        refine ⟨al,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨al,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bP:=Nat × Nat × Nat × List Nat
def cC (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cC u d m)
def cm (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cm u d P vs (Nat.add acc 1)
    else if avD u d P m then cm u d P vs acc
    else none
def dp (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ef (u:Bool) (k:Nat) (ad:List Nat) (a b z:Nat) (ka kb:Bool) (c:bP):Bool :=
  match cm u c.1 c.2.2.2 ad 0 with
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
theorem cQ {u} {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact iw dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cC u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dD dom v]
    unfold cC at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fr dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bv hn.1 got
      rwa [cf] at out
    · exact got
theorem cR {u} {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),cm u d P l acc = some s0 →
      (∀ v ∈ l,D u O (RF f v)) ∧ acc + eO d l = s0
  | [],acc,s0,h=>by
    simp only [cm,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eO,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cm at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cR dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cQ dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eO d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cR dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cQ dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eO d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem g1 {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eO d l ≤ dz (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ch];exact Nat.add_le_add (f9 dom v) ih
theorem d0 {f:aN → aN} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (an aN)) :
    dp d ka a + dz l ≤ dz (aA ka (RF f a) l):=by
  cases ka
  · simp only [dp,aA,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (f9 dom a) _
theorem fw (f:aN → aN) (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bB ad a b z ka kb).map ab).map (X f) =
      RF f z :: aA ka (RF f a) (aA kb (RF f b) (ad.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bB,aA,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gw (u:Bool) (_R:List Nat) (T:Nat) (c:bP):Prop :=
  ∃ (f:aN → aN) (ac:List aC) (O:List (an aN)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬af (X f (ab (W T))) ∧ Reach u (ac.map ab) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ac.map ab) p O → D u O (X f (ab (W T))) → c.2.1 ≤ p
theorem fG {u R T c k ad a b o ka kb} (hc:gw u R T c) (ho:eo u o = true)
    (nd:(bB ad a b (nb o a b) ka kb).Nodup)
    (h:ef u k ad a b (nb o a b) ka kb c = true) :
    ae u (W T) k (bB ad a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ac,O,dom,nc,hr,hP,lo⟩:=hc
  unfold ef at h
  cases hr0:cm u c.1 c.2.2.2 ad 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cR dom hP ad 0 s0 hr0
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
        (eO c.1 ad + cn c.1 (nb o a b)) + (dp c.1 ka a + dp c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dp c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dp c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ac.map ab) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u O v → D u bank' v) ∧
        k + q < c.2.1 + ((eO c.1 ad + cn c.1 (nb o a b)) + (dp c.1 ka a + dp c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨al,n1,n2,n3,n4⟩:=gp o a b ho hr hP (cQ dom hP ha') (cQ dom hP hb')
        refine ⟨_,al,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cQ dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dQ u bank' (((bB ad a b (nb o a b) ka kb).map ab).map (X f)):=by
      rw [fw]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aA kb (RF f b) (ad.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cQ dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cQ dom r2 (hka rfl)
        · exact kb' v hv
    have cU:=dB f (eF run _ nd rfl) nc r1 supp lo
    rw [fw,ch] at cU
    have m1:=d0 dom ka a (aA kb (RF f b) (ad.map (RF f)))
    have m2:=d0 dom kb b (ad.map (RF f))
    have m3:=g1 dom ad
    have m4:=f9 dom (nb o a b)
    omega
def bI (u:Bool) (Z:List aO) (c:Nat × List (Nat × Nat × Nat)):bP :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(e8 u (eE s.1 s.2.2.1) c.2).map (cC u s.1))
theorem eg {u d} {f:aN → aN} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cC u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cC
  dsimp only
  split
  · rename_i hn
    rw [fr dom]
    simp only [Bool.and_eq_true] at hn
    exact bv hn.1 (hP x hx)
  · exact hP x hx
theorem aX {u R T} {Z:List aO} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cB u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bI u Z),gw u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ac,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ac.map ab) (eE (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dD dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=fO q.2 (Reach.start (u:=u) (ac:=ac.map ab)) ps
  exact ⟨f,ac,O,dom,nc,by simpa only [bI,Nat.zero_add] using b1,
    by simpa only [bI] using eg dom b2,lo⟩
def bq (f:aN → aN) (a:aC):=bJ fun r=>bit (f r) a
theorem aU (f:aN → aN) (a:aC) (r:aN):bit r (bq f a) = bit (f r) a:=bf _ _
theorem fp (f:aN → aN) (d:Nat) (a b:aC):bq f (bw d a b) = bw d (bq f a) (bq f b):=by
  apply aT;intro r;simp only [aU,bU]
theorem fq (f:aN → aN) (onto:Function.Surjective f):Function.Injective (bq f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aU,aU,hr] at he
  exact he
theorem dl (f:aN → aN):bq f zero = zero ∧ bq f dd = dd:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aU f zero ⟨j,hj⟩).trans ((aV _).trans (aV ⟨j,hj⟩).symm)
  · exact (aU f dd ⟨j,hj⟩).trans ((bj _).trans (bj ⟨j,hj⟩).symm)
theorem eG {u T k S} (h:Live u T k S) (f:aN → aN) (onto:Function.Surjective f) :
    Live u (bq f T) k (S.image (bq f)):=by
  have inj:=fq f onto
  obtain ⟨fz,fo⟩:=dl f
  have pp (v) (p:aB v):aB (bq f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bq f (bw d a b) ∉ (insert a (insert b U)).image (bq f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fp] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gz:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gA:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def ix:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def dc:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cj (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (ix i)) (Nat.land v (gz i) <<< dc i)) (Nat.land v (gA i) >>> dc i)
def fC (i:Nat) (r:aN):aN :=
  if (gz i).testBit r.val then Fin.ofNat 64 (r.val + dc i) else
    if (gA i).testBit r.val then Fin.ofNat 64 (r.val - dc i) else r
def d8 (i:Nat) (r:aN):Prop :=
  ((ix i).testBit r.val = true ∧ (fC i r).val = r.val ∧ (decide (dc i ≤ r.val) && (gz i).testBit (r.val - dc i)) = false ∧ (gA i).testBit (dc i + r.val) = false) ∨
  ((ix i).testBit r.val = false ∧ dc i ≤ r.val ∧ (fC i r).val = r.val - dc i ∧ (gz i).testBit (r.val - dc i) = true ∧ (gA i).testBit (dc i + r.val) = false) ∨
  ((ix i).testBit r.val = false ∧ (fC i r).val = dc i + r.val ∧ (decide (dc i ≤ r.val) && (gz i).testBit (r.val - dc i)) = false ∧ (gA i).testBit (dc i + r.val) = true)
theorem cS : ∀ (i:Fin 5) (r:aN),d8 i.val r ∧ fC i.val (fC i.val r) = r:=by
  unfold d8;decide +kernel
theorem dE (i:Nat) (hi:i < 5) (v:Nat):W (cj i v) = bq (fC i) (W v):=by
  apply aT;intro r;rw [ao,aU,ao]
  have e:(cj i v).testBit r.val = (((v.testBit r.val && (ix i).testBit r.val) ||
      (decide (dc i ≤ r.val) && (v.testBit (r.val - dc i) && (gz i).testBit (r.val - dc i)))) ||
      (v.testBit (dc i + r.val) && (gA i).testBit (dc i + r.val))):=by
    have s1:((Nat.land v (gz i) <<< dc i).testBit r.val) =
        (decide (dc i ≤ r.val) && (Nat.land v (gz i)).testBit (r.val - dc i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gz i))
    have s2:((Nat.land v (gA i) >>> dc i).testBit r.val) =
        (Nat.land v (gA i)).testBit (dc i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gA i))
    unfold cj;rw [bz,bz,s1,s2,au,au,au]
  rw [e]
  rcases (cS ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fC i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dc i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fC i r).val = r.val - dc i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fC i r).val = dc i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (dc i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bE (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cj i v) v
theorem d3 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bE l a) = W (bE l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cj i a) = W (cj i b):=d3 l hl' h
    rw [dE i hi a,dE i hi b] at e
    apply aT;intro r
    have e' := congrArg (bit (fC i r)) e
    rw [aU,aU,(cS ⟨i,hi⟩ r).2] at e'
    exact e'
def eP (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bE l T) T
theorem fj {u T k} (l:List Nat) (hT:eP T l = true) (s:List Nat)
    (h:ae u (W T) k ((s.map (bE l)).map W).toFinset):ae u (W T) k (s.map W).toFinset:=by
  simp only [eP,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ae u (W (bE l T)) k ((s.map (bE l)).map W).toFinset),
      ae u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bE [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ae u (W (cj i T)) k ((s.map (cj i)).map W).toFinset:=by
        apply ih hl' (cj i T) (s.map (cj i))
        have e1:(s.map (cj i)).map (bE l) = s.map (bE (i :: l)):=by rw [List.map_map];rfl
        have e2:bE l (cj i T) = bE (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fC i):=fun r=>⟨fC i r,(cS ⟨i,hi⟩ r).2⟩
      have r2:=eG run (fC i) onto
      rw [← dE i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cj i)).map W).toFinset = (s.map W).toFinset.image (bq (fC i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dE i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev jE:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev fW:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bC (q:jE):fW :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def iy (T:Nat) (q:jE):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  ew T q.1 && ew T q.2.2.2.1 && ew T q.2.2.2.2.2 &&
  !(ew T q.2.1) && !(ew T q.2.2.1) && !(ew T q.2.2.2.2.1)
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
theorem dF (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bX {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bF (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dF b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem du {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem ec {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [au,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dv {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← ec hv]
  rw [bF,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bG {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
theorem c8 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aR N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aR,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c8 N m x hx
    change x * (1 + aR N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aR N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aR N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aR N m * x * 2 ^ N < 2 ^ N + aR N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aR N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aR N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aR N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c9 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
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
      exact c9 N m x hx i' j (by omega) hj
def bo (bT aY:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif ex w m then bT else 0) (Nat.mul (bo bT aY w ms) aY)
theorem eK (N w:Nat) : ∀ P:List Nat,
    bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bo,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eK N w ps
    simp only [List.map_cons,bo,List.length_cons,Nat.succ_mul,bY]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eL (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bo,bz,bY]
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
      have gc:i' * N + N + j - N = i' * N + j:=by omega
      rw [gc]
      exact eL N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ap (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif ex w m then 1 else 0) (Nat.mul (ap w ms) 2)
theorem cu (w:Nat) : ∀ Q:List Nat,ap w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ap,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cu w qs
    simp only [List.map_cons,ap,List.length_cons,Nat.pow_succ,bY]
    change ((bif w.testBit q then 1 else 0) ||| (ap w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dt (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ap w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ap,bz,bY]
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
      exact dt w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dJ {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ae uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bG hlt hne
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
      (by rw [ao];exact hpi.2) (by rw [ao];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ao] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bH run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [ao,ao,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [ao,ao];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dj:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dj fuel mid (xs.take mid)) (dj fuel (Nat.sub n mid) (xs.drop mid))
def bu (l:List α):Index α:=dj 16 l.length l
def cX:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>jB xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cX l i else cX r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cK {ey:Index α} {i:Nat} {x:α} (h:cX ey i = some x) :
    x ∈ Index.flatten ey:=by
  induction ey generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact en h
    | inr mid =>
      simp only [cX] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bP × List jE × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bP:=t.1
def Tabs.kws (t:Tabs):List jE:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ei (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bP) (_kwms:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ad:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cX cuts i with
    | some c=>ef u k ad a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match jB perms (Nat.div d nl),cX nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aZ ad a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bE l w) s))
    | _,_=>false
def aJ:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aJ ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cV (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aG:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H ay:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aw) then some hs
  else match hs with
    | h :: hs' => if ei u k n0 n1 nl cuts aG perms nx (H ++ ay) a b z ka kb h then some hs' else none
    | []=>none
def aK (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aG:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cL dC ai kz:Nat) (H ay hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ai kz
  match cV u aw k rlen n0 n1 nl cuts aG perms nx H ay a b z true true (Nat.lor m0 (Nat.lor cL dC)) hs with
  | none=>none
  | some hs1 =>
  match cV u aw k rlen n0 n1 nl cuts aG perms nx H ay a b z true false (Nat.lor m0 cL) hs1 with
  | none=>none
  | some hs2 =>
  match cV u aw k rlen n0 n1 nl cuts aG perms nx H ay a b z false true (Nat.lor m0 dC) hs2 with
  | none=>none
  | some hs3 =>
  cV u aw k rlen n0 n1 nl cuts aG perms nx H ay a b z false false m0 hs3
def bD (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aG:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL b ub vb dC ai:Nat) (H ay hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bx || mem1 z0 s then some hs
      else aK true aw k rlen n0 n1 nl cuts aG perms nx a b z0 cL dC ai (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H ay hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bx || mem1 z1 s then some hs1
      else aK true aw k rlen n0 n1 nl cuts aG perms nx a b z1 cL dC ai (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H ay hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bx || mem1 z2 s then some hs2
      else aK true aw k rlen n0 n1 nl cuts aG perms nx a b z2 cL dC ai (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H ay hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bx || mem1 z3 s then some hs3
    else aK true aw k rlen n0 n1 nl cuts aG perms nx a b z3 cL dC ai (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H ay hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bx || mem1 z0 s then some hs
      else aK false aw k rlen n0 n1 nl cuts aG perms nx a b z0 cL dC ai (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H ay hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bx || mem1 z1 s then some hs1
    else aK false aw k rlen n0 n1 nl cuts aG perms nx a b z1 cL dC ai (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H ay hs1
def eX (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aG:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dC) :: bs,_ :: ay,_ :: sfs,aL,hs =>
    let gZ:=match sfs with | x :: _=>x | []=>0
    let ai:=Nat.lor aL gZ
    match bD u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL b ub vb dC ai H ay hs with
    | none=>none
    | some hs' => eX u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL (b :: H) bs ay sfs (Nat.lor aL dC) hs'
  | _,_,_,_,hs=>some hs
def fK (u:Bool) (aw k rlen n0 n1 nl:Nat) (cuts:Index bP) (aG:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cL) :: as,_ :: asWs,_ :: sfs,aL,hs =>
    match eX u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL H as asWs sfs aL hs with
    | none=>none
    | some hs' => fK u aw k rlen n0 n1 nl cuts aG perms nx s (a :: H) as asWs sfs (Nat.lor aL cL) hs'
  | _,_,_,_,hs=>some hs
def iA (u:Bool) (bT aY co aw:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bo bT aY w PM
  let vw:=Nat.mul (ap w QM) co
  let vw' := bif u then vw else Nat.sub aw vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def g0 (u:Bool) (T:Nat) (k n0 n1 nl bT aY co aw:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aG:Index fW)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(hH s && !(mem1 T s)) then none
  else
    let cO:=s.map (iA u bT aY co aw PM QM)
    fK u aw k (s.length - 2) n0 n1 nl cuts aG perms nx s [] cO s (aJ cO) 0 hs
def cg (u:Bool) (T k n0 n1 nl bT aY co aw:Nat) (PM QM:List Nat)
    (cuts:Index bP) (aG:Index fW) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match g0 u T k n0 n1 nl bT aY co aw PM QM cuts aG perms nx s hs with
    | none=>false
    | some hs' => cg u T k n0 n1 nl bT aY co aw PM QM cuts aG perms nx ss hs'
abbrev be (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gw u R T c) ∧ t.kws.all (iy T) = true ∧ t.perms.all (eP T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dR (T:Nat) (t:Tabs):Bool :=
  t.kws.all (iy T) && t.perms.all (eP T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ew T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ew T n))
theorem bn {u R T t} (hc : ∀ c ∈ t.cuts,gw u R T c) (h:dR T t = true):be u R T t:=by
  simp only [dR,fs,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem eY {u R T t k al o ad a b ja jb i} {ct:Index bP} {nx:Index (List Nat)} (ht:be u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al)
    (hn : ∀ s ∈ al,ae u (W T) k (s.map W).toFinset)
    (ho4:eo u o = true) (nk:(bB ad a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aZ ad a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ei u k t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx ad a b (nb o a b) ja jb i = true) :
    ae u (W T) k (bB ad a b (nb o a b) ja jb).toFinset:=by
  unfold ei at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:jB t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) al.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cX nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) al.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dx,hall0⟩:=hi
        have hall : ∀ x ∈ aZ ad a b (nb o a b) ja jb,mem1 (bE l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (en hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eP,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dI]
        apply fj l hsym
        have gc:(((aZ ad a b (nb o a b) ja jb).map (bE l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aZ ad a b (nb o a b) ja jb).map (bE l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bE l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d3 l hlt5 he⟩
          exact hgen _ (fM nk)
        have hcard:(s.map W).toFinset.card ≤ (((aZ ad a b (nb o a b) ja jb).map (bE l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dx]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gc hcard]
        exact hn s (hnx ▸ cK hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cX ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fG (ht.1 q (hct ▸ cK hg)) ho4 nk hi
def cT (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem dK (u:Bool) (P Q:List Nat):ah u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aF {u P Q m1 m2 l1 l2} (h1:ah u P Q m1 l1) (h2:ah u P Q m2 l2) :
    ah u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bz,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bk {u P Q x} (hx:cT u P Q x):ah u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem g3 (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ap w (Q.map (Nat.pow 2))) (aR Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cT u P Q (w,bo (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bo (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bo (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bo (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ap w (Q.map (Nat.pow 2))) (aR N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eK N w P
  have hvw:vw < 2 ^ (M * N):=c8 N M (ap w (Q.map (Nat.pow 2))) (cu w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact du
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=eL N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c9 N M (ap w (Q.map (Nat.pow 2))) (cu w Q) i j hi hj,dt w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dv hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,au,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cw,etu,etv']
    simp only [↓reduceIte]
theorem d7 (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cT u P Q x) →
    ah u P Q ((aJ ws).headD 0) (ws.map Prod.fst)
  | [],_=>dK u P Q
  | x :: xs,hxs=>by
    have ih:=d7 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bk (hxs x (List.mem_cons_self ..))
    unfold aJ
    cases hs:aJ xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bz,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aF hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aF hx ih
theorem dL {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem ej {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ah u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ du
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [au,dv hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cw,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bd (ad:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ad ++ z :: aA ja a (aA jb b [])).map W).toFinset = (bB ad a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bB,aA,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cW {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {al:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H ay hs hs' : List Nat} {extra:List Nat}
    (ht:be u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al) (hn : ∀ sx ∈ al,ae u (W T0) k (sx.map W).toFinset)
    (ho4:eo u o = true) (nk:(bB (H ++ ay) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aZ (H ++ ay) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ ay).length) (hfit:(H ++ ay).length + (bl ja + bl jb) ≤ k)
    (hmc:ah u t.mts t.xts m ((H ++ ay) ++ extra))
    (hefin:(((H ++ ay) ++ extra).map W).toFinset = (bB (H ++ ay) a b (nb o a b) ja jb).toFinset)
    (hbr:cV u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
      H ay a b (nb o a b) ja jb m hs = some hs') :
    ae u (W T0) k (bB (H ++ ay) a b (nb o a b) ja jb).toFinset:=by
  unfold cV at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ei u k t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx (H ++ ay) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact eY ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dJ ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem ed {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {al:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cL dC ai kz:Nat} {H ay hs hs' : List Nat}
    (ht:be u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al) (hn : ∀ sx ∈ al,ae u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aD u o)
    (hperm:(a :: b :: (H ++ ay)).Perm s)
    (hfit:(H ++ ay).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ah u t.mts t.xts ai (H ++ ay))
    (hka:ah u t.mts t.xts cL [a]) (hkb:ah u t.mts t.xts dC [b])
    (hkz:ah u t.mts t.xts kz [nb o a b])
    (hchk:aK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
      a b (nb o a b) cL dC ai kz H ay hs = some hs') :
    ae u (W T0) k (bB (H ++ ay) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:eo u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [eo,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ ay)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bB (H ++ ay) a b z ja jb).Nodup:=by
    have n1:=cD jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aA jb (W b) ((H ++ ay).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aA,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cD ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ ay)).map W:=by
      rcases c7 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c7 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aZ (H ++ ay) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases e7 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aK at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ ay).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aw:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=al.length
  set cuts:=ct
  set aG:=bu (t.kws.map bC)
  set m0:=Nat.lor ai kz
  cases h1:cV u aw k (s.length - 2) n0 n1 nl cuts aG t.perms nx H ay a b z true true (Nat.lor m0 (Nat.lor cL dC)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cV u aw k (s.length - 2) n0 n1 nl cuts aG t.perms nx H ay a b z true false (Nat.lor m0 cL) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cV u aw k (s.length - 2) n0 n1 nl cuts aG t.perms nx H ay a b z false true (Nat.lor m0 dC) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (aF hkR hkz) (bd (H ++ ay) a b z false false) hchk
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aF (aF hkR hkz) hkb;rwa [List.append_assoc] at h) (bd (H ++ ay) a b z false true) h3
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aF (aF hkR hkz) hka;rwa [List.append_assoc] at h) (bd (H ++ ay) a b z true false) h2
        · exact cW ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aF (aF hkR hkz) (aF hka hkb);rwa [List.append_assoc] at h) (bd (H ++ ay) a b z true true) h1
theorem eM {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {al:List (List Nat)} {ct:Index bP} {nx:Index (List Nat)} {s:List Nat} {a ua va cL b ub vb dC ai o:Nat} {ja jb:Bool}
    {H ay hs hs_out:List Nat}
    (ht:be u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al) (hn : ∀ sx ∈ al,ae u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aD u o)
    (hperm:(a :: b :: (H ++ ay)).Perm s) (hfit:(H ++ ay).length + (bl ja + bl jb) ≤ k)
    (ha:cT u t.mts t.xts (a,ua,va,cL)) (hb:cT u t.mts t.xts (b,ub,vb,dC))
    (hkR:ah u t.mts t.xts ai (H ++ ay))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dd)
    (hpk:bD u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
      s a ua va cL b ub vb dC ai H ay hs = some hs_out) :
    ae u (W T) k (bB (H ++ ay) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    ed ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bk ha) (bk hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bD at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s then some hs
        else aK false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
          a b (Nat.land a b) cL dC ai (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H ay hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bg hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dL (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [au,au,bz,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [au,au];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bg hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bx || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dL (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [au,bz,au,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bz,bz];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s then some hs
        else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
          a b (Nat.land a b) cL dC ai (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H ay hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bx || mem1 (Nat.lor a b) s then some hs1
          else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
            a b (Nat.lor a b) cL dC ai (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H ay hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bx || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aK true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cL dC ai (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H ay hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bg hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bx || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=ej (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [au,au];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bg hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bx || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=ej (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bz,bz];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bg hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bx || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=ej (u:=true) (z:=nb 2 a b) (@bX ua ub _ ha.1) (@bX va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bF,bF,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cw,au,cw,au]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bg hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bx || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=ej (u:=true) (z:=nb 3 a b) (@bX ub ua _ hb.1) (@bX vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bF,bF,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cw,au,cw,au]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fv {u:Bool} {aw k rlen n0 n1 nl:Nat} {cuts:Index bP} {aG:Index fW}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cL:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aL:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cT u P Q x) → ah u P Q aL H →
    eX u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL H ws wsWs (aJ ws) aL hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ai:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      ah u P Q ai (pW ++ bW) ∧
      bD u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL w.1 w.2.1 w.2.2.1 w.2.2.2 ai pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aL hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cT u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=d7 u P Q tl htl
      unfold eX at hgo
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
        have hsf_cov:ah u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aF hkP hsf_cov
        cases hpk_eq:bD u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aL sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aL sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ah u P Q (Nat.lor aL hd.2.2.2) (hd.1 :: H):=by
              have hc:=aF (bk hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aL = Nat.lor aL hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : eX u aw k rlen n0 n1 nl cuts aG perms nx s a ua va cL (hd.1 :: H) tl tlWs (aJ tl) (Nat.lor aL hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ai,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aL hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ai,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gy {u:Bool} {aw k rlen n0 n1 nl:Nat} {cuts:Index bP} {aG:Index fW}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aL:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cT u P Q x) → ah u P Q aL H →
    fK u aw k rlen n0 n1 nl cuts aG perms nx s H ws wsWs (aJ ws) aL hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ai:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ah u P Q ai (pW ++ bW) ∧
        bD u aw k rlen n0 n1 nl cuts aG perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ai pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ai:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ah u P Q ai (pW ++ bW) ∧
        bD u aw k rlen n0 n1 nl cuts aG perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ai pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aL hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cT u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cT u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fK at hgo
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
        cases hbk0:eX u aw k rlen n0 n1 nl cuts aG perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aL hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:eX u aw k rlen n0 n1 nl cuts aG perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aJ tl) aL hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ai,hs',hs_r,hp',hk',hpk'⟩:=fv tl tlWs H aL hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ai,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ai,hs',hs_r,hp',hk',hpk'⟩:=fv tl tlWs H aL hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ai,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ah u P Q (Nat.lor aL hd.2.2.2) (hd.1 :: H):=by
              have hc:=aF (bk hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aL = Nat.lor aL hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fK u aw k rlen n0 n1 nl cuts aG perms nx s (hd.1 :: H) tl tlWs (aJ tl) (Nat.lor aL hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aL hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ai,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ai,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ai,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ai,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem iu {u R T E t k al s hs hs_out} {ct:Index bP} {nx:Index (List Nat)} (hB:bi T R E = true) (ht:be u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al)
    (hn : ∀ sx ∈ al,ae u (W T) k (sx.map W).toFinset)
    (h:g0 u T k t.cuts.length (t.cuts.length + t.kws.length) al.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bu (t.kws.map bC)) t.perms nx s hs = some hs_out) :
    ae u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bN hB
  unfold g0 at h
  dsimp only at h
  cases hpre:hH s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fF ha
    have lt:=(fY ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=g5 (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cO:=s.map (iA u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aR t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cO.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cO,cT u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact g3 u t.mts t.xts (lt w hw)
    apply fH ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dx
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
    have hgo' : fK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
        s [] cO s (aJ cO) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gy cO s [] 0 hs hs_out hfst.symm hwinfo (dK u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ai hs' hs_r o ja jb},
        cT u t.mts t.xts (p1,u1,v1,k1) → cT u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ah u t.mts t.xts ai (pW ++ bW) →
        bD u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) al.length ct (bu (t.kws.map bC)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ai pW bW hs' = some hs_r →
        aD u o → W (nb o p1 p2) = bw d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ae u (W T) k (bB (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ai hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eM ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ai,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ai,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dx;unfold aW at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (fX d a c) fits
      have e:(aW (s.map W) (W a) (W c) d ka kb).toFinset = (bB (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aW bB;rw [fX];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dx;unfold aW at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fI hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [fX];exact (eA hd _ _).symm) fits
      have e:(aW (s.map W) (W a) (W c) d ka kb).toFinset = (bB (pW ++ bW) c a (nb (dh d) c a) kb ka).toFinset:=by
        unfold aW bB;rw [fX,eA hd];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c6 {u R T E t k al} {ct:Index bP} {nx:Index (List Nat)} (hB:bi T R E = true) (ht:be u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = al)
    (hn : ∀ sx ∈ al,ae u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cg u T k t.cuts.length (t.cuts.length + t.kws.length) al.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bu (t.kws.map bC)) t.perms nx Ws hs = true →
    ck u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cg at hl
    cases h1:g0 u T k t.cuts.length (t.cuts.length + t.kws.length) al.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aR t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bu (t.kws.map bC)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact iu hB ht hct hnx hn h1
      · exact c6 hB ht hct hnx hn ss hs' hl st hst
def f1 (t:Tabs) (n0 n1 bT M N aY co aw:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aY (Nat.pow 2 t.xts.length) &&
  Nat.beq bT (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq co (aR t.xts.length t.mts.length) &&
  Nat.beq aw (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ea (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bT M N aY co aw:Nat) (PM QM:List Nat) (cuts:Index bP) (aG:Index fW):Prop :=
  bi T R E = true ∧ be u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aY = Nat.pow 2 t.xts.length ∧
  bT = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  co = aR t.xts.length t.mts.length ∧
  aw = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aG = bu (t.kws.map bC)
theorem aI {u R T E t n0 n1 bT M N aY co aw PM QM cuts} (hB:bi T R E = true) (ht:be u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:f1 t n0 n1 bT M N aY co aw PM QM = true) :
    ea u R T E t n0 n1 bT M N aY co aw PM QM cuts (bu (t.kws.map bC)):=by
  simp only [f1,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dy {u R T E t k al Wpart n0 n1 nl bT M N aY co aw PM QM cuts aG} {nx:Index (List Nat)}
    (hs:List Nat) (hC:ea u R T E t n0 n1 bT M N aY co aw PM QM cuts aG)
    (hI:ck u T k al) (hnl:nl = al.length) (hnx:(Index.flatten nx) = al)
    (h:cg u T k n0 n1 nl bT aY co aw PM QM cuts aG t.perms nx Wpart hs = true) :
    ck u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c6 hB ht ecuts hnx hI Wpart hs h
def g6 (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def gV (T:Nat):Nat:=if T.testBit 0 then T ^^^ bx else T
def aj:List aC:=bc [0,1,2,3,4,5]
def cd (r:aN) (i:Fin 6):Bool:=bit r (aj.getD i.val zero)
theorem g2:List.ofFn (fun i:Fin 6=>aj.getD i.val zero) = aj:=rfl
theorem gY (r:aN):List.ofFn (cd r) = aj.map (bit r):=by rw [← g2,List.map_ofFn];rfl
theorem gu : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem d6 (r:aN) (i:Fin 6):cd r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (ao r (xN 0)).trans (d9 0 r)
  | ⟨1,_⟩=>exact (ao r (xN 1)).trans (d9 1 r)
  | ⟨2,_⟩=>exact (ao r (xN 2)).trans (d9 2 r)
  | ⟨3,_⟩=>exact (ao r (xN 3)).trans (d9 3 r)
  | ⟨4,_⟩=>exact (ao r (xN 4)).trans (d9 4 r)
  | ⟨5,_⟩=>exact (ao r (xN 5)).trans (d9 5 r)
theorem fU (r:aN):PEqualNP.MetaComplexity.tableIndex (cd r) = r.val:=by
  have he:cd r = fun i:Fin 6=>r.val.testBit i.val:=funext (d6 r)
  rw [he];exact gu r
theorem eR (T:Nat) : ∀ r:aN,bit r (W T) = g6 T (cd r):=by
  intro r;rw [ao];simp only [g6,fU]
theorem fD (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aN) :
    bit r ((bL C.gates aj).getD i zero) = (C.wires (List.ofFn (cd r))).getD i false:=by
  rw [← fZ,eh _ _ _ (fun g hg=>(h g hg).1),gY];rfl
def fB (b0 b1 b2 b3 b4 b5:Bool):aN :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem et (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cd (fB b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [d6]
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
theorem eN (x:Fin 6 → Bool) :
    cd (fB (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [et]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem eS {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bL C.gates aj).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = g6 T x:=by
  have heq' : (bL C.gates aj).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eN x]
  change (C.wires (List.ofFn (cd (fB (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fD C h C.output (fB (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',eR]
theorem gq {T_raw:Nat} {E} (hB:bi (if T_raw.testBit 0 then T_raw ^^^ bx else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aP g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = g6 T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aP g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bx else T_raw)) k aj.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bx else T_raw
  have b:=bN hB
  have goalEq:(bL C.gates aj).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aN:=⟨j,hj⟩
    exact (fD C legal C.output r).trans ((computes (cd r)).trans (eR T_raw r).symm)
  have hnorm:cp u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(ao 0 T_raw).trans hb0
      rw [ht,fi hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bx:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(ao 0 T_raw).trans hb0
      rw [ht];unfold cp;simp only [hbw,Bool.true_and,ite_true]
      apply aT;intro r;rw [cl,ao,ao]
      have hfr:bx.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cY (u:=u) (bL C.gates aj) C.output
  unfold cH at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gx (u:=u) C.gates aj legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold aj at sub
  rw [fx b.2.2.2.1] at sub
  have eq:S = aj.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact db run aj a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem ga {u:Bool} {T L:Nat} {E} (hB:bi T [0,1,2,3,4,5] E = true) (low:fE u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k aj.toFinset:=by
  intro k small run
  have nd:aj.Nodup:=(bN hB).2.2.1
  have steps:=eF run aj nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dn (bQ (bN hB).2.2.2.2.2) steps (aj.map ab) Reach.start (fun _ h=>Or.inl h)
  have cU:=low q O built hit
  omega
theorem fJ (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bA (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dx:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dx]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dx ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dx,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact fJ g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ci (gs:List Gate)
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
private lemma dw (gs:List Gate) (h:gs.countP aP = 1) :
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
private lemma dM {wa wb:List Bool} {va vb:Bool} (dx:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dx ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dx,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma ee (gs:List Gate) :
    gs.countP aP + gs.countP (fun q => !aP q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aP g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def hF (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dm {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (gV T) Tp = true)
    (hnm:hF T p0 p1 p2 p3 = true)
    (hB:bi Tp [0,1,2,3,4,5] E = true)
    (hf:fE true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (g6 T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bx else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bi (if T.testBit 0 then T ^^^ bx else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [hF,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold g6;have:=gu ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aP) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aP g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bA C.gates (ci C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aP = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dw C.gates h1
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
        bA pre (ci pre lgpre hpre) (x p0) (x p1) rfl (cE p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bA pre (ci pre lgpre hpre) (x p1) (x p2) rfl (cE p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bA pre (ci pre lgpre hpre) (x p2) (x p3) rfl (cE p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cF,cF];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cF,cF];simp only [x,List.length_ofFn]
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
        have hstep23:=dM l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bA post (ci post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cc g hgop hpre01 hv1
        have hstep01:=dM l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bA post (ci post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ee C.gates
  have lt:C.gates.countP (fun q => !aP q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gq hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact ga hB hf k (by omega) (hTpEq ▸ run)
def dH (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dH base n (Nat.div w base)
def fL (base jC:Nat) (jD:List Nat):List Nat :=
  jD.flatMap (dH base jC)
def ek (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cq (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ew (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ew c 0
def el (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cq (ek m i) r then Nat.pow 2 i else 0)) 0) 64

def dr (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=ek m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ew (xN i) (el m r) == cq c r)) &&
  (List.range 64).all (fun r=>let q:=el m r;ew d q && ((ew T q ^^ fl) == ew G r))
theorem cr {R T R' E' G d k vs m fl} (b:bi G R' E' = true) (lo:fE true R' G k)
    (h:dr R T R' G d vs m fl = true):cB true R T (d,k,vs,fl):=by
  have bp:=bN b
  simp only [dr,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fs] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aN → aN:=fun r=>⟨el m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aN):bit (f r) (W d) = true:=(ao _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bc R,D true ((bc R').map ab) (X f (ab a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=ek m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cq c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [ao]
      exact (he r.val r.isLt).trans (by simp only [cq,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((bc R').map ab) (ab (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:X f (ab (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ew c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ew c 0)
        rw [ao,ao]
        exact (he r.val r.isLt).trans (by simp only [cq,hc,Bool.cond_false,j,fs])
      rw [e]
      cases hp:ew c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bv rfl av
  have e:X f (ab (W T)) = if fl then ez (ab (W G)) else ab (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [ao]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (ao _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (el m r.val) = !(bit r (W G))
      rw [ao,← hr,Bool.not_not]
  refine ⟨⟨f,bc R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bQ bp.2.2.2.2.2
    · intro hc
      apply bQ bp.2.2.2.2.2
      rw [← cf (ab (W G))]
      exact bM hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change D true O (ez (ab (W G))) at ha
      have hh:=bv rfl ha
      rw [cf] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fL b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bu ((U b n ws).take len)
def eW (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ad:=Nat.div w base
    let gates:=(dH 256 count ad).map eW
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ad (Nat.pow 256 count))
def dS (dict:Index Nat) (cU:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cU then dS dict cU xs ((cX dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dS dict cU xs ((row.take (Nat.sub x cU)).reverse)
def F (dict:Index Nat) (cU:Nat) (ws:List Nat):List (List Nat) :=
  dS dict cU ws []
abbrev L:=ck true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=eU true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=dU hd he
theorem S {T R E t n0 n1 bT M N aY co aw PM QM cuts aG k it nl} {nx:Index (List Nat)}
    (hc:ea true R T E t n0 n1 bT M N aY co aw PM QM cuts aG)
    (hp:L T k it) (hn:nl = it.length) (hx:Index.flatten nx = it)
    (d:List (List Nat)) (hs:List Nat)
    (h:cg true T k n0 n1 nl bT aY co aw PM QM cuts aG t.perms nx d hs = true) :
    L T (k + 1) d :=
  dy hs hc hp hn hx h
abbrev cP:=BinaryTree (Option Nat)
abbrev V (value:Nat):cP := .node (some value) .nil .nil
abbrev J (left right:cP):cP := .node none left right
def df:Nat → Nat → List Nat → List cP → cP
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ad:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>df fuel ad more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>df fuel ad xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cP :=
  df len shape (U b n ws) []
def dP:cP → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dP l (Nat.div w 2) else dP r (Nat.div w 2)
def dk (ey:cP) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ad):=dP ey w
      if Nat.beq v escape then Nat.mod ad b :: dk ey escape b fuel (Nat.div ad b)
      else v :: dk ey escape b fuel ad
def Y (ey:cP) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dk ey escape b 512)
abbrev ag R T (ss:List aO) := ∀ s ∈ ss,cB true R T s
theorem dT {R T}:ag R T []:=fun _ h=>by cases h
theorem cA {R T s ss} (h:cB true R T s) (hs:ag R T ss) :
    ag R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bi T R E = true
abbrev Lo R T k:=fE true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  ea true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aR n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aH (z:List aO):Index (Nat × List (Nat × Nat × Nat)) → Index bP
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bI true z))
  | .node (.inr k) l r=>Index.branch k (aH z l) (aH z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ak (z b):Index.flatten (aH z b) = (Index.flatten b).map (bI true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aH,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 86 18446744073709551616 32 [0xaaaa0000aaaa0000aa00ff00aa00ff00a0a0f0f0a0a0f0f0a000f000a000f0008a8a8a8a8a8a8a8a8888cccc8888cccc88888888888888885f000f005f000f00555555005555550055555000555550005555444455554444555500005555000044cc00cc44cc00cc33ff00cc33ff00cc33ff000033ff000033330000333300003300ffcc3300ffcc33003300330033000fff0ccc0fff0ccc0fff00000fff00000fcf00000fcf00000f3f00000f3f00000f0cffcc0f0cffcc0f00ff000f00ff000ccc0ccc0ccc0ccc0c0ccccc0c0ccccc0a0a0a0a0a0a0a0a00ff00cc00ff00cc00ff000000ff000000cc00cc00cc00cc0000ff000000ff000000cccc0000cccc,0xf0f0c0c0f0f0c0c0f0f03030f0f03030f0f000f0f0f000f0f0f00000f0f00000f0c0f0c0f0c0f0c0f050f000f050f000f030f030f030f030f000fcccf000fcccf000f0f0f000f0f0f000f0c0f000f0c0f000f000f000f000f0000000f0000000eeeeeeeeeeeeeeeeeeccffcceeccffcceeaaeeaaeeaaeeaaeeaa0000eeaa0000ddddccccddddccccdd55cc00dd55cc00cfffcccccfffccccccffccccccffccccccff0000ccff0000ccccffccccccffcccccccccccccccccccccc00cccccc00cccccc0000cccc0000cc00cccccc00cccccc00cc00cc00cc00c000ccccc000ccccaeaeeeeeaeaeeeeeaaaaffaaaaaaffaaaaaaeeeeaaaaeeeeaaaaaaaaaaaaaaaa,0xffffffff00000000ffffff00ffffff00fffff000fffff000ffffccccffffccccffff0000ffff0000ffccffccffccffccffccff00ffccff00ffcc0000ffcc0000ff55ff00ff55ff00ff33ff00ff33ff00ff330000ff330000ff00ffccff00ffccff00ff00ff00ff00ff003300ff003300ff000000ff000000fcfcccccfcfcccccfcccfcccfcccfcccf555f000f555f000f2f2f2f2f2f2f2f2f0fc00ccf0fc00ccf0f0f0f0f0f0f0f0f0f0f000f0f0f000]
def em:=0x7e7e7e7e7e7e7e7e
def gd:List Nat:=[0,1,2]
def iC:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem gB:Bp em gd iC:=by decide +kernel
def hJ:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gC:ag gd em hJ :=
  dT
def iB:=(BC [])
def jG:=aH hJ iB
def iE:Tabs:=((Index.flatten iB).map (bI true hJ),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iF:be true gd em iE :=
  bn (aX gC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem e9:Cf gd em iC iE 0 6 2 jG:=aI gB iF (ak _ _) (by decide +kernel)
def j7:cP:=K 19 0x764c4 128 585 [0x1066866c2b3335a0a9]
def gD:=F Wd 86 (Y j7 102 128 [0xace6266d5])
def jH:=(B gD)
def gE:=F Wd 86 (Y j7 102 128 [0x1b4e63a98e3])
def jI:=(B gE)
def iG:=F Wd 86 ((U 128 73 [0x1054a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:Lo gd em 5:=by
  have f2:=S e9 (nx:=B []) (nl:=0) (Z em 1) rfl rfl
  have q2:L em 2 gD:=(f2 gD (U 2 512 []) (by decide +kernel))
  have e2:3 = gD.length:=by decide +kernel
  have f3:=S e9 (nx:=jH) q2 e2 rfl
  have q3:L em 3 gE:=(f3 gE (U 16 128 [0xa5]) (by decide +kernel))
  have e3:3 = gE.length:=by decide +kernel
  have f4:=S e9 (nx:=jI) q3 e3 rfl
  have q4:L em 4 iG:=(f4 iG (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact aQ gB q4 (by decide +kernel)
def eI:=0x7ffa7ffa7ffa7ffa
def fP:List Nat:=[0,1,2,3]
def iK:List (Nat × Nat × Nat):=[(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem hL:Bp eI fP iK:=by decide +kernel
def iO:List aO:=[(0xcccc,5,[0,2,3],false)]
def hO:List aO:=iO
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gG:ag fP eI hO :=
  (show ag fP eI iO from cA (cr (m:=0x6412) gB iD (by decide +kernel)) (dT))
def iJ:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def jL:=aH hO iJ
def iL:Tabs:=((Index.flatten iJ).map (bI true hO),[],[],[1,3,4,5,6,7,8,9,10,11,12,13,14],[0,2,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iM:be true fP eI iL :=
  bn (aX gG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hR:Cf fP eI iK iL 13 13 3 jL:=aI hL iM (ak _ _) (by decide +kernel)
def j8:cP:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def iN:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jK:Lo fP eI 6:=by
  have f5:=S hR (nx:=B []) (nl:=0) (Z eI 4) rfl rfl
  have q5:L eI 5 iN:=(f5 iN (Y j8 13 16 [0x180f3bffec6d2a42e33f]) (by decide +kernel))
  exact aQ hL q5 (by decide +kernel)
def fa:=0x30fa30fa30fa30fa
def gh:List Nat:=[0,1,2,3]
def iQ:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,1,9)]
theorem hS:Bp fa gh iQ:=by decide +kernel
def hU:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gH:ag gh fa hU :=
  dT
def iP:=(BC [])
def jN:=aH hU iP
def iR:Tabs:=((Index.flatten iP).map (bI true hU),[],[],[1,3,4,5,6,7,12,13],[0,2,8,9,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iS:be true gh fa iR :=
  bn (aX gH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hV:Cf gh fa iQ iR 0 8 8 jN:=aI hS iS (ak _ _) (by decide +kernel)
def iT:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:Lo gh fa 4:=by
  have f3:=S hV (nx:=B []) (nl:=0) (Z fa 2) rfl rfl
  have q3:L fa 3 iT:=(f3 iT (U 2 512 []) (by decide +kernel))
  exact aQ hS q3 (by decide +kernel)
def fb:=0x5c5c5c5c5c5c5c5c
def gi:List Nat:=[0,1,2]
def iV:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4)]
theorem hX:Bp fb gi iV:=by decide +kernel
def hY:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gI:ag gi fb hY :=
  dT
def iU:=(BC [])
def jP:=aH hY iU
def iW:Tabs:=((Index.flatten iU).map (bI true hY),[],[],[2,3,4,6],[0,1,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:be true gi fb iW :=
  bn (aX gI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h6:Cf gi fb iV iW 0 4 4 jP:=aI hX iX (ak _ _) (by decide +kernel)
def iY:=F Wd 86 ((U 128 73 [0x1054a0]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jO:Lo gi fb 3:=by
  have f2:=S h6 (nx:=B []) (nl:=0) (Z fb 1) rfl rfl
  have q2:L fb 2 iY:=(f2 iY (U 2 512 []) (by decide +kernel))
  exact aQ hX q2 (by decide +kernel)
def fc:=0x75f075f075f075f0
def gj:List Nat:=[0,1,2,3]
def i0:List (Nat × Nat × Nat):=[(0,8,9),(1,13,15),(2,0,4),(3,0,8)]
theorem h7:Bp fc gj i0:=by decide +kernel
def h8:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gJ:ag gj fc h8 :=
  dT
def iZ:=(BC [])
def jR:=aH h8 iZ
def i3:Tabs:=((Index.flatten iZ).map (bI true h8),[],[],[4,5,6,7,8,10,12,13,14],[0,1,2,3,9,11,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i4:be true gj fc i3 :=
  bn (aX gJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h9:Cf gj fc i0 i3 0 9 7 jR:=aI h7 i4 (ak _ _) (by decide +kernel)
def i5:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jQ:Lo gj fc 4:=by
  have f3:=S h9 (nx:=B []) (nl:=0) (Z fc 2) rfl rfl
  have q3:L fc 3 i5:=(f3 i5 (U 2 512 []) (by decide +kernel))
  exact aQ h7 q3 (by decide +kernel)
def fd:=0xca00ca00ca00ca00
def gk:List Nat:=[0,1,2,3]
def i7:List (Nat × Nat × Nat):=[(0,8,9),(1,12,14),(2,9,13),(3,1,9)]
theorem ia:Bp fd gk i7:=by decide +kernel
def ib:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gK:ag gk fd ib :=
  dT
def i6:=(BC [])
def jT:=aH ib i6
def i8:Tabs:=((Index.flatten i6).map (bI true ib),[],[],[9,11,14,15],[0,1,2,3,4,5,6,7,8,10,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:be true gk fd i8 :=
  bn (aX gK (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ic:Cf gk fd i7 i8 0 4 12 jT:=aI ia i9 (ak _ _) (by decide +kernel)
def jc:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:Lo gk fd 4:=by
  have f3:=S ic (nx:=B []) (nl:=0) (Z fd 2) rfl rfl
  have q3:L fd 3 jc:=(f3 jc (U 2 512 []) (by decide +kernel))
  exact aQ ia q3 (by decide +kernel)
def fe:=0xf5fcf5fcf5fcf5fc
def gl:List Nat:=[0,1,2,3]
def je:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem ie:Bp fe gl je:=by decide +kernel
def ig:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gL:ag gl fe ig :=
  dT
def jd:=(BC [])
def jV:=aH ig jd
def jf:Tabs:=((Index.flatten jd).map (bI true ig),[],[],[2,3,4,5,6,7,8,10,12,13,14,15],[0,1,9,11])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jg:be true gl fe jf :=
  bn (aX gL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ii:Cf gl fe je jf 0 12 4 jV:=aI ie jg (ak _ _) (by decide +kernel)
def jh:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:Lo gl fe 4:=by
  have f3:=S ii (nx:=B []) (nl:=0) (Z fe 2) rfl rfl
  have q3:L fe 3 jh:=(f3 jh (U 2 512 []) (by decide +kernel))
  exact aQ ie q3 (by decide +kernel)
def eJ:=0x15fc15fc15fc15fc
def fQ:List Nat:=[0,1,2,3]
def jj:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem ij:Bp eJ fQ jj:=by decide +kernel
def jn:List aO:=[(0x5555,5,[1,2,3],false)]
def ik:List aO:=jn
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gM:ag fQ eJ ik :=
  (show ag fQ eJ jn from cA (cr (m:=0x6420) gB iD (by decide +kernel)) (dT))
def ji:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def jX:=aH ik ji
def jk:Tabs:=((Index.flatten ji).map (bI true ik),[],[],[2,3,4,5,6,7,8,10,12],[0,1,9,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jl:be true fQ eJ jk :=
  bn (aX gM (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem il:Cf fQ eJ jj jk 13 9 7 jX:=aI ij jl (ak _ _) (by decide +kernel)
def j9:cP:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def jm:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jW:Lo fQ eJ 6:=by
  have f5:=S il (nx:=B []) (nl:=0) (Z eJ 4) rfl rfl
  have q5:L eJ 5 jm:=(f5 jm (Y j9 13 16 [0x180f3ac6d2a42e33fff]) (by decide +kernel))
  exact aQ ij q5 (by decide +kernel)
def ff:=0xe0aae0aae0aae0aa
def gm:List Nat:=[0,1,2,3]
def jp:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,9,13),(3,1,9)]
theorem im:Bp ff gm jp:=by decide +kernel
def io:List aO:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gN:ag gm ff io :=
  dT
def jo:=(BC [])
def jZ:=aH io jo
def jq:Tabs:=((Index.flatten jo).map (bI true io),[],[],[1,3,5,7,13,14,15],[0,2,4,6,8,9,10,11,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:be true gm ff jq :=
  bn (aX gN (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ip:Cf gm ff jp jq 0 7 9 jZ:=aI im jr (ak _ _) (by decide +kernel)
def js:=F Wd 86 ((U 128 73 [0x93054a0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jY:Lo gm ff 4:=by
  have f3:=S ip (nx:=B []) (nl:=0) (Z ff 2) rfl rfl
  have q3:L ff 3 js:=(f3 js (U 2 512 []) (by decide +kernel))
  exact aQ im q3 (by decide +kernel)
def dA:=0x1f55ffcc1f55ffcc
def fR:List Nat:=[0,1,2,3,4]
def ju:List (Nat × Nat × Nat):=[(0,16,17),(1,0,2),(2,25,29),(3,0,8),(4,0,16)]
theorem iq:Bp dA fR ju:=by decide +kernel
def jA:List aO:=[(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,3,4],true),(0xf0f0f0f,4,[0,1,3,4],false),(0xf0f0f0f0,6,[0,1,3,4],false),(0xf000f,3,[0,1,4],false),(0xffff0000,4,[0,1,2,3],true)]
def ir:List aO:=jA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gO:ag fR dA ir :=
  (show ag fR dA jA from cA (cr (m:=0x86420) hL jK (by decide +kernel)) (cA (cr (m:=0x86421) hS jM (by decide +kernel)) (cA (cr (m:=0x86402) h7 jQ (by decide +kernel)) (cA (cr (m:=0x86412) ia jS (by decide +kernel)) (cA (cr (m:=0x86042) ie jU (by decide +kernel)) (cA (cr (m:=0x86142) ij jW (by decide +kernel)) (cA (cr (m:=0x60042) hX jO (by decide +kernel)) (cA (cr (m:=0x18642) im jY (by decide +kernel)) (dT)))))))))
def jt:=(IC 32 (IC 16 (BC (JC 16 16 0x6816616516316216116014314214114016716414714410)) (BC (JC 64 16 0x46a5845a609ac244a60512ac10a2391c2e18e921ac16a05a41))) (IC 16 (BC (JC 64 16 0x8966aa1988266a6059aa8461099698365a9929816b0a390c247a63908286420a258828211042)) (IC 16 (BC (JC 64 16 0x646b09ad902696409aa969a5ae98a670a311c28e440a299028c4409918c28967a99e98a66aa29882)) (BC (JC 64 13 0x219ac2856b0a19a82866aaa09a82856aaa05a82816aaa11a428369a9a29866baa15aea)))))
def j1:=aH ir jt
def jv:Tabs:=((Index.flatten jt).map (bI true ir),[],[[]],[2,3,6,7,8,9,12,13,14,15,16,20,22,25,27,28],[0,1,4,5,17,19,21,23,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:be true fR dA jv :=
  bn (aX gO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dN:Cf fR dA ju jv 77 16 11 j1:=aI iq jw (ak _ _) (by decide +kernel)
def jz:cP:=K 129 0x1f7c993931c990fe4c4e0bc87ea472c88 128 585 [0x575c8cf9c30589921e3458a121274d76e5a3160b52299284f172a3005bb5413d44d660d68e948032999602890a94a6adc70874e1b327961051]
def jF:cP:=K 155 0x7f91a44f97264f93264e23e4992c96e4674c9c4 128 585 [0x1116080819384bc58a0054cba0e1a64b9511fbe72d19ae569922340364c77ae188e8301b9864a129b767ce922240f0578b554d2e7078c1284a01112234586c162934d9aa7]
def gP:=F Wd 86 (Y jz 102 128 [0x379aa3e59bf5df2ccb51916956])
def j2:=(B gP)
def gQ:=F Wd 86 (Y jz 102 128 [0x1f8dceff8df6f4646a8cdf23521be46a5d7c87949b48dc9af91c3e860f2f8dd1dec8dcaaf91b915f2372cbe46e8d6966fd474cf4ccb4becce8fc72ac6323956be,0x1f8c7d434b507a2d41e73fc66a1f6a1b96fc6e07948dcf7d91b9d6f91b9cfb2350b7c6bfbe39f50bdad0d9f43cb50e9f43ed473dd4327bfd99fb7e355bf1cefd,0x3786b8f91aa3fe35fbde46677be46e7fec8dd0ff8cd43ed4377e])
def j3:=(B gQ)
def fg:=F Wd 86 (Y jz 102 128 [0xa2da4668dce5bd91b95691b9c8386466720c191ab925f235fd41d5343d66347d8d1b9e86ab4be35747e2b936319198d1b9cbe35747e352b1be91b9cbe3526cbd,0x268dcfdbf1aadfde1ab8948d5efb23573ec876e9cf668fc56866a1ba86abc2ff1abf6fc6aee3f1abbf7e373a1f8d5cd05191ab9110c8cc68dce5f1aba3632357,0x12404d0ef8ad0e00686fc3437c1a1bd0d36dd0eb3471826a1b3e874fa1f6a6d3da613dbc5d0eb347142ea193e86aac2ff1aa80fc3ad6866])
def fh:=F Wd 86 (Y jz 102 128 [0x11ae3de46ae8832357fec8d7f7c6aa83f0f1a4f0dd05f74981ba4b0dd0f3572])
def jx:=(fg ++ fh)
def j4:=(I 64 (B fg) (B fh))
def gR:=F Wd 86 (Y jz 102 128 [0x16d3dbc5d0eb347e2b43350dcff1abf6fc6aee2523574646ae563235726d235723191ab95f48d5c808646ae4bd])
def j5:=(B gR)
def jy:=F Wd 86 ((U 128 73 [0x5193054a0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:Lo fR dA 8:=by
  have f3:=S dN (nx:=B []) (nl:=0) (Z dA 2) rfl rfl
  have q3:L dA 3 gP:=(f3 gP (U 2 512 []) (by decide +kernel))
  have e3:4 = gP.length:=by decide +kernel
  have f4:=S dN (nx:=j2) q3 e3 rfl
  have q4:L dA 4 gQ:=(f4 gQ (U 128 73 [0x50a13e6ce9c48b40825a74d]) (by decide +kernel))
  have e4:53 = gQ.length:=by decide +kernel
  have f5:=S dN (nx:=j3) q4 e4 rfl
  have q5:L dA 5 jx:=(A (f5 fg (Y jF 77 256 [0x17e898014a7aa37a28dff69d27d8ec07f749ee3333351a5b678ff9f542528d9d739ea3b2e53cca139c9a013e66b0c53646a9b11e2d2cf617637588ef21f65b972,0x55e648ff08430ccb304d731dbdfe61b0c12f4db3bafcc13359b81b4fa6f7b074cd5e0d8048745ab12ccee4719f24e8ccd36353902040fefe84c5b00866e80ddf,0x986910119280ee600edd6deb4eec2c2c17263935d24d729558ae9d3a7455da0650b50709df7a8705f0374efbf82daac34d868996c3249f5dfe14e64ad8e7df77,0x28b275defdf325ddaef7ef992ded773bbf7d040ba75ded1db426772d5195222ac43f434d36bbab443f433cb6bb86c03f4335cebbfd370901a46f90b511ba4193,0x1e6df34ee424242fdf3f]) (by decide +kernel)) (f5 fh (Y jF 77 256 [0x3be0260deb0329e85e81bbe86f10b107d9dc437c6bdd1af336400000bb56dab4ecc0c0c0becbddab55b94bcbefffffffffff09846ab09f6e136dc217badd16e5,0x1603603]) (by decide +kernel)))
  have e5:75 = jx.length:=by decide +kernel
  have f6:=S dN (nx:=j4) q5 e5 rfl
  have q6:L dA 6 gR:=(f6 gR (Y jF 77 256 [0x5eceed0da13b9326489b6970f21bccc4285e65b8c9d1b57793265a936f06e0a756aaa9b2c18373e7cf9f3c7ac646ab2546cab11415ccc8304a2bbcf9f2b4f57,0x1b3b3fbf56259befd5694e5a95252a54b43137037d57b333efd7595568ca515b95d4a9732a5195193e535553265427af5ebd7b1d2dadd5828cae661933855debd,0xe30eeed36f70b7b458c631867b7b65bfe596f964ad62a9f458ea952a14538c7d1f9ccf91f17a951d4e3b93b934da26b1562b870e0f546e3856e732e6ec5f8707,0xabc5514d646579cc799ead7142850a3947393393574954d59a5b5e0a739872f55aac3870e17c2f2f2e1754aedbec63186eb18c630db618ebb6b98a509c66ab18,0xc2c645da122374fbefbefbefbefbeefbeefbefbefab47011b0cc111fe7b887f98c9274fd3b46a33ec645e9f2236c8421084210843a10e84210879779e5da55b5,0x74e41d1d3a5f68bc51e11535d3a5c6bb75eebddbb76e9dd9a939375e75e795f95f8f71d79c5d158ab7cd1a3b4768d16259ae1ab3bfcc5f8c86f71196bb778d4a,0x722abb366cc35766cc05158ab9d625c4b897b12244acf5ca313c0380722688103605fa8d48adac5d20205ca88f71ee3dec78f1e3c7c6e3212d5172bdd30b669c,0x1b936a6eecf2ce59]) (by decide +kernel))
  have e6:15 = gR.length:=by decide +kernel
  have f7:=S dN (nx:=j5) q6 e6 rfl
  have q7:L dA 7 jy:=(f7 jy (Y jF 77 128 [0xd0a756eb1666657b33332b594a9b5aaad469f59aa599994e7777777777777777777]) (by decide +kernel))
  exact aQ iq q7 (by decide +kernel)
def da:=0x5ff15d5fffff0f0
def d2:List Nat:=[0,1,2,3,4,5]
def g8:List (Nat × Nat × Nat):=[(0,32,33),(1,37,39),(2,0,4),(3,38,46),(4,0,16),(5,0,32)]
theorem ge:Bp da d2 g8:=by decide +kernel
def hD:List aO:=[(0x3333333333333333,8,[0,2,3,4,5],false)]
def gf:List aO:=hD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gg:ag d2 da gf :=
  (show ag d2 da hD from cA (cr (m:=0xa86402) iq j0 (by decide +kernel)) (dT))
def g7:=(IC 16 (BC (JC 16 16 0x4012312018b18816616510831801621611421411221211)) (IC 16 (BC (JC 16 16 0x681871861851841671641471461451441821811631601431)) (BC (JC 16 9 0x8f18e18d18c18a18916b16a1691))))
def iI:=aH gf g7
def g9:Tabs:=((Index.flatten g7).map (bI true gf),[],[],[4,5,13,14,15,16,25,27,32,34,38,39,40,42,44,49],[0,1,2,3,8,9,10,11,33,35,37,46,57,59,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hK:be true d2 da g9 :=
  bn (aX gg (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gF:Cf d2 da g8 g9 41 16 16 iI:=aI ge hK (ak _ _) (by decide +kernel)
def jJ:cP:=K 83 0x6f264e4c9f264e4c9e264 64 682 [0x2040c2040a689e69648e28607de75c6da6585d65544d24503ce34c2ca247185]
def hA:=F Wd 86 ((U 128 73 [0x2ad193054a0]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iH:Lo d2 da 9:=by
  have f8:=S gF (nx:=B []) (nl:=0) (Z da 7) rfl rfl
  have q8:L da 8 hA:=(f8 hA (Y jJ 41 64 [0x65179658ca49a53146107e7ae3b6213185a61ba6bffffffffffd08a8a8432003df5289d76db42f0d375d5cff]) (by decide +kernel))
  exact aQ ge q8 (by decide +kernel)

def raw:Nat:=18014655975591513871
def wit:Circuit:=⟨[⟨.or,[4,1]⟩,⟨.not,[5]⟩,⟨.and,[6,2]⟩,⟨.or,[8,7]⟩,⟨.and,[9,2]⟩,⟨.or,[9,0]⟩,⟨.or,[10,4]⟩,⟨.not,[12]⟩,⟨.and,[5,3]⟩,⟨.or,[14,13]⟩,⟨.and,[15,11]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (g6 raw) 11 :=
  ⟨wit,legal,by decide,eS legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (g6 raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dm (T:=raw) (Tp:=da) (V:=11) (p0:=0) (p1:=4) (p2:=37) (p3:=39)
    (by decide +kernel) (by decide +kernel) ge iH h hlt
end PEqualNP.Outside.V_meta_129047__k11

theorem PEqualNP.Outside.V_meta_129047__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014655975591513871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18014655975591513871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129047__k11.upper, PEqualNP.Outside.V_meta_129047__k11.lower⟩
