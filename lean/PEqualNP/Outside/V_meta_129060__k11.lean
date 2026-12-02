import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129060__k11
open PEqualNP.CircuitLowerBounds
abbrev aA:=BitVec 64
abbrev aL:=Fin 64
def zero:aA:=0
def da:aA:=BitVec.allOnes 64
def eQ (a:aA):aA := ~~~a
def bu (d:Nat) (a b:aA):aA :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def az (a:aA):Prop:=a ≠ zero ∧ a ≠ da
def aB (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def df (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aC {u d} (h:aB u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem ex {u d} (h:aB u d) (a b:aA):bu d a b = bu (df d) b a:=by
  rcases aC h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bu,df,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fD {u d} (h:aB u d):aB u (df d) ∧ df (df d) = d:=by
  rcases aC h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (ao:aA):Nat → Finset aA → Prop
  | 0,S=>S = {ao} ∧ az ao
  | k + 1,S => ∃ (U:Finset aA) (a b:aA) (d:Nat),aB u d ∧ S = insert a (insert b U) ∧
      az a ∧ az b ∧ a ≠ b ∧
      bu d a b ∉ insert a (insert b U) ∧ Live u ao k (insert (bu d a b) U)
theorem Live.stop {u} {ao:aA} (hp:az ao):Live u ao 0 {ao}:=⟨rfl,hp⟩
theorem Live.binary {u} {ao:aA} {k:Nat} {U:Finset aA} {a b:aA} {d:Nat} (hd:aB u d)
    (ha:az a) (hb:az b) (hab:a ≠ b)
    (hfresh:bu d a b ∉ insert a (insert b U)) (tail:Live u ao k (insert (bu d a b) U)) :
    Live u ao (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {ao:aA} {aY : ∀ (k:Nat) (S:Finset aA),Live u ao k S → Prop}
    (stop : ∀ (hp:az ao),aY 0 {ao} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aA} {a b:aA} {d:Nat} (hd:aB u d)
      (ha:az a) (hb:az b) (hab:a ≠ b)
      (hfresh:bu d a b ∉ insert a (insert b U)) (tail:Live u ao k (insert (bu d a b) U)),
      aY k (insert (bu d a b) U) tail →
      aY (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aA} (h:Live u ao k S):aY k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dn {u ao k S} (h:Live u ao k S) : ∀ a ∈ S,az a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fI {u ao k S} (h:Live u ao k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bu d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aL) (a:aA):Bool:=a.getLsbD i.val
private lemma aT (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bh (i):bit i da = true:=by simp only [bit,da,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma ci (i) (a:aA):bit i (eQ a) = !(bit i a):=by simp only [bit,eQ,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bS (i d) (a b:aA):bit i (bu d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bu
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aR {a b:aA} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cl (u:Bool) (a:aA):aA:=if u && bit 0 a then eQ a else a
theorem fN (a:aA):cl false a = a:=rfl
theorem gP (a:aA):bit 0 (cl true a) = false:=by
  cases h:bit 0 a <;> simp only [cl,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,ci,Bool.not_true]
theorem fd {u} {a:aA} (h:bit 0 a = false):cl u a = a:=by simp only [cl,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gj (a:aA):eQ (eQ a) = a:=by simp only [eQ,BitVec.not_not]
theorem ft (a:aA):cl true (eQ a) = cl true a:=by
  cases h:bit 0 a <;> simp only [cl,ci,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gj]
theorem ff {a:aA} (h:az (eQ a)):az a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fg {u} {a:aA} (h:az (cl u a)):az a:=by
  unfold cl at h
  split at h
  · exact ff h
  · exact h
def bP (d:Bool) (a b:aA):=if d then a ||| b else a &&& b
theorem bM (i) (d:Bool) (a b:aA):bit i (bP d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bP,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bP,bit,ite_true,BitVec.getLsbD_or]]
theorem fO (d:Bool) (a b:aA) :
    ∃ e,e < 4 ∧ cl true (bP d a b) = bu e (cl true a) (cl true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aR
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cl,bM,ha,hb,bS,ci,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aA) (g:Gate):aA :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bP false) da
  | .or=>xs.foldr (bP true) zero
  | .not=>eQ (xs.headD zero)
  | _=>zero
def bJ:List Gate → List aA → List aA
  | [],w=>w
  | g :: gs,w=>bJ gs (w ++ [gv w g])
def aK (w:List aA) (v:aA):Prop:=v ∈ w ∨ ¬az v
def cE (u:Bool) (w:List aA) (v:aA):Prop:=aK w (cl u v)
private lemma ey (a:aA) :
    bu 0 a da = a ∧ bu 1 a zero = a ∧
    bu 0 a zero = zero ∧ bu 1 a da = da ∧
    bu 0 a a = a ∧ bu 1 a a = a ∧ bu 2 a a = zero ∧ bu 3 a a = zero ∧ bu 2 a zero = a ∧
    bu 3 zero a = a ∧ bu 2 zero a = zero ∧ bu 3 a zero = zero ∧ bu 0 zero a = zero ∧ bu 1 zero a = a ∧
    bu 0 da a = a ∧ bu 1 da a = da:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aR <;> intro i <;>
    simp only [bS,aT,bh,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gi:eQ zero = da ∧ eQ da = zero:=by decide
private lemma cJ {w:List aA} {a:aA} (h:aK w a) :
    a = zero ∨ a = da ∨ a ∈ w ∧ az a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = da
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cD (u:Bool) (w:List aA) (z:aA):Prop :=
  ∃ d a b,aB u d ∧ a ∈ w ∧ b ∈ w ∧ az a ∧ az b ∧ a ≠ b ∧ z = bu d a b
private lemma fn {u w a b} (d:Nat) (hd:aB u d) (ha:aK w a) (hb:aK w b)
    (no:u = true → a ≠ da ∧ b ≠ da) :
    aK w (bu d a b) ∨ cD u w (bu d a b):=by
  have rz:aK w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aK w da:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=ey a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=ey b
  by_cases he:a = b
  · subst b
    left
    rcases aC hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cJ ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aC hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aC hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cJ hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aC hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aC hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dq (a:aA):cl true a ≠ da:=by
  intro h
  have:=gP a
  rw [h,bh] at this
  exact Bool.noConfusion this
theorem d1 {u w a b} (d:Bool) (ha:cE u w a) (hb:cE u w b) :
    cE u w (bP d a b) ∨ cD u w (cl u (bP d a b)):=by
  cases u
  · have e:bP d a b = bu (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fn (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cE
    simp only [fN] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=fO d a b
    unfold cE
    rw [eq]
    exact fn e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dq a,dq b⟩)
theorem bQ {u w} {v:aA} (h:v = zero ∨ v = da):cE u w v:=by
  refine Or.inr fun hp => ?_
  have:=fg hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cV {u} (w:List aA) (i:Nat):cE u (w.map (cl u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bQ (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gm {w a} (h:cE true w a):cE true w (eQ a):=by
  unfold cE
  rwa [ft]
def aN (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma fZ (u:Bool) (w:List aA) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aN g = false) :
    cE u (w.map (cl u)) (gv w g) ∨ (aN g = false ∧ cD u (w.map (cl u)) (cl u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cE u (w.map (cl u)) ((l.map (fun i=>w.getD i zero)).foldr (bP d) (if d then zero else da)) ∨
      cD u (w.map (cl u)) (cl u ((l.map (fun i=>w.getD i zero)).foldr (bP d) (if d then zero else da))):=by
    have unit (v:aA):bP d v (if d then zero else da) = v:=by
      apply aR
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bM,bh,Bool.and_true];simp only [ite_true,bM,aT,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bQ (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (cV w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact d1 d (cV w i) (cV w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bQ (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gi]))
    | cons i l=>exact gm (cV w i)
private lemma d2 {u ao} {w:List aA} {z:aA} {k S c} (h:Live u ao k S)
    (hz:aK w z ∨ (c = 1 ∧ cD u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u ao k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dn h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bu d a b)
        have ht:Live u ao k (insert (bu d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bu d a b ∉ insert a (insert b U):=by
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
private lemma gq {u ao} (gs:List Gate) (w:List aA)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aN g = false)
    (hp:az ao) (hout:ao ∈ (bJ gs w).map (cl u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aN g) ∧ Live u ao k S ∧ ∀ a ∈ S,a ∈ w.map (cl u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{ao},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=fZ u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aK (w.map (cl u)) (cl u (gv w g)) ∨
        ((if aN g then 0 else 1) = 1 ∧ cD u (w.map (cl u)) (cl u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=d2 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aN g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma fU (i) (w:List aA) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aT _).symm
  | some a=>rfl
private lemma gT (i) (g:Gate) (w:List aA)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,fU]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bh _
    | cons a l ih =>
      change bit i (bP false _ _) = (_ && _)
      rw [bM];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aT _
    | cons a l ih =>
      change bit i (bP true _ _) = (_ || _)
      rw [bM];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (eQ zero) = !false
      rw [ci,aT]
    | cons a l=>exact ci _ _
private lemma ee (gs:List Gate) (i) (w:List aA)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bJ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bJ gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,gT i g w (hg g (List.mem_cons_self ..))]
abbrev ak (R:Type):=R → Bool
def ew {R} (a:ak R):ak R:=fun r => !(a r)
def aw {R} (isOr:Bool) (a b:ak R):ak R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def de {R} (d:Nat) (a b:ak R):ak R :=
  if d = 0 then aw false a b else if d = 1 then aw true a b else
    if d = 2 then aw false a (ew b) else aw false (ew a) b
def ad {R} (a:ak R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bI {R} (a:ak R):Nat:=by
  classical exact if ad a then 1 else 0
noncomputable def dx {R} (xs:List (ak R)):Nat:=(xs.map bI).sum
def A {R} (u:Bool) (gS:List (ak R)) (v:ak R):Prop :=
  v ∈ gS ∨ ad v ∨ (u = true ∧ ew v ∈ gS)
def dO {R} (u:Bool) (gS xs:List (ak R)) := ∀ a ∈ xs,A u gS a
def Reach {R} (u:Bool) (X:List (ak R)):Nat → List (ak R) → Prop
  | 0,b=>b = X
  | p + 1,c => ∃ (op:Bool) (H:List (ak R)) (a b:ak R),Reach u X p H ∧ A u H a ∧
      A u H b ∧ c = aw op a b :: H
theorem Reach.start {R u} {X:List (ak R)}:Reach u X 0 X:=rfl
theorem Reach.two {R u} {X:List (ak R)} {p H a b} (op:Bool) (h:Reach u X p H)
    (ha:A u H a) (hb:A u H b):Reach u X (p + 1) (aw op a b :: H) :=
  ⟨op,H,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {X:List (ak R)} {aY : ∀ p H,Reach u X p H → Prop}
    (start:aY 0 X Reach.start)
    (two : ∀ {p H a b} (op:Bool) (h:Reach u X p H) (ha:A u H a)
      (hb:A u H b),aY p H h →
      aY (p + 1) (aw op a b :: H) (Reach.two op h ha hb))
    {p H} (h:Reach u X p H):aY p H h:=by
  induction p generalizing H with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,H,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def ay {α:Type} (j0:Bool) (x:α) (xs:List α):=if j0 then x :: xs else xs
def Run {R} (u:Bool) (bo:ak R):Nat → List (ak R) → Prop
  | 0,zs=>List.Perm [bo] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ak R) (ab:List (ak R)),aB u op ∧ (a :: b :: ab).Perm zs ∧
      Run u bo s (de op a b :: ay ka a (ay kb b ab))
theorem Run.stop {R u} {bo:ak R}:Run u bo 0 [bo]:=List.Perm.refl _
theorem Run.perm {R u} {bo:ak R} {s:Nat} {xs zs:List (ak R)} (p:xs.Perm zs)
    (h:Run u bo s xs):Run u bo s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ab,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ab,hd,q.trans p,h⟩
theorem Run.two {R u} {bo:ak R} {s:Nat} {a b:ak R} {ab:List (ak R)} (op:Nat) (hd:aB u op) (ka kb:Bool)
    (h:Run u bo s (de op a b :: ay ka a (ay kb b ab))):Run u bo (s + 1) (a :: b :: ab) :=
  ⟨op,ka,kb,a,b,ab,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bo:ak R} {aY : ∀ s ws,Run u bo s ws → Prop}
    (stop:aY 0 [bo] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bo s xs),aY s xs h → aY s zs (Run.perm p h))
    (two : ∀ {s a b ab} (op:Nat) (hd:aB u op) (ka kb:Bool) (h:Run u bo s (de op a b :: ay ka a (ay kb b ab))),
      aY s _ h → aY (s + 1) (a :: b :: ab) (Run.two op hd ka kb h))
    {s ws} (h:Run u bo s ws):aY s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ab,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cf {R} (a:ak R) (xs):dx (a :: xs) = bI a + dx xs:=by simp only [dx,List.map_cons,List.sum_cons]
theorem dY {R} (a:ak R) (xs) (k:Bool):dx xs ≤ dx (ay k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bK {R} {a:ak R} (h:ad a):ad (ew a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cd {R} (a:ak R):ew (ew a) = a:=by funext r;simp only [ew,Bool.not_not]
theorem ez {R} (a:ak R):bI (ew a) = bI a:=by
  have:ad (ew a) ↔ ad a:=⟨fun h=>cd a ▸ bK h,bK⟩
  by_cases h:ad a
  · simp only [bI,h,this.mpr h,ite_true]
  · simp only [bI,h,show ¬ad (ew a) from fun x=>h (this.mp x),ite_false]
theorem bt {R u} {H:List (ak R)} {a} (hu:u = true) (h:A u H a):A u H (ew a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cd a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bK h))
  · exact Or.inl h
theorem dS {R} {a b:ak R} (op) (h:ad a) (g:ad b):ad (aw op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dT {R u} (op) {a b:ak R} {H}
    (h:ad a ∨ ad b) (ha:A u H a) (hb:A u H b):A u H (aw op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aw,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [aw,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [aw,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aw,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [aw,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [aw,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [aw,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [aw,ite_true,Bool.or_true]⟩)
theorem bf {R u} {H v} (w:ak R) (h:A u H v):A u (w :: H) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem eS {R u} (X:List (ak R)) {p H a b} (op) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q aj,Reach u X q aj ∧ A u aj (aw op a b) ∧
      (∀ v,A u H v → A u aj v) ∧ q + bI a + bI b ≤ p + 1 + bI (aw op a b):=by
  classical
  by_cases c:ad a ∨ ad b
  · refine ⟨p,H,hp,dT op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ad a <;> by_cases cb:ad b
    · simp only [bI,ca,cb,dS op ca cb,ite_true];omega
    · simp only [bI,ca,cb,ite_true,ite_false];omega
    · simp only [bI,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ad a:=fun h=>c (Or.inl h)
    have cb : ¬ad b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bf _ h,?_⟩
    simp only [bI,ca,cb,ite_false];omega
theorem dE {R u} {H:List (ak R)} {d a b} (hd:aB u d) (ha:A u H a) (hb:A u H b) :
    ∃ op x y,de d a b = aw op x y ∧ A u H x ∧ A u H y ∧ bI x = bI a ∧ bI y = bI b:=by
  rcases aC hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,ew b,rfl,ha,bt hu hb,rfl,ez b⟩
  · exact ⟨false,ew a,b,rfl,bt hu ha,hb,ez a,rfl⟩
theorem eA {R u} (X:List (ak R)) {p H a b} (d) (hd:aB u d) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q aj,Reach u X q aj ∧ A u aj (de d a b) ∧
      (∀ v,A u H v → A u aj v) ∧ q + bI a + bI b ≤ p + 1 + bI (de d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dE hd ha hb
  rw [e,← cx,← cy]
  exact eS X op hp hx hy
theorem cY {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ ay k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dl {R u} {bo:ak R} (nc : ¬ad bo) {s ws}
    (h:Run u bo s ws) (X:List (ak R)) {p H}
    (hp:Reach u X p H) (hs:dO u H ws) :
    ∃ q aj,Reach u X q aj ∧ A u aj bo ∧ q + dx ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p H with
  | stop=>exact ⟨p,H,hp,hs _ (List.mem_cons_self ..),by simp only [dx,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bI,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have f0:dO u H _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp f0
    exact ⟨q,W,hW,hv,by simpa only [dx,← (eq.map bI).sum_eq] using hl⟩
  | @two s a b ab op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eA X op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dO u T (de op a b :: ay ka a (ay kb b ab)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases cY hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (cY hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dv:=dY a (ay kb b ab) ka
    have hlen' := dY b ab kb
    rw [cf] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cf,cf]
    omega
def O (a:aA):ak aL:=fun r=>bit r a
def bH (f:ak aL):aA:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bd (f:ak aL) (r:aL):bit r (bH f) = f r:=by
  simp only [bit,bH,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cc (v:aA):bH (O v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bd (O v) ⟨j,hj⟩
theorem dU (f:ak aL):O (bH f) = f:=by funext r;exact bd f r
theorem gQ (a:aA):O (eQ a) = ew (O a):=by funext r;exact ci _ _
theorem fu (d:Nat) (a b:aA):O (bu d a b) = de d (O a) (O b):=by
  funext r;simp only [O,bS,de];split_ifs <;> rfl
theorem eE {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (ay d a l).map f = ay d (f a) (l.map f):=by cases d <;> rfl
theorem cA {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(ay k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cW (k:Bool) (a:aA) (l:List aA) :
    (ay k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bT (a b:aA) (U:Finset aA) :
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
theorem eC {u} {T:aA} {k S} (h:Live u T k S) (v:List aA)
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
    let mid:=ay kb b ab
    let tail:=ay ka a mid
    have er:ab.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ab:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ab:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ab.Nodup:=Finset.nodup_toList _
    have bm:=cA kb b ab hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,ay];rw [h];exact ar
      · dsimp only [mid,ay];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cA ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (ay ka a (ay kb b ab)).toFinset = U
      rw [cW,cW,er]
      exact bT a b U
    have hf:bu d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bu d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bu d a b :: ay ka a (ay kb b ab)).map O) at progress
    rw [List.map_cons,eE,eE,fu] at progress
    have perm:(a :: b :: ab).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem fQ (f:ak aL):bH (ew f) = eQ (bH f):=by
  rw [← cc (eQ (bH f)),gQ,dU]
theorem eN (d:Bool) (f g:ak aL):bH (aw d f g) = bP d (bH f) (bH g):=by
  apply aR;intro r;rw [bd,bM,bd,bd];cases d <;> rfl
theorem bX {u} {H:List (ak aL)} {a} (h:A u H a) :
    cE u ((H.map bH).map (cl u)) (bH a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bQ
    cases b
    · exact Or.inl (aR fun i=>(bd _ i).trans (aT i).symm)
    · exact Or.inr (aR fun i=>(bd _ i).trans (bh i).symm)
  · have:=fQ a
    refine Or.inl ?_
    rw [← ft,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dM {u} {X:List (ak aL)} {p H}
    (h:Reach u X p H) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (H.map bH).map (cl u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (X.map bH).map (cl u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p H a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eN] at sub
    have rep:=d1 d (bX ha) (bX hb)
    obtain ⟨k',S',hk,run',sub'⟩:=d2 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aQ (a:aA):Bool := !(bit 0 a)
theorem fs {u} {w:List aA} (h:w.all aQ = true):w.map (cl u) = w:=by
  have e:w.map (cl u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fd (by have hw:=List.all_eq_true.mp h a ha;simp only [aQ,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fh {u} {X:List aA} {p H T} (hp:az T) (nT:aQ T = true) (nR:X.all aQ = true)
    (h:Reach u (X.map O) p H) (hit:A u H (O T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ X:=by
  have hm:=bX hit
  rw [cc] at hm
  unfold cE at hm
  rw [fd (by simp only [aQ,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dM h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(X.map O).map bH = X:=by simp only [List.map_map,Function.comp_def,cc,List.map_id']
  rw [e,fs nR] at hs
  exact hs
theorem bF {u T k S} (h:Live u T k S) {r s:aL}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bS,bS,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem c8 {u T k S} (h:Live u T k S) (X:List aA) (a:aA)
    (sub : ∀ v ∈ S,v ∈ X) (r s:aL) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ X,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bF h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cG {u T k S} (h:Live u T k S) (none:u = false) {r s:aL}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bS] at hp hn
      subst none
      rcases aC hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def g0 (u:Bool) (X:List aA) (T:aA) (L:Nat):Prop :=
  ∀ p H,Reach u (X.map O) p H → A u H (O T) → L ≤ p
def ac (u:Bool) (T:aA) (cap:Nat) (S:Finset aA):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def db (T:aA) (X:List aA) (a:aA):Prop :=
  ∃ r s:aL,bit r T ≠ bit s T ∧ ∀ v ∈ X,v ≠ a → bit r v = bit s v
theorem dg {u X T L} (hp:az T) (nT:aQ T = true) (nR:X.all aQ = true)
    (essential : ∀ a ∈ X,db T X a)
    (noRun:ac u T L X.toFinset):g0 u X T (L + 1):=by
  intro p H h ha
  obtain ⟨k,S,hk,run,hs⟩:=fh hp nT nR h ha
  have he:X.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact c8 run X a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bO {v:aA} (hv:az v) : ¬ad (O v):=by
  rintro ⟨b,h⟩
  have hr:cE false [] v:=by
    apply bQ
    cases b
    · exact Or.inl (aR fun i=>(congrFun h i).trans (aT i).symm)
    · exact Or.inr (aR fun i=>(congrFun h i).trans (bh i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aA:=BitVec.ofNat 64 a
def bv:Nat:=18446744073709551615
def ep (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fm (w p:Nat):ep w p = w.testBit p:=by
  unfold ep
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def es (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem al (r:aL) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem ap (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bw (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cr (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem gO {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bV (w p:Nat):es w (Nat.pow 2 p) = w.testBit p:=by
  unfold es
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [ap,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [ap,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [gO hnz];rfl
theorem fS (o a b:Nat):W (nb o a b) = bu o (W a) (W b):=by
  apply aR;intro r;rw [bS,al,al,al]
  by_cases h0:o = 0
  · subst h0;exact ap a b _
  by_cases h1:o = 1
  · subst h1;exact bw a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cr,ap];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [gO h0,gO h1,gO h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cr,ap];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem fV (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aB u e ∧ ∀ a b,bu o a b = bu e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bu,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem g9:W bv = da:=by
  apply aR;intro r;rw [al,bh];revert r;decide +kernel
theorem g1 {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def aZ (R:List Nat):List aA:=R.map fun i=>W (xN i)
def fy (u:Bool) (R:List Nat) (T L:Nat):Prop:=g0 u (aZ R) (W T) L
def bg (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (aZ R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev iq (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aQ (W T) = true ∧ (aZ R).Nodup ∧ (aZ R).all aQ = true ∧
  (∀ a ∈ aZ R,db (W T) (aZ R) a) ∧ az (W T)
theorem bL {T R E} (h:bg T R E = true):iq T R:=by
  simp only [bg,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ aZ R,db (W T) (aZ R) a:=by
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
  · have:bit 0 (W T) = false:=(al 0 T).trans h0;simp only [aQ,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(al 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aQ,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aT,aT] at hd;exact hd rfl
      · intro hh;rw [hh,bh,bh] at hd;exact hd rfl
theorem iv {u T R E K} (hB:bg T R E = true) (h:ac u (W T) K (aZ R).toFinset) :
    fy u R T (K + 1):=by
  have b:=bL hB
  exact dg b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem d6 : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aU (ws:List aA) (a b:aA) (d:Nat) (ka kb:Bool):List aA :=
  bu d a b :: ay ka a (ay kb b ((ws.erase a).erase b))
theorem dW {l:List aA} (h:l.Nodup) (a:aA):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fC {u} {T:aA} {cap:Nat} {ws:List aA} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aB u d → ∀ ka kb,a ≠ b → bu d a b ∉ ws →
      az (bu d a b) → (aU ws a b d ka kb).length ≤ cap →
      ac u T (cap - 1) (aU ws a b d ka kb).toFinset) :
    ac u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bu d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dn tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ab:=(ws.erase a).erase b
    have er:ab.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ab = (ws.erase a).erase b by rfl,dW (hn.erase _) b,dW hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(ay ka a (ay kb b ab)).toFinset = U:=by
      rw [cW,cW,er,he,her]
      exact bT a b U
    have rn:ab.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ab:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ab:=(hn.erase a).not_mem_erase
    have nk:=cA kb b ab rn br
    have ax:a ∉ ay kb b ab:=by cases hkb:kb;exact ar;simp only [ay,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aU ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cA ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aU ws a b d ka kb).toFinset = insert (bu d a b) U:=by
      change (bu d a b :: ay ka a (ay kb b ab)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fI tail
    have len:(aU ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def el (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bz (ab:List Nat) (a b z:Nat) (ka kb:Bool):List aA:=W z :: ay ka (W a) (ay kb (W b) (ab.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aX (ab:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ab else ab) else bif kb then b :: ab else ab)
theorem dG (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aX ab a b z ka kb).map W).toFinset = (bz ab a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aX,bz,ay,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem eW (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aX ab a b z ka kb).length = (bz ab a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aX,bz,ay,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem eX {ab:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aX ab a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ab:=by
  cases ka <;> cases kb <;> simp only [aX,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fH {ab:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bz ab a b z ka kb).Nodup) :
    ((aX ab a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aX ab a b z ka kb).map W).toFinset.card = (bz ab a b z ka kb).length:=by
    rw [dG,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,eW]
def jv:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>jv xs n
theorem ek : ∀ {l:List α} {n:Nat} {x:α},jv l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (ek h)
def hA:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && hA (y :: l)
theorem fT {l:List Nat} (h:hA l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [hA,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [hA,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fA {l:List Nat} (h:hA l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=fT h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>g1 (h2 x hx) (h2 y hy) e⟩
def dc (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ac u (W T) k (s.map W).toFinset
theorem eR (u T k):dc u T k []:=fun _ h=>by cases h
private lemma be {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ da) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bv || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bv || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact g9))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aO {u R T E K W'} (hB:bg T R E = true) (hI:dc u T K W')
    (h:W'.contains (R.map xN) = true):fy u R T (K + 1):=by
  apply iv hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [aZ,List.map_map,Function.comp_def] using this
def I {R S:Type} (rows:S → R) (a:ak R):ak S:=fun r=>a (rows r)
theorem dV {R S:Type} (rows:S → R) (k:Bool) (a:ak R) (ws) :
    (ay k a ws).map (I rows) = ay k (I rows a) (ws.map (I rows)):=by cases k <;> rfl
theorem cK {R S:Type} (rows:S → R) (d) (a b:ak R) :
    I rows (de d a b) = de d (I rows a) (I rows b):=by unfold de;split_ifs <;> rfl
theorem em {R S:Type} {u} (rows:S → R) {bo s ws} (h:Run u bo s ws) :
    Run u (I rows bo) s (ws.map (I rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dV,cK] at ih ⊢;exact Run.two op hd ka kb ih
theorem dz {R S:Type} {u} (rows:S → R) {bo s ws} (h:Run u bo s ws)
    (nc : ¬ad (I rows bo)) {X:List (ak S)} {p H L}
    (hp:Reach u X p H) (hs:dO u H (ws.map (I rows)))
    (hl : ∀ q bs,Reach u X q bs → A u bs (I rows bo) → L ≤ q) :
    L + dx (ws.map (I rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dl nc (em rows h) X hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aM:=Nat × Nat × List Nat × Bool
def cv (u:Bool) (R:List Nat) (T:Nat) (s:aM):Prop :=
  (∃ (f:aL → aL) (X:List aA),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ aZ R,A u (X.map O) (I f (O a))) ∧
    ¬ad (I f (O (W T))) ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def eL (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eL d l)
def eY (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>eY u (bif el u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eB (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aL → aL) (v:Nat):ak aL:=I f (O (W v))
def PS (u:Bool) (f:aL → aL) (H:List (ak aL)) (P:List Nat):Prop := ∀ v ∈ P,A u H (RF f v)
theorem cq (f:aL → aL) (v:Nat) (r:aL):RF f v r = v.testBit (f r).val:=al _ _
theorem dB {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [al] at h;rw [cq,cq]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem en {f:aL → aL}:RF f 0 = fun _=>false:=by funext r;rw [cq];exact Nat.zero_testBit _
theorem gn {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fk {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = ew (RF f m):=by
  funext r;have h:=dom r;rw [al] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cq,cq]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem fX {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bI (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ad (RF f v):=by
      rw [← dB dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,en];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gn dom];exact ⟨true,rfl⟩
    simp only [bI,c,↓reduceIte];exact Nat.le_refl 1
theorem ir {u} {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P v} (hP:PS u f H P)
    (h:av u d P v = true):A u H (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dB dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,en];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gn dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fk dom] at e
    have e' := bt hu e;rwa [cd] at e'
theorem gk {u} {f:aL → aL} {X H p P} (o a b:Nat) (ho:el u o = true) (hr:Reach u X p H) (hP:PS u f H P)
    (ha:A u H (RF f a)) (hb:A u H (RF f b)) :
    ∃ aj,Reach u X (p + 1) aj ∧ PS u f aj P ∧ A u aj (RF f (nb o a b)) ∧ ∀ v,A u H v → A u aj v:=by
  obtain ⟨e,he,heq⟩:=fV u o ho
  have hn:RF f (nb o a b) = de e (RF f a) (RF f b):=by unfold RF;rw [fS,heq,fu,cK]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dE (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bf _ (hP v hv),?_,fun v hv=>bf _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fp {u} {f:aL → aL} {H P} (hP:PS u f H P) (i:Nat):A u H (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,en⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem fJ {u} {f:aL → aL} {X} (cs:List (Nat × Nat × Nat)) {H p P} (hr:Reach u X p H)
    (hP:PS u f H P) : ∃ aj,Reach u X (p + cs.length) aj ∧ PS u f aj (eY u P cs):=by
  induction cs generalizing H p P with
  | nil=>exact ⟨H,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aj,Reach u X (p + 1) aj ∧ PS u f aj (bif el u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:el u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bf _ (hP v hv)⟩
      · obtain ⟨aj,h1,h2,h3,_⟩:=gk c.1 _ _ ho hr hP (fp hP c.2.1) (fp hP c.2.2)
        refine ⟨aj,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aj,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bN:=Nat × Nat × Nat × List Nat
def cw (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cw u d m)
def cj (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cj u d P vs (Nat.add acc 1)
    else if avD u d P m then cj u d P vs acc
    else none
def dm (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ec (u:Bool) (k:Nat) (ab:List Nat) (a b z:Nat) (ka kb:Bool) (c:bN):Bool :=
  match cj u c.1 c.2.2.2 ab 0 with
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
theorem cM {u} {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u H (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact ir dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cw u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dB dom v]
    unfold cw at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fk dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bt hn.1 got
      rwa [cd] at out
    · exact got
theorem cN {u} {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) :
    ∀ (l:List Nat) (acc s0:Nat),cj u d P l acc = some s0 →
      (∀ v ∈ l,A u H (RF f v)) ∧ acc + eL d l = s0
  | [],acc,s0,h=>by
    simp only [cj,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eL,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cj at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cN dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cM dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eL d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cN dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cM dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eL d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem gX {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eL d l ≤ dx (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cf];exact Nat.add_le_add (fX dom v) ih
theorem dX {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ak aL)) :
    dm d ka a + dx l ≤ dx (ay ka (RF f a) l):=by
  cases ka
  · simp only [dm,ay,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (fX dom a) _
theorem fr (f:aL → aL) (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bz ab a b z ka kb).map O).map (I f) =
      RF f z :: ay ka (RF f a) (ay kb (RF f b) (ab.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bz,ay,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gp (u:Bool) (_R:List Nat) (T:Nat) (c:bN):Prop :=
  ∃ (f:aL → aL) (X:List aA) (H:List (ak aL)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ad (I f (O (W T))) ∧ Reach u (X.map O) c.2.2.1 H ∧ PS u f H c.2.2.2 ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → c.2.1 ≤ p
theorem fB {u R T c k ab a b o ka kb} (hc:gp u R T c) (ho:el u o = true)
    (nd:(bz ab a b (nb o a b) ka kb).Nodup)
    (h:ec u k ab a b (nb o a b) ka kb c = true) :
    ac u (W T) k (bz ab a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,X,H,dom,nc,hr,hP,lo⟩:=hc
  unfold ec at h
  cases hr0:cj u c.1 c.2.2.2 ab 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cN dom hP ab 0 s0 hr0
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
        (eL c.1 ab + cn c.1 (nb o a b)) + (dm c.1 ka a + dm c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dm c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dm c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (X.map O) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u H v → A u bank' v) ∧
        k + q < c.2.1 + ((eL c.1 ab + cn c.1 (nb o a b)) + (dm c.1 ka a + dm c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aj,n1,n2,n3,n4⟩:=gk o a b ho hr hP (cM dom hP ha') (cM dom hP hb')
        refine ⟨_,aj,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,H,hr,hP,cM dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dO u bank' (((bz ab a b (nb o a b) ka kb).map O).map (I f)):=by
      rw [fr]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ ay kb (RF f b) (ab.map (RF f)),A u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cM dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cM dom r2 (hka rfl)
        · exact kb' v hv
    have cR:=dz f (eC run _ nd rfl) nc r1 supp lo
    rw [fr,cf] at cR
    have m1:=dX dom ka a (ay kb (RF f b) (ab.map (RF f)))
    have m2:=dX dom kb b (ab.map (RF f))
    have m3:=gX dom ab
    have m4:=fX dom (nb o a b)
    omega
def bG (u:Bool) (Z:List aM) (c:Nat × List (Nat × Nat × Nat)):bN :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(eY u (eB s.1 s.2.2.1) c.2).map (cw u s.1))
theorem ed {u d} {f:aL → aL} {H P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f H P):PS u f H (P.map (cw u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cw
  dsimp only
  split
  · rename_i hn
    rw [fk dom]
    simp only [Bool.and_eq_true] at hn
    exact bt hn.1 (hP x hx)
  · exact hP x hx
theorem aV {u R T} {Z:List aM} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cv u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bG u Z),gp u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,X,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (X.map O) (eB (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dB dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨H,b1,b2⟩:=fJ q.2 (Reach.start (u:=u) (X:=X.map O)) ps
  exact ⟨f,X,H,dom,nc,by simpa only [bG,Nat.zero_add] using b1,
    by simpa only [bG] using ed dom b2,lo⟩
def bn (f:aL → aL) (a:aA):=bH fun r=>bit (f r) a
theorem aS (f:aL → aL) (a:aA) (r:aL):bit r (bn f a) = bit (f r) a:=bd _ _
theorem fi (f:aL → aL) (d:Nat) (a b:aA):bn f (bu d a b) = bu d (bn f a) (bn f b):=by
  apply aR;intro r;simp only [aS,bS]
theorem fj (f:aL → aL) (onto:Function.Surjective f):Function.Injective (bn f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aS,aS,hr] at he
  exact he
theorem dj (f:aL → aL):bn f zero = zero ∧ bn f da = da:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aS f zero ⟨j,hj⟩).trans ((aT _).trans (aT ⟨j,hj⟩).symm)
  · exact (aS f da ⟨j,hj⟩).trans ((bh _).trans (bh ⟨j,hj⟩).symm)
theorem eD {u T k S} (h:Live u T k S) (f:aL → aL) (onto:Function.Surjective f) :
    Live u (bn f T) k (S.image (bn f)):=by
  have inj:=fj f onto
  obtain ⟨fz,fo⟩:=dj f
  have pp (v) (p:az v):az (bn f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bn f (bu d a b) ∉ (insert a (insert b U)).image (bn f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fi] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gt:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gu:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def it:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def c9:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def ch (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (it i)) (Nat.land v (gt i) <<< c9 i)) (Nat.land v (gu i) >>> c9 i)
def fw (i:Nat) (r:aL):aL :=
  if (gt i).testBit r.val then Fin.ofNat 64 (r.val + c9 i) else
    if (gu i).testBit r.val then Fin.ofNat 64 (r.val - c9 i) else r
def d5 (i:Nat) (r:aL):Prop :=
  ((it i).testBit r.val = true ∧ (fw i r).val = r.val ∧ (decide (c9 i ≤ r.val) && (gt i).testBit (r.val - c9 i)) = false ∧ (gu i).testBit (c9 i + r.val) = false) ∨
  ((it i).testBit r.val = false ∧ c9 i ≤ r.val ∧ (fw i r).val = r.val - c9 i ∧ (gt i).testBit (r.val - c9 i) = true ∧ (gu i).testBit (c9 i + r.val) = false) ∨
  ((it i).testBit r.val = false ∧ (fw i r).val = c9 i + r.val ∧ (decide (c9 i ≤ r.val) && (gt i).testBit (r.val - c9 i)) = false ∧ (gu i).testBit (c9 i + r.val) = true)
theorem cO : ∀ (i:Fin 5) (r:aL),d5 i.val r ∧ fw i.val (fw i.val r) = r:=by
  unfold d5;decide +kernel
theorem dC (i:Nat) (hi:i < 5) (v:Nat):W (ch i v) = bn (fw i) (W v):=by
  apply aR;intro r;rw [al,aS,al]
  have e:(ch i v).testBit r.val = (((v.testBit r.val && (it i).testBit r.val) ||
      (decide (c9 i ≤ r.val) && (v.testBit (r.val - c9 i) && (gt i).testBit (r.val - c9 i)))) ||
      (v.testBit (c9 i + r.val) && (gu i).testBit (c9 i + r.val))):=by
    have s1:((Nat.land v (gt i) <<< c9 i).testBit r.val) =
        (decide (c9 i ≤ r.val) && (Nat.land v (gt i)).testBit (r.val - c9 i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gt i))
    have s2:((Nat.land v (gu i) >>> c9 i).testBit r.val) =
        (Nat.land v (gu i)).testBit (c9 i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gu i))
    unfold ch;rw [bw,bw,s1,s2,ap,ap,ap]
  rw [e]
  rcases (cO ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fw i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (c9 i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fw i r).val = r.val - c9 i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fw i r).val = c9 i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (c9 i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bC (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>ch i v) v
theorem d0 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bC l a) = W (bC l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (ch i a) = W (ch i b):=d0 l hl' h
    rw [dC i hi a,dC i hi b] at e
    apply aR;intro r
    have e' := congrArg (bit (fw i r)) e
    rw [aS,aS,(cO ⟨i,hi⟩ r).2] at e'
    exact e'
def eM (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bC l T) T
theorem fe {u T k} (l:List Nat) (hT:eM T l = true) (s:List Nat)
    (h:ac u (W T) k ((s.map (bC l)).map W).toFinset):ac u (W T) k (s.map W).toFinset:=by
  simp only [eM,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ac u (W (bC l T)) k ((s.map (bC l)).map W).toFinset),
      ac u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bC [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ac u (W (ch i T)) k ((s.map (ch i)).map W).toFinset:=by
        apply ih hl' (ch i T) (s.map (ch i))
        have e1:(s.map (ch i)).map (bC l) = s.map (bC (i :: l)):=by rw [List.map_map];rfl
        have e2:bC l (ch i T) = bC (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fw i):=fun r=>⟨fw i r,(cO ⟨i,hi⟩ r).2⟩
      have r2:=eD run (fw i) onto
      rw [← dC i hi T] at r2
      apply hs' k' hk
      have e:((s.map (ch i)).map W).toFinset = (s.map W).toFinset.image (bn (fw i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dC i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev jy:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev fR:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bA (q:jy):fR :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def iu (T:Nat) (q:jy):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  ep T q.1 && ep T q.2.2.2.1 && ep T q.2.2.2.2.2 &&
  !(ep T q.2.1) && !(ep T q.2.2.1) && !(ep T q.2.2.2.2.1)
theorem cF (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
theorem dD (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq;intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=cF (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bU {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bD (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dD b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem ds {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem d8 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [ap,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dt {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← d8 hv]
  rw [bD,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bE {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
def aP (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aP N m) (Nat.pow 2 N))
theorem cZ (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aP N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aP,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=cZ N m x hx
    change x * (1 + aP N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aP N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aP N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aP N m * x * 2 ^ N < 2 ^ N + aP N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aP N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aP N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aP N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c6 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aP N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aP N (m + 1)) = 2 ^ N * Nat.mul x (aP N m) + x:=by
      change x * (1 + aP N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aP N m)]
      rw [Nat.mul_comm (aP N m) x,Nat.mul_comm (x * aP N m) (2 ^ N)]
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
      exact c6 N m x hx i' j (by omega) hj
def bk (bR aW:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif es w m then bR else 0) (Nat.mul (bk bR aW w ms) aW)
theorem eH (N w:Nat) : ∀ P:List Nat,
    bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bk,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eH N w ps
    simp only [List.map_cons,bk,List.length_cons,Nat.succ_mul,bV]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eI (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bk,bw,bV]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have f0:i' * N + N + j - N = i' * N + j:=by omega
      rw [f0]
      exact eI N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def an (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif es w m then 1 else 0) (Nat.mul (an w ms) 2)
theorem cp (w:Nat) : ∀ Q:List Nat,an w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,an,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cp w qs
    simp only [List.map_cons,an,List.length_cons,Nat.pow_succ,bV]
    change ((bif w.testBit q then 1 else 0) ||| (an w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dr (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (an w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,an,bw,bV]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (an w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (an w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show an w (qs.map (Nat.pow 2)) * 2 = an w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (an w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show an w (qs.map (Nat.pow 2)) * 2 = an w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dr w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dH {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ac uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bE hlt hne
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cG run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [al];exact hpi.2) (by rw [al];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [al] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bF run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [al,al,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [al,al];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dh:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dh fuel mid (xs.take mid)) (dh fuel (Nat.sub n mid) (xs.drop mid))
def bq (l:List α):Index α:=dh 16 l.length l
def cU:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>jv xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cU l i else cU r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cH {et:Index α} {i:Nat} {x:α} (h:cU et i = some x) :
    x ∈ Index.flatten et:=by
  induction et generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact ek h
    | inr mid =>
      simp only [cU] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bN × List jy × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bN:=t.1
def Tabs.kws (t:Tabs):List jy:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ef (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bN) (_kwms:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ab:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cU cuts i with
    | some c=>ec u k ab a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match jv perms (Nat.div d nl),cU nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aX ab a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bC l w) s))
    | _,_=>false
def aH:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aH ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cS (u:Bool) (aq k rlen n0 n1 nl:Nat) (cuts:Index bN) (aE:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D au:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aq) then some hs
  else match hs with
    | h :: hs' => if ef u k n0 n1 nl cuts aE perms nx (D ++ au) a b z ka kb h then some hs' else none
    | []=>none
def aI (u:Bool) (aq k rlen n0 n1 nl:Nat) (cuts:Index bN) (aE:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cI dA ag kz:Nat) (D au hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ag kz
  match cS u aq k rlen n0 n1 nl cuts aE perms nx D au a b z true true (Nat.lor m0 (Nat.lor cI dA)) hs with
  | none=>none
  | some hs1 =>
  match cS u aq k rlen n0 n1 nl cuts aE perms nx D au a b z true false (Nat.lor m0 cI) hs1 with
  | none=>none
  | some hs2 =>
  match cS u aq k rlen n0 n1 nl cuts aE perms nx D au a b z false true (Nat.lor m0 dA) hs2 with
  | none=>none
  | some hs3 =>
  cS u aq k rlen n0 n1 nl cuts aE perms nx D au a b z false false m0 hs3
def bB (u:Bool) (aq k rlen n0 n1 nl:Nat) (cuts:Index bN) (aE:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cI b ub vb dA ag:Nat) (D au hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bv || mem1 z0 s then some hs
      else aI true aq k rlen n0 n1 nl cuts aE perms nx a b z0 cI dA ag (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D au hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bv || mem1 z1 s then some hs1
      else aI true aq k rlen n0 n1 nl cuts aE perms nx a b z1 cI dA ag (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D au hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bv || mem1 z2 s then some hs2
      else aI true aq k rlen n0 n1 nl cuts aE perms nx a b z2 cI dA ag (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D au hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bv || mem1 z3 s then some hs3
    else aI true aq k rlen n0 n1 nl cuts aE perms nx a b z3 cI dA ag (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D au hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bv || mem1 z0 s then some hs
      else aI false aq k rlen n0 n1 nl cuts aE perms nx a b z0 cI dA ag (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D au hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bv || mem1 z1 s then some hs1
    else aI false aq k rlen n0 n1 nl cuts aE perms nx a b z1 cI dA ag (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D au hs1
def eU (u:Bool) (aq k rlen n0 n1 nl:Nat) (cuts:Index bN) (aE:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cI:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dA) :: bs,_ :: au,_ :: sfs,aJ,hs =>
    let gV:=match sfs with | x :: _=>x | []=>0
    let ag:=Nat.lor aJ gV
    match bB u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI b ub vb dA ag D au hs with
    | none=>none
    | some hs' => eU u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI (b :: D) bs au sfs (Nat.lor aJ dA) hs'
  | _,_,_,_,hs=>some hs
def fF (u:Bool) (aq k rlen n0 n1 nl:Nat) (cuts:Index bN) (aE:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cI) :: as,_ :: asWs,_ :: sfs,aJ,hs =>
    match eU u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI D as asWs sfs aJ hs with
    | none=>none
    | some hs' => fF u aq k rlen n0 n1 nl cuts aE perms nx s (a :: D) as asWs sfs (Nat.lor aJ cI) hs'
  | _,_,_,_,hs=>some hs
def iw (u:Bool) (bR aW ck aq:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bk bR aW w PM
  let vw:=Nat.mul (an w QM) ck
  let vw' := bif u then vw else Nat.sub aq vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def gW (u:Bool) (T:Nat) (k n0 n1 nl bR aW ck aq:Nat) (PM QM:List Nat)
    (cuts:Index bN) (aE:Index fR)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(hA s && !(mem1 T s)) then none
  else
    let cL:=s.map (iw u bR aW ck aq PM QM)
    fF u aq k (s.length - 2) n0 n1 nl cuts aE perms nx s [] cL s (aH cL) 0 hs
def ce (u:Bool) (T k n0 n1 nl bR aW ck aq:Nat) (PM QM:List Nat)
    (cuts:Index bN) (aE:Index fR) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match gW u T k n0 n1 nl bR aW ck aq PM QM cuts aE perms nx s hs with
    | none=>false
    | some hs' => ce u T k n0 n1 nl bR aW ck aq PM QM cuts aE perms nx ss hs'
abbrev bc (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gp u R T c) ∧ t.kws.all (iu T) = true ∧ t.perms.all (eM T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dP (T:Nat) (t:Tabs):Bool :=
  t.kws.all (iu T) && t.perms.all (eM T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ep T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ep T n))
theorem bj {u R T t} (hc : ∀ c ∈ t.cuts,gp u R T c) (h:dP T t = true):bc u R T t:=by
  simp only [dP,fm,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem eV {u R T t k aj o ab a b ja jb i} {ct:Index bN} {nx:Index (List Nat)} (ht:bc u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ s ∈ aj,ac u (W T) k (s.map W).toFinset)
    (ho4:el u o = true) (nk:(bz ab a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aX ab a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ef u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx ab a b (nb o a b) ja jb i = true) :
    ac u (W T) k (bz ab a b (nb o a b) ja jb).toFinset:=by
  unfold ef at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:jv t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cU nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dv,hall0⟩:=hi
        have hall : ∀ x ∈ aX ab a b (nb o a b) ja jb,mem1 (bC l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (ek hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eM,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dG]
        apply fe l hsym
        have f0:(((aX ab a b (nb o a b) ja jb).map (bC l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aX ab a b (nb o a b) ja jb).map (bC l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bC l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d0 l hlt5 he⟩
          exact hgen _ (fH nk)
        have hcard:(s.map W).toFinset.card ≤ (((aX ab a b (nb o a b) ja jb).map (bC l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dv]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le f0 hcard]
        exact hn s (hnx ▸ cH hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cU ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fB (ht.1 q (hct ▸ cH hg)) ho4 nk hi
def cQ (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def af (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dI (u:Bool) (P Q:List Nat):af u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aD {u P Q m1 m2 l1 l2} (h1:af u P Q m1 l1) (h2:af u P Q m2 l2) :
    af u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bw,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bi {u P Q x} (hx:cQ u P Q x):af u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem gZ (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (an w (Q.map (Nat.pow 2))) (aP Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cQ u P Q (w,bk (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bk (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bk (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (an w (Q.map (Nat.pow 2))) (aP N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eH N w P
  have hvw:vw < 2 ^ (M * N):=cZ N M (an w (Q.map (Nat.pow 2))) (cp w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact ds
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=eI N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c6 N M (an w (Q.map (Nat.pow 2))) (cp w Q) i j hi hj,dr w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dt hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,ap,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cr,etu,etv']
    simp only [↓reduceIte]
theorem d4 (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cQ u P Q x) →
    af u P Q ((aH ws).headD 0) (ws.map Prod.fst)
  | [],_=>dI u P Q
  | x :: xs,hxs=>by
    have ih:=d4 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bi (hxs x (List.mem_cons_self ..))
    unfold aH
    cases hs:aH xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bw,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aD hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aD hx ih
theorem dJ {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    af u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem eg {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    af u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ ds
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [ap,dt hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cr,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem ba (ab:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ab ++ z :: ay ja a (ay jb b [])).map W).toFinset = (bz ab a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bz,ay,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cT {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bN} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D au hs hs' : List Nat} {extra:List Nat}
    (ht:bc u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ac u (W T0) k (sx.map W).toFinset)
    (ho4:el u o = true) (nk:(bz (D ++ au) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aX (D ++ au) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ au).length) (hfit:(D ++ au).length + (bl ja + bl jb) ≤ k)
    (hmc:af u t.mts t.xts m ((D ++ au) ++ extra))
    (hefin:(((D ++ au) ++ extra).map W).toFinset = (bz (D ++ au) a b (nb o a b) ja jb).toFinset)
    (hbr:cS u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
      D au a b (nb o a b) ja jb m hs = some hs') :
    ac u (W T0) k (bz (D ++ au) a b (nb o a b) ja jb).toFinset:=by
  unfold cS at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ef u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx (D ++ au) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact eV ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dH ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem d9 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bN} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cI dA ag kz:Nat} {D au hs hs' : List Nat}
    (ht:bc u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ac u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aB u o)
    (hperm:(a :: b :: (D ++ au)).Perm s)
    (hfit:(D ++ au).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:af u t.mts t.xts ag (D ++ au))
    (hka:af u t.mts t.xts cI [a]) (hkb:af u t.mts t.xts dA [b])
    (hkz:af u t.mts t.xts kz [nb o a b])
    (hchk:aI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
      a b (nb o a b) cI dA ag kz D au hs = some hs') :
    ac u (W T0) k (bz (D ++ au) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:el u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [el,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ au)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bz (D ++ au) a b z ja jb).Nodup:=by
    have n1:=cA jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ ay jb (W b) ((D ++ au).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [ay,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cA ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ au)).map W:=by
      rcases cY hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases cY h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aX (D ++ au) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases eX hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aI at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ au).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set aq:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aj.length
  set cuts:=ct
  set aE:=bq (t.kws.map bA)
  set m0:=Nat.lor ag kz
  cases h1:cS u aq k (s.length - 2) n0 n1 nl cuts aE t.perms nx D au a b z true true (Nat.lor m0 (Nat.lor cI dA)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cS u aq k (s.length - 2) n0 n1 nl cuts aE t.perms nx D au a b z true false (Nat.lor m0 cI) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cS u aq k (s.length - 2) n0 n1 nl cuts aE t.perms nx D au a b z false true (Nat.lor m0 dA) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cT ht hct hnx hn opk nk sub rlen_eq hfit (aD hkR hkz) (ba (D ++ au) a b z false false) hchk
        · exact cT ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aD (aD hkR hkz) hkb;rwa [List.append_assoc] at h) (ba (D ++ au) a b z false true) h3
        · exact cT ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aD (aD hkR hkz) hka;rwa [List.append_assoc] at h) (ba (D ++ au) a b z true false) h2
        · exact cT ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aD (aD hkR hkz) (aD hka hkb);rwa [List.append_assoc] at h) (ba (D ++ au) a b z true true) h1
theorem eJ {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bN} {nx:Index (List Nat)} {s:List Nat} {a ua va cI b ub vb dA ag o:Nat} {ja jb:Bool}
    {D au hs hs_out:List Nat}
    (ht:bc u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ac u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aB u o)
    (hperm:(a :: b :: (D ++ au)).Perm s) (hfit:(D ++ au).length + (bl ja + bl jb) ≤ k)
    (ha:cQ u t.mts t.xts (a,ua,va,cI)) (hb:cQ u t.mts t.xts (b,ub,vb,dA))
    (hkR:af u t.mts t.xts ag (D ++ au))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ da)
    (hpk:bB u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
      s a ua va cI b ub vb dA ag D au hs = some hs_out) :
    ac u (W T) k (bz (D ++ au) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    d9 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bi ha) (bi hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bB at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bv || mem1 (Nat.land a b) s then some hs
        else aI false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
          a b (Nat.land a b) cI dA ag (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D au hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=be hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bv || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dJ (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [ap,ap,bw,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ap,ap];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=be hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bv || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dJ (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [ap,bw,ap,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bw,bw];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bv || mem1 (Nat.land a b) s then some hs
        else aI true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
          a b (Nat.land a b) cI dA ag (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D au hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bv || mem1 (Nat.lor a b) s then some hs1
          else aI true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
            a b (Nat.lor a b) cI dA ag (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D au hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bv || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aI true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cI dA ag (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D au hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bv || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eg (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ap,ap];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bv || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eg (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bw,bw];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bv || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eg (u:=true) (z:=nb 2 a b) (@bU ua ub _ ha.1) (@bU va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bD,bD,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cr,ap,cr,ap]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bv || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eg (u:=true) (z:=nb 3 a b) (@bU ub ua _ hb.1) (@bU vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bD,bD,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cr,ap,cr,ap]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fq {u:Bool} {aq k rlen n0 n1 nl:Nat} {cuts:Index bN} {aE:Index fR}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cI:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aJ:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cQ u P Q x) → af u P Q aJ D →
    eU u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI D ws wsWs (aH ws) aJ hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ag:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      af u P Q ag (pW ++ bW) ∧
      bB u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI w.1 w.2.1 w.2.2.1 w.2.2.2 ag pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aJ hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cQ u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cQ u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=d4 u P Q tl htl
      unfold eU at hgo
      cases hst:aH tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aH l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aH;cases aH tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aH (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aH;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:af u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aD hkP hsf_cov
        cases hpk_eq:bB u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aJ sf) D tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨D,tlWs,Nat.lor aJ sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : af u P Q (Nat.lor aJ hd.2.2.2) (hd.1 :: D):=by
              have hc:=aD (bi hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aJ = Nat.lor aJ hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : eU u aq k rlen n0 n1 nl cuts aE perms nx s a ua va cI (hd.1 :: D) tl tlWs (aH tl) (Nat.lor aJ hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ag,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aJ hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ag,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gr {u:Bool} {aq k rlen n0 n1 nl:Nat} {cuts:Index bN} {aE:Index fR}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aJ:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cQ u P Q x) → af u P Q aJ D →
    fF u aq k rlen n0 n1 nl cuts aE perms nx s D ws wsWs (aH ws) aJ hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ag:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        af u P Q ag (pW ++ bW) ∧
        bB u aq k rlen n0 n1 nl cuts aE perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ag pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ag:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        af u P Q ag (pW ++ bW) ∧
        bB u aq k rlen n0 n1 nl cuts aE perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ag pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aJ hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cQ u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cQ u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fF at hgo
      cases hst:aH tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aH l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aH;cases aH tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aH (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aH;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:eU u aq k rlen n0 n1 nl cuts aE perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aJ hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:eU u aq k rlen n0 n1 nl cuts aE perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aH tl) aJ hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ag,hs',hs_r,hp',hk',hpk'⟩:=fq tl tlWs D aJ hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ag,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ag,hs',hs_r,hp',hk',hpk'⟩:=fq tl tlWs D aJ hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ag,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : af u P Q (Nat.lor aJ hd.2.2.2) (hd.1 :: D):=by
              have hc:=aD (bi hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aJ = Nat.lor aJ hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fF u aq k rlen n0 n1 nl cuts aE perms nx s (hd.1 :: D) tl tlWs (aH tl) (Nat.lor aJ hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aJ hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ag,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ag,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ag,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ag,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem ip {u R T E t k aj s hs hs_out} {ct:Index bN} {nx:Index (List Nat)} (hB:bg T R E = true) (ht:bc u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ac u (W T) k (sx.map W).toFinset)
    (h:gW u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aP t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bq (t.kws.map bA)) t.perms nx s hs = some hs_out) :
    ac u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bL hB
  unfold gW at h
  dsimp only at h
  cases hpre:hA s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fA ha
    have lt:=(fT ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=g1 (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cL:=s.map (iw u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aP t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cL.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cL,cQ u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact gZ u t.mts t.xts (lt w hw)
    apply fC ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dv
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cL,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cL,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : fF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
        s [] cL s (aH cL) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gr cL s [] 0 hs hs_out hfst.symm hwinfo (dI u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ag hs' hs_r o ja jb},
        cQ u t.mts t.xts (p1,u1,v1,k1) → cQ u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        af u t.mts t.xts ag (pW ++ bW) →
        bB u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bq (t.kws.map bA)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ag pW bW hs' = some hs_r →
        aB u o → W (nb o p1 p2) = bu d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ac u (W T) k (bz (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ag hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eJ ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ag,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ag,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dv;unfold aU at h
        cases ka <;> cases kb <;> simp only [ay,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (fS d a c) fits
      have e:(aU (s.map W) (W a) (W c) d ka kb).toFinset = (bz (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aU bz;rw [fS];ext v;cases ka <;> cases kb <;> simp only [ay,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dv;unfold aU at h
        cases ka <;> cases kb <;> simp only [ay,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fD hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [fS];exact (ex hd _ _).symm) fits
      have e:(aU (s.map W) (W a) (W c) d ka kb).toFinset = (bz (pW ++ bW) c a (nb (df d) c a) kb ka).toFinset:=by
        unfold aU bz;rw [fS,ex hd];ext v;cases ka <;> cases kb <;> simp only [ay,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cX {u R T E t k aj} {ct:Index bN} {nx:Index (List Nat)} (hB:bg T R E = true) (ht:bc u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ac u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ce u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aP t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bq (t.kws.map bA)) t.perms nx Ws hs = true →
    dc u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ce at hl
    cases h1:gW u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aP t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bq (t.kws.map bA)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ip hB ht hct hnx hn h1
      · exact cX hB ht hct hnx hn ss hs' hl st hst
def fW (t:Tabs) (n0 n1 bR M N aW ck aq:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aW (Nat.pow 2 t.xts.length) &&
  Nat.beq bR (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq ck (aP t.xts.length t.mts.length) &&
  Nat.beq aq (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def d7 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bR M N aW ck aq:Nat) (PM QM:List Nat) (cuts:Index bN) (aE:Index fR):Prop :=
  bg T R E = true ∧ bc u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aW = Nat.pow 2 t.xts.length ∧
  bR = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  ck = aP t.xts.length t.mts.length ∧
  aq = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aE = bq (t.kws.map bA)
theorem aG {u R T E t n0 n1 bR M N aW ck aq PM QM cuts} (hB:bg T R E = true) (ht:bc u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:fW t n0 n1 bR M N aW ck aq PM QM = true) :
    d7 u R T E t n0 n1 bR M N aW ck aq PM QM cuts (bq (t.kws.map bA)):=by
  simp only [fW,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dw {u R T E t k aj Wpart n0 n1 nl bR M N aW ck aq PM QM cuts aE} {nx:Index (List Nat)}
    (hs:List Nat) (hC:d7 u R T E t n0 n1 bR M N aW ck aq PM QM cuts aE)
    (hI:dc u T k aj) (hnl:nl = aj.length) (hnx:(Index.flatten nx) = aj)
    (h:ce u T k n0 n1 nl bR aW ck aq PM QM cuts aE t.perms nx Wpart hs = true) :
    dc u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cX hB ht ecuts hnx hI Wpart hs h
def g2 (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def gR (T:Nat):Nat:=if T.testBit 0 then T ^^^ bv else T
def ah:List aA:=aZ [0,1,2,3,4,5]
def bZ (r:aL) (i:Fin 6):Bool:=bit r (ah.getD i.val zero)
theorem gY:List.ofFn (fun i:Fin 6=>ah.getD i.val zero) = ah:=rfl
theorem gU (r:aL):List.ofFn (bZ r) = ah.map (bit r):=by rw [← gY,List.map_ofFn];rfl
theorem go : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem d3 (r:aL) (i:Fin 6):bZ r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (al r (xN 0)).trans (d6 0 r)
  | ⟨1,_⟩=>exact (al r (xN 1)).trans (d6 1 r)
  | ⟨2,_⟩=>exact (al r (xN 2)).trans (d6 2 r)
  | ⟨3,_⟩=>exact (al r (xN 3)).trans (d6 3 r)
  | ⟨4,_⟩=>exact (al r (xN 4)).trans (d6 4 r)
  | ⟨5,_⟩=>exact (al r (xN 5)).trans (d6 5 r)
theorem fP (r:aL):PEqualNP.MetaComplexity.tableIndex (bZ r) = r.val:=by
  have he:bZ r = fun i:Fin 6=>r.val.testBit i.val:=funext (d3 r)
  rw [he];exact go r
theorem eO (T:Nat) : ∀ r:aL,bit r (W T) = g2 T (bZ r):=by
  intro r;rw [al];simp only [g2,fP]
theorem fx (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aL) :
    bit r ((bJ C.gates ah).getD i zero) = (C.wires (List.ofFn (bZ r))).getD i false:=by
  rw [← fU,ee _ _ _ (fun g hg=>(h g hg).1),gU];rfl
def fv (b0 b1 b2 b3 b4 b5:Bool):aL :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eo (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    bZ (fv b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [d3]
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
theorem eK (x:Fin 6 → Bool) :
    bZ (fv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eo]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem eP {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bJ C.gates ah).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = g2 T x:=by
  have heq' : (bJ C.gates ah).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eK x]
  change (C.wires (List.ofFn (bZ (fv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fx C h C.output (fv (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',eO]
theorem gl {T_raw:Nat} {E} (hB:bg (if T_raw.testBit 0 then T_raw ^^^ bv else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aN g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = g2 T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aN g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bv else T_raw)) k ah.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bv else T_raw
  have b:=bL hB
  have goalEq:(bJ C.gates ah).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aL:=⟨j,hj⟩
    exact (fx C legal C.output r).trans ((computes (bZ r)).trans (eO T_raw r).symm)
  have hnorm:cl u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(al 0 T_raw).trans hb0
      rw [ht,fd hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bv:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(al 0 T_raw).trans hb0
      rw [ht];unfold cl;simp only [hbw,Bool.true_and,ite_true]
      apply aR;intro r;rw [ci,al,al]
      have hfr:bv.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cV (u:=u) (bJ C.gates ah) C.output
  unfold cE at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gq (u:=u) C.gates ah legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ah at sub
  rw [fs b.2.2.2.1] at sub
  have eq:S = ah.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact c8 run ah a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem fY {u:Bool} {T L:Nat} {E} (hB:bg T [0,1,2,3,4,5] E = true) (low:fy u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ah.toFinset:=by
  intro k small run
  have nd:ah.Nodup:=(bL hB).2.2.1
  have steps:=eC run ah nd rfl
  obtain ⟨q,H,built,hit,_⟩:=dl (bO (bL hB).2.2.2.2.2) steps (ah.map O) Reach.start (fun _ h=>Or.inl h)
  have cR:=low q H built hit
  omega
theorem fE (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bx (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dv:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dv]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dv ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dv,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact fE g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cg (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aN g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aN,h,Bool.true_eq_false] at this
private lemma du (gs:List Gate) (h:gs.countP aN = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aN g = true ∧
      (∀ x ∈ pre,aN x = false) ∧ (∀ x ∈ post,aN x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aN g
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
      have hz0:gs.countP aN = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aN x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cC (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cB (p q:Nat) (hle:p &&& q = p) :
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
private lemma dK {wa wb:List Bool} {va vb:Bool} (dv:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dv ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dv,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma bY (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma ea (gs:List Gate) :
    gs.countP aN + gs.countP (fun q => !aN q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aN g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def g8 (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dk {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (gR T) Tp = true)
    (hnm:g8 T p0 p1 p2 p3 = true)
    (hB:bg Tp [0,1,2,3,4,5] E = true)
    (hf:fy true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (g2 T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bv else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bg (if T.testBit 0 then T ^^^ bv else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [g8,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aN:=by
    by_contra hlt2
    have hle1:C.gates.countP aN ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold g2;have:=go ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aN) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aN g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bx C.gates (cg C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cB p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aN = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=du C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aN,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bx pre (cg pre lgpre hpre) (x p0) (x p1) rfl (cB p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bx pre (cg pre lgpre hpre) (x p1) (x p2) rfl (cB p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bx pre (cg pre lgpre hpre) (x p2) (x p3) rfl (cB p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cC,cC];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cC,cC];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=bY g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=bY g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dK l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bx post (cg post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=bY g hgop hpre01 hv1
        have hstep01:=dK l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bx post (cg post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ea C.gates
  have lt:C.gates.countP (fun q => !aN q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gl hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact fY hB hf k (by omega) (hTpEq ▸ run)
def dF (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dF base n (Nat.div w base)
def fG (base jw:Nat) (jx:List Nat):List Nat :=
  jx.flatMap (dF base jw)
def eh (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cm (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ep (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ep c 0
def ei (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cm (eh m i) r then Nat.pow 2 i else 0)) 0) 64

def dp (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eh m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ep (xN i) (ei m r) == cm c r)) &&
  (List.range 64).all (fun r=>let q:=ei m r;ep d q && ((ep T q ^^ fl) == ep G r))
theorem co {R T R' E' G d k vs m fl} (b:bg G R' E' = true) (lo:fy true R' G k)
    (h:dp R T R' G d vs m fl = true):cv true R T (d,k,vs,fl):=by
  have bp:=bL b
  simp only [dp,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fm] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aL → aL:=fun r=>⟨ei m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aL):bit (f r) (W d) = true:=(al _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ aZ R,A true ((aZ R').map O) (I f (O a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eh m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cm c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [al]
      exact (he r.val r.isLt).trans (by simp only [cm,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:A true ((aZ R').map O) (O (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:I f (O (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ep c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ep c 0)
        rw [al,al]
        exact (he r.val r.isLt).trans (by simp only [cm,hc,Bool.cond_false,j,fm])
      rw [e]
      cases hp:ep c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bt rfl av
  have e:I f (O (W T)) = if fl then ew (O (W G)) else O (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [al]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (al _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (ei m r.val) = !(bit r (W G))
      rw [al,← hr,Bool.not_not]
  refine ⟨⟨f,aZ R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bO bp.2.2.2.2.2
    · intro hc
      apply bO bp.2.2.2.2.2
      rw [← cd (O (W G))]
      exact bK hc
  · rw [e]
    cases fl
    · exact lo
    · intro p H hp ha
      change A true H (ew (O (W G))) at ha
      have hh:=bt rfl ha
      rw [cd] at hh
      exact lo p H hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fG b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bq ((U b n ws).take len)
def eT (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ab:=Nat.div w base
    let gates:=(dF 256 count ab).map eT
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ab (Nat.pow 256 count))
def dQ (dict:Index Nat) (cR:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cR then dQ dict cR xs ((cU dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dQ dict cR xs ((row.take (Nat.sub x cR)).reverse)
def F (dict:Index Nat) (cR:Nat) (ws:List Nat):List (List Nat) :=
  dQ dict cR ws []
abbrev L:=dc true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=eR true
theorem S {T R E t n0 n1 bR M N aW ck aq PM QM cuts aE k io nl} {nx:Index (List Nat)}
    (hc:d7 true R T E t n0 n1 bR M N aW ck aq PM QM cuts aE)
    (hp:L T k io) (hn:nl = io.length) (hx:Index.flatten nx = io)
    (d:List (List Nat)) (hs:List Nat)
    (h:ce true T k n0 n1 nl bR aW ck aq PM QM cuts aE t.perms nx d hs = true) :
    L T (k + 1) d :=
  dw hs hc hp hn hx h
abbrev cP:=BinaryTree (Option Nat)
abbrev V (value:Nat):cP := .node (some value) .nil .nil
abbrev J (left right:cP):cP := .node none left right
def dd:Nat → Nat → List Nat → List cP → cP
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ab:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dd fuel ab more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dd fuel ab xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cP :=
  dd len shape (U b n ws) []
def dN:cP → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dN l (Nat.div w 2) else dN r (Nat.div w 2)
def di (et:cP) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ab):=dN et w
      if Nat.beq v escape then Nat.mod ab b :: di et escape b fuel (Nat.div ab b)
      else v :: di et escape b fuel ab
def Y (et:cP) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (di et escape b 512)
abbrev ae R T (ss:List aM) := ∀ s ∈ ss,cv true R T s
theorem dR {R T}:ae R T []:=fun _ h=>by cases h
theorem cu {R T s ss} (h:cv true R T s) (hs:ae R T ss) :
    ae R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bg T R E = true
abbrev Lo R T k:=fy true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  d7 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aP n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aF (z:List aM):Index (Nat × List (Nat × Nat × Nat)) → Index bN
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bG true z))
  | .node (.inr k) l r=>Index.branch k (aF z l) (aF z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem ai (z b):Index.flatten (aF z b) = (Index.flatten b).map (bG true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aF,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 58 18446744073709551616 32 [0xccccfcfcccccfcfccccccccccccccccccccc0c0ccccc0c0ccccc0000cccc0000cc0ccc0ccc0ccc0cc8c8c8c8c8c8c8c8c0c0c0c0c0c0c0c0aeaeaeaeaeaeaeaeaaaaaaaaaaaaaaaa8a8a8a8a8a8a8a8a888888888888888850505050505050504c4c4c4c4c4c4c4c4444444444444444333330303333303033330000333300003030f0f03030f0f030303030303030300f0f00000f0f00000e0e0e0e0e0e0e0e0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a00ff00f000ff00f000fc00fc00fc00fc00fa00aa00fa00aa00f000f000f000f000ee00aa00ee00aa00ae00ae00ae00ae0000fcfc0000fcfc0000f0f00000f0f00000ccfc0000ccfc0000cccc0000cccc,0xffffffff00000000fffff0f0fffff0f0ffffccccffffccccffff00f0ffff00f0ffff0000ffff0000ffccff00ffccff00ff0fff00ff0fff00ff0f0000ff0f0000ff0cff0cff0cff0cff00ff00ff00ff00fcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfcccccfcfcccccfcfc0000fcfc0000fafaaaaafafaaaaaf8f8f8f8f8f8f8f8f0f0f0f0f0f0f0f0f0f00000f0f00000f010f050f010f050eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeeaeeeaeeeaeeeaecfcfcccccfcfccccccfcccfcccfcccfcccfc00f0ccfc00f0ccfc0000ccfc0000]
def ej:=0x4242424242424242
def f1:List Nat:=[0,1,2]
def iy:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem gw:Bp ej f1 iy:=by decide +kernel
def hD:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gx:ae f1 ej hD :=
  dR
def ix:=(BC [])
def jz:=aF hD ix
def iA:Tabs:=((Index.flatten ix).map (bG true hD),[],[[],[1]],[1,6],[0,2,3,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iB:bc true f1 ej iA :=
  bj (aV gx (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eZ:Cf f1 ej iy iA 0 2 6 jz:=aG gw iB (ai _ _) (by decide +kernel)
def j1:cP:=K 41 0x1cb9327c930 128 585 [0x1e745de2a4c68c162a50992182d7991529da9]
def gy:=F Wd 58 (Y j1 74 64 [0x13e2d9e4125635674597e7edcf83a])
def jA:=(B gy)
def gz:=F Wd 58 (Y j1 74 64 [0x1b1c94f239ab3d859ebccf4e67ba])
def jB:=(B gz)
def iC:=F Wd 58 ((U 64 85 [0x29797]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:Lo f1 ej 5:=by
  have f2:=S eZ (nx:=B []) (nl:=0) (Z ej 1) rfl rfl
  have q2:L ej 2 gy:=(f2 gy (U 2 512 []) (by decide +kernel))
  have e2:8 = gy.length:=by decide +kernel
  have f3:=S eZ (nx:=jA) q2 e2 rfl
  have q3:L ej 3 gz:=(f3 gz (U 16 128 [0x41d4a68b70]) (by decide +kernel))
  have e3:7 = gz.length:=by decide +kernel
  have f4:=S eZ (nx:=jB) q3 e3 rfl
  have q4:L ej 4 iC:=(f4 iC (U 16 128 [0x816490ca2753]) (by decide +kernel))
  exact aO gw q4 (by decide +kernel)
def eF:=0x422042204220422
def fK:List Nat:=[0,1,2,3]
def iG:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,10,14),(3,1,9)]
theorem hG:Bp eF fK iG:=by decide +kernel
def iK:List aM:=[(0xf0f,5,[0,1,3],false)]
def hH:List aM:=iK
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:ae fK eF hH :=
  (show ae fK eF iK from cu (co (m:=0x6042) gw iz (by decide +kernel)) (dR))
def iF:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def jE:=aF hH iF
def iH:Tabs:=((Index.flatten iF).map (bG true hH),[],[],[1,5,10],[0,2,3,4,6,7,8,9,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iI:bc true fK eF iH :=
  bj (aV gB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hJ:Cf fK eF iG iH 13 3 13 jE:=aG hG iI (ai _ _) (by decide +kernel)
def iJ:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jD:Lo fK eF 6:=by
  have f5:=S hJ (nx:=B []) (nl:=0) (Z eF 4) rfl rfl
  have q5:L eF 5 iJ:=(f5 iJ (U 16 128 [0xcba900000087650000004321]) (by decide +kernel))
  exact aO hG q5 (by decide +kernel)
def e7:=0x2e2e2e2e2e2e2e2e
def gc:List Nat:=[0,1,2]
def iM:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem hK:Bp e7 gc iM:=by decide +kernel
def hL:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gC:ae gc e7 hL :=
  dR
def iL:=(BC [])
def jG:=aF hL iL
def iN:Tabs:=((Index.flatten iL).map (bG true hL),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:bc true gc e7 iN :=
  bj (aV gC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hO:Cf gc e7 iM iN 0 4 4 jG:=aG hK iO (ai _ _) (by decide +kernel)
def iP:=F Wd 58 ((U 64 85 [0x29797]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jF:Lo gc e7 3:=by
  have f2:=S hO (nx:=B []) (nl:=0) (Z e7 1) rfl rfl
  have q2:L e7 2 iP:=(f2 iP (U 2 512 []) (by decide +kernel))
  exact aO hK q2 (by decide +kernel)
def e8:=0x2e2a2e2a2e2a2e2a
def gd:List Nat:=[0,1,2,3]
def iR:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,2,10)]
theorem hR:Bp e8 gd iR:=by decide +kernel
def hS:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gD:ae gd e8 hS :=
  dR
def iQ:=(BC [])
def jI:=aF hS iQ
def iS:Tabs:=((Index.flatten iQ).map (bG true hS),[],[],[1,3,5,9,10,11,13],[0,2,4,6,7,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:bc true gd e8 iS :=
  bj (aV gD (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hU:Cf gd e8 iR iS 0 7 9 jI:=aG hR iT (ai _ _) (by decide +kernel)
def iU:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jH:Lo gd e8 4:=by
  have f3:=S hU (nx:=B []) (nl:=0) (Z e8 2) rfl rfl
  have q3:L e8 3 iU:=(f3 iU (U 2 512 []) (by decide +kernel))
  exact aO hR q3 (by decide +kernel)
def e9:=0x30a030a030a030a
def ge:List Nat:=[0,1,2,3]
def iW:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,1,5),(3,0,8)]
theorem hV:Bp e9 ge iW:=by decide +kernel
def hX:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:ae ge e9 hX :=
  dR
def iV:=(BC [])
def jK:=aF hX iV
def iX:Tabs:=((Index.flatten iV).map (bG true hX),[],[],[1,3,8,9],[0,2,4,5,6,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iY:bc true ge e9 iX :=
  bj (aV gE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hY:Cf ge e9 iW iX 0 4 12 jK:=aG hV iY (ai _ _) (by decide +kernel)
def iZ:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jJ:Lo ge e9 4:=by
  have f3:=S hY (nx:=B []) (nl:=0) (Z e9 2) rfl rfl
  have q3:L e9 3 iZ:=(f3 iZ (U 2 512 []) (by decide +kernel))
  exact aO hV q3 (by decide +kernel)
def eG:=0x32ae32ae32ae32ae
def fL:List Nat:=[0,1,2,3]
def i3:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem h6:Bp eG fL i3:=by decide +kernel
def i7:List aM:=[(0x5555,5,[1,2,3],false)]
def h7:List aM:=i7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gF:ae fL eG h7 :=
  (show ae fL eG i7 from cu (co (m:=0x6420) gw iz (by decide +kernel)) (dR))
def i0:=(BC (JC 16 13 0x4714614514414314214114012312212112010))
def jM:=aF h7 i0
def i4:Tabs:=((Index.flatten i0).map (bG true h7),[],[],[1,2,3,5,7,9,12,13],[0,4,6,8,10,11,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:bc true fL eG i4 :=
  bj (aV gF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h8:Cf fL eG i3 i4 13 8 8 jM:=aG h6 i5 (ai _ _) (by decide +kernel)
def j2:cP:=K 27 0x5e4c9c4 16 1024 [0xa987654321dcb]
def i6:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jL:Lo fL eG 6:=by
  have f5:=S h8 (nx:=B []) (nl:=0) (Z eG 4) rfl rfl
  have q5:L eG 5 i6:=(f5 i6 (Y j2 13 16 [0x180f3ac6d2a42e33fff]) (by decide +kernel))
  exact aO h6 q5 (by decide +kernel)
def fa:=0x20e020e020e020e
def gf:List Nat:=[0,1,2,3]
def i9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem h9:Bp fa gf i9:=by decide +kernel
def ia:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gG:ae gf fa ia :=
  dR
def i8:=(BC [])
def jO:=aF ia i8
def jc:Tabs:=((Index.flatten i8).map (bG true ia),[],[],[1,2,3,9],[0,4,5,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:bc true gf fa jc :=
  bj (aV gG (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ib:Cf gf fa i9 jc 0 4 12 jO:=aG h9 jd (ai _ _) (by decide +kernel)
def je:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jN:Lo gf fa 4:=by
  have f3:=S ib (nx:=B []) (nl:=0) (Z fa 2) rfl rfl
  have q3:L fa 3 je:=(f3 je (U 2 512 []) (by decide +kernel))
  exact aO h9 q3 (by decide +kernel)
def fb:=0xeae0eae0eae0eae
def gg:List Nat:=[0,1,2,3]
def jg:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,5,13)]
theorem ic:Bp fb gg jg:=by decide +kernel
def ie:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gH:ae gg fb ie :=
  dR
def jf:=(BC [])
def jQ:=aF ie jf
def jh:Tabs:=((Index.flatten jf).map (bG true ie),[],[],[1,2,3,5,7,9,10,11],[0,4,6,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:bc true gg fb jh :=
  bj (aV gH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ig:Cf gg fb jg jh 0 8 8 jQ:=aG ic ji (ai _ _) (by decide +kernel)
def jj:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jP:Lo gg fb 4:=by
  have f3:=S ig (nx:=B []) (nl:=0) (Z fb 2) rfl rfl
  have q3:L fb 3 jj:=(f3 jj (U 2 512 []) (by decide +kernel))
  exact aO ic q3 (by decide +kernel)
def fc:=0x232023202320232
def gh:List Nat:=[0,1,2,3]
def jl:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,4,12)]
theorem ii:Bp fc gh jl:=by decide +kernel
def ij:List aM:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gI:ae gh fc ij :=
  dR
def jk:=(BC [])
def jS:=aF ij jk
def jm:Tabs:=((Index.flatten jk).map (bG true ij),[],[],[1,4,5,9],[0,2,3,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:bc true gh fc jm :=
  bj (aV gI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ik:Cf gh fc jl jm 0 4 12 jS:=aG ii jn (ai _ _) (by decide +kernel)
def jo:=F Wd 58 ((U 64 85 [0xc29797]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:Lo gh fc 4:=by
  have f3:=S ik (nx:=B []) (nl:=0) (Z fc 2) rfl rfl
  have q3:L fc 3 jo:=(f3 jo (U 2 512 []) (by decide +kernel))
  exact aO ii q3 (by decide +kernel)
def dy:=0x2320eae02320eae
def fM:List Nat:=[0,1,2,3,4]
def jq:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,5,13),(4,2,18)]
theorem il:Bp dy fM jq:=by decide +kernel
def ju:List aM:=[(0x55555555,6,[1,2,3,4],false),(0x33333333,4,[0,2,3,4],false),(0xf000f,3,[0,1,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[0,1,2,3],false)]
def im:List aM:=ju
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gJ:ae fM dy im :=
  (show ae fM dy ju from cu (co (m:=0x86420) hG jD (by decide +kernel)) (cu (co (m:=0x86402) hR jH (by decide +kernel)) (cu (co (m:=0x60042) hK jF (by decide +kernel)) (cu (co (m:=0x86142) hV jJ (by decide +kernel)) (cu (co (m:=0x80642) h6 jL (by decide +kernel)) (cu (co (m:=0x81642) h9 jN (by decide +kernel)) (cu (co (m:=0x8642) ic jP (by decide +kernel)) (cu (co (m:=0x18642) ii jR (by decide +kernel)) (dR)))))))))
def jp:=(IC 32 (IC 16 (BC (JC 16 16 0x86716616516416316216116012312212112014614410)) (BC (JC 64 16 0x8164891e14686051a28f458a3c8428c458a30842816609161418c3844860))) (IC 16 (BC (JC 64 16 0x6a8619aa282660a15aa26985a218168899e16685961a192186600a2992289648a15802)) (BC (JC 64 1 0x1ae1))))
def jU:=aF im jp
def jr:Tabs:=((Index.flatten jp).map (bG true im),[],[[]],[1,2,3,5,7,9,10,11,17,20,21,25],[0,4,6,8,13,14,15,16,18,19,22,23,24,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem js:bc true fM dy jr :=
  bj (aV gJ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dL:Cf fM dy jq jr 49 12 16 jU:=aG il js (ai _ _) (by decide +kernel)
def jV:cP:=K 107 0x78bc3267e4c9c993c9939279314 128 585 [0x1d176aa4c007aed79c2018f3094f9b3364c572d589d223448501d366488f1a244070a101817ee1bb450385824af159f]
def j3:cP:=K 99 0x7f93264e4c9b0b6c993c26aa4 64 682 [0xaa89a179a5d1c2b96475638d3081845439c7431081b226d9ba98e07dc60a2453d348bbed500]
def gK:=F Wd 58 ((U 64 85 [0xd6795e]).take 4)
def jW:=(B gK)
def gL:=F Wd 58 (Y jV 74 64 [0x2dc6352ea664aa022fed5f30fb82e14f74883b5993633383ee91b93ddde593ee70493d41739])
def jX:=(B gL)
def gM:=F Wd 58 (Y jV 74 64 [0x8625ac6a2fed5cf69ed635e1f6b39a7846b398f6abc3a3ddcea9eee794ff112f1be3dcacbb99a0ee460eef474bb9e107d5cf49ed63a0ae45d47ab633a5dce0b9,0xb5054b548ded5de7daa025a9c8370cb3c65ae32d0e32bb2c1aa5906a8192d5])
def jY:=(B gM)
def gN:=F Wd 58 (Y jV 74 64 [0x2122786996b1b06ad8c96ae452d5ce8fed5cf0fb57398f6ae7d4f6ae7d1eee707dab9d47b573b9])
def jZ:=(B gN)
def jt:=F Wd 58 ((U 64 85 [0x35c29797]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jT:Lo fM dy 8:=by
  have f3:=S dL (nx:=B []) (nl:=0) (Z dy 2) rfl rfl
  have q3:L dy 3 gK:=(f3 gK (U 2 512 []) (by decide +kernel))
  have e3:1 = gK.length:=by decide +kernel
  have f4:=S dL (nx:=jW) q3 e3 rfl
  have q4:L dy 4 gL:=(f4 gL (U 64 85 [0x15c45]) (by decide +kernel))
  have e4:12 = gL.length:=by decide +kernel
  have f5:=S dL (nx:=jX) q4 e4 rfl
  have q5:L dy 5 gM:=(f5 gM (U 64 85 [0x175e185451486082554ff000020400020400185194d46186136ba56eb8f3cfb6db4f4bc5578e35623d5e41080001080032d55502de5ec2d946da6924933d4eb1,0xe29569c53ddfd1f51ce4fcdc56c4ba]) (by decide +kernel))
  have e5:33 = gM.length:=by decide +kernel
  have f6:=S dL (nx:=jY) q5 e5 rfl
  have q6:L dy 6 gN:=(f6 gN (Y j3 49 128 [0x1ce739ce739ce7397567bbb3f499b7b3dcd9e339c8cd495b8526776d2972f9e1c28471545ba529d6359605cb856ae4cab1aaeb6d0c30c29f1ab567bd31784308,0xcd1e3d4a547bfbe7af07823c71bf7d4926faf5e2867bf7cbbbe1e79a47b857ae2777f777ef36c0835a58cfbf7957be30fb5e001067d0709b9b6d58d795c5dc9b,0x76ada2547198f1f328fc706ef69b66d0e2cb2cb2cb2c16285c58d8fed3569631f1f38f81daf5eb1ac36aff5ab3fb0aa28a28978dfdfcf72527a08a23702ef7e6,0x272536f2dfd235ab2709c274f1ad94922d437b5bc6e66dda591be0615895bb791e6983870e03895537ff5e1ffff997a656ab49ba28a2110a36a203c7b3b4e28f,0x6177d62f35e6bcd7af95e4a917c3ba68166719c67cfa1bf3bf]) (by decide +kernel))
  have e6:13 = gN.length:=by decide +kernel
  have f7:=S dL (nx:=jZ) q6 e6 rfl
  have q7:L dy 7 jt:=(f7 jt (U 64 85 [0x410410d72f7a433410410df1f39410410db4ef8000000000000000000000000000]) (by decide +kernel))
  exact aO il q7 (by decide +kernel)
def c7:=0x2030200feaafe
def dZ:List Nat:=[0,1,2,3,4,5]
def g4:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,9,25),(5,2,34)]
theorem f9:Bp c7 dZ g4:=by decide +kernel
def g7:List aM:=[(0x3333333333333333,8,[0,2,3,4,5],false)]
def ga:List aM:=g7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gb:ae dZ c7 ga :=
  (show ae dZ c7 g7 from cu (co (m:=0xa86402) il jT (by decide +kernel)) (dR))
def g3:=(IC 16 (BC (JC 16 16 0x4314214114012312212112018f18e18d16a16816216010)) (IC 16 (BC (JC 16 16 0x851841671661651641471461451441831821811801631611)) (BC (JC 16 9 0x8c18b18a18918816b1691871861))))
def iE:=aF ga g3
def g5:Tabs:=((Index.flatten g3).map (bG true ga),[],[],[1,2,4,6,9,11,13,15,17,18,19,20,33,40,41,49],[0,8,10,12,14,16,25,27,29,31,32,34,35,37,43,45])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hF:bc true dZ c7 g5 :=
  bj (aV gb (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gA:Cf dZ c7 g4 g5 41 16 16 iE:=aG f9 hF (ai _ _) (by decide +kernel)
def jC:cP:=K 83 0x6e9939327c99393279264 64 682 [0x5a689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c6103081]
def g6:=F Wd 58 ((U 64 85 [0xe75c29797]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iD:Lo dZ c7 9:=by
  have f8:=S gA (nx:=B []) (nl:=0) (Z c7 7) rfl rfl
  have q8:L c7 8 g6:=(f8 g6 (Y jC 41 64 [0xd284277bd375565179c619422927146107e7ae3b65bffffffffff986e9aaa102800c92882f1cb0cff]) (by decide +kernel))
  exact aO f9 q8 (by decide +kernel)

def raw:Nat:=18446177816614622465
def wit:Circuit:=⟨[⟨.or,[2,1]⟩,⟨.and,[4,3]⟩,⟨.not,[3]⟩,⟨.and,[6,5]⟩,⟨.and,[8,6]⟩,⟨.and,[5,3]⟩,⟨.or,[11,10]⟩,⟨.or,[9,7]⟩,⟨.or,[12,0]⟩,⟨.not,[14]⟩,⟨.or,[15,13]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (g2 raw) 11 :=
  ⟨wit,legal,by decide,eP legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (g2 raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dk (T:=raw) (Tp:=c7) (V:=11) (p0:=0) (p1:=2) (p2:=10) (p3:=11)
    (by decide +kernel) (by decide +kernel) f9 iD h hlt
end PEqualNP.Outside.V_meta_129060__k11

theorem PEqualNP.Outside.V_meta_129060__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446177816614622465 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446177816614622465 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129060__k11.upper, PEqualNP.Outside.V_meta_129060__k11.lower⟩
