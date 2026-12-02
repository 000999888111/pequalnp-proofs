import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128848__k12
open PEqualNP.CircuitLowerBounds
abbrev aC:=BitVec 64
abbrev aL:=Fin 64
def zero:aC:=0
def da:aC:=BitVec.allOnes 64
def eU (a:aC):aC := ~~~a
def bv (d:Nat) (a b:aC):aC :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aB (a:aC):Prop:=a ≠ zero ∧ a ≠ da
def aD (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def de (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aE {u d} (h:aD u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem eC {u d} (h:aD u d) (a b:aC):bv d a b = bv (de d) b a:=by
  rcases aE h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bv,de,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fU {u d} (h:aD u d):aD u (de d) ∧ de (de d) = d:=by
  rcases aE h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (ap:aC):Nat → Finset aC → Prop
  | 0,S=>S = {ap} ∧ aB ap
  | k + 1,S => ∃ (U:Finset aC) (a b:aC) (d:Nat),aD u d ∧ S = insert a (insert b U) ∧
      aB a ∧ aB b ∧ a ≠ b ∧
      bv d a b ∉ insert a (insert b U) ∧ Live u ap k (insert (bv d a b) U)
theorem Live.stop {u} {ap:aC} (hp:aB ap):Live u ap 0 {ap}:=⟨rfl,hp⟩
theorem Live.binary {u} {ap:aC} {k:Nat} {U:Finset aC} {a b:aC} {d:Nat} (hd:aD u d)
    (ha:aB a) (hb:aB b) (hab:a ≠ b)
    (hfresh:bv d a b ∉ insert a (insert b U)) (tail:Live u ap k (insert (bv d a b) U)) :
    Live u ap (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {ap:aC} {aZ : ∀ (k:Nat) (S:Finset aC),Live u ap k S → Prop}
    (stop : ∀ (hp:aB ap),aZ 0 {ap} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aC} {a b:aC} {d:Nat} (hd:aD u d)
      (ha:aB a) (hb:aB b) (hab:a ≠ b)
      (hfresh:bv d a b ∉ insert a (insert b U)) (tail:Live u ap k (insert (bv d a b) U)),
      aZ k (insert (bv d a b) U) tail →
      aZ (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aC} (h:Live u ap k S):aZ k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dp {u ap k S} (h:Live u ap k S) : ∀ a ∈ S,aB a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fZ {u ap k S} (h:Live u ap k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bv d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aL) (a:aC):Bool:=a.getLsbD i.val
private lemma aU (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bh (i):bit i da = true:=by simp only [bit,da,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cm (i) (a:aC):bit i (eU a) = !(bit i a):=by simp only [bit,eU,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bT (i d) (a b:aC):bit i (bv d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bv
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aR {a b:aC} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cq (u:Bool) (a:aC):aC:=if u && bit 0 a then eU a else a
theorem gd (a:aC):cq false a = a:=rfl
theorem g6 (a:aC):bit 0 (cq true a) = false:=by
  cases h:bit 0 a <;> simp only [cq,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cm,Bool.not_true]
theorem fw {u} {a:aC} (h:bit 0 a = false):cq u a = a:=by simp only [cq,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gA (a:aC):eU (eU a) = a:=by simp only [eU,BitVec.not_not]
theorem fL (a:aC):cq true (eU a) = cq true a:=by
  cases h:bit 0 a <;> simp only [cq,cm,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gA]
theorem fy {a:aC} (h:aB (eU a)):aB a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fA {u} {a:aC} (h:aB (cq u a)):aB a:=by
  unfold cq at h
  split at h
  · exact fy h
  · exact h
def bQ (d:Bool) (a b:aC):=if d then a ||| b else a &&& b
theorem bN (i) (d:Bool) (a b:aC):bit i (bQ d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bQ,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bQ,bit,ite_true,BitVec.getLsbD_or]]
theorem ge (d:Bool) (a b:aC) :
    ∃ e,e < 4 ∧ cq true (bQ d a b) = bv e (cq true a) (cq true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aR
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cq,bN,ha,hb,bT,cm,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aC) (g:Gate):aC :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bQ false) da
  | .or=>xs.foldr (bQ true) zero
  | .not=>eU (xs.headD zero)
  | _=>zero
def bJ:List Gate → List aC → List aC
  | [],w=>w
  | g :: gs,w=>bJ gs (w ++ [gv w g])
def aK (w:List aC) (v:aC):Prop:=v ∈ w ∨ ¬aB v
def cG (u:Bool) (w:List aC) (v:aC):Prop:=aK w (cq u v)
private lemma eD (a:aC) :
    bv 0 a da = a ∧ bv 1 a zero = a ∧
    bv 0 a zero = zero ∧ bv 1 a da = da ∧
    bv 0 a a = a ∧ bv 1 a a = a ∧ bv 2 a a = zero ∧ bv 3 a a = zero ∧ bv 2 a zero = a ∧
    bv 3 zero a = a ∧ bv 2 zero a = zero ∧ bv 3 a zero = zero ∧ bv 0 zero a = zero ∧ bv 1 zero a = a ∧
    bv 0 da a = a ∧ bv 1 da a = da:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aR <;> intro i <;>
    simp only [bT,aU,bh,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gz:eU zero = da ∧ eU da = zero:=by decide
private lemma cL {w:List aC} {a:aC} (h:aK w a) :
    a = zero ∨ a = da ∨ a ∈ w ∧ aB a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = da
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cF (u:Bool) (w:List aC) (z:aC):Prop :=
  ∃ d a b,aD u d ∧ a ∈ w ∧ b ∈ w ∧ aB a ∧ aB b ∧ a ≠ b ∧ z = bv d a b
private lemma fG {u w a b} (d:Nat) (hd:aD u d) (ha:aK w a) (hb:aK w b)
    (no:u = true → a ≠ da ∧ b ≠ da) :
    aK w (bv d a b) ∨ cF u w (bv d a b):=by
  have rz:aK w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aK w da:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=eD a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=eD b
  by_cases he:a = b
  · subst b
    left
    rcases aE hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cL ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cL hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem ds (a:aC):cq true a ≠ da:=by
  intro h
  have:=g6 a
  rw [h,bh] at this
  exact Bool.noConfusion this
theorem d1 {u w a b} (d:Bool) (ha:cG u w a) (hb:cG u w b) :
    cG u w (bQ d a b) ∨ cF u w (cq u (bQ d a b)):=by
  cases u
  · have e:bQ d a b = bv (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fG (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cG
    simp only [gd] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=ge d a b
    unfold cG
    rw [eq]
    exact fG e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨ds a,ds b⟩)
theorem bR {u w} {v:aC} (h:v = zero ∨ v = da):cG u w v:=by
  refine Or.inr fun hp => ?_
  have:=fA hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cW {u} (w:List aC) (i:Nat):cG u (w.map (cq u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bR (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gD {w a} (h:cG true w a):cG true w (eU a):=by
  unfold cG
  rwa [fL]
def aN (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gp (u:Bool) (w:List aC) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aN g = false) :
    cG u (w.map (cq u)) (gv w g) ∨ (aN g = false ∧ cF u (w.map (cq u)) (cq u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cG u (w.map (cq u)) ((l.map (fun i=>w.getD i zero)).foldr (bQ d) (if d then zero else da)) ∨
      cF u (w.map (cq u)) (cq u ((l.map (fun i=>w.getD i zero)).foldr (bQ d) (if d then zero else da))):=by
    have unit (v:aC):bQ d v (if d then zero else da) = v:=by
      apply aR
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bN,bh,Bool.and_true];simp only [ite_true,bN,aU,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bR (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (cW w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact d1 d (cW w i) (cW w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bR (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gz]))
    | cons i l=>exact gD (cW w i)
private lemma d2 {u ap} {w:List aC} {z:aC} {k S c} (h:Live u ap k S)
    (hz:aK w z ∨ (c = 1 ∧ cF u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u ap k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dp h z hm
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
private lemma gH {u ap} (gs:List Gate) (w:List aC)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aN g = false)
    (hp:aB ap) (hout:ap ∈ (bJ gs w).map (cq u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aN g) ∧ Live u ap k S ∧ ∀ a ∈ S,a ∈ w.map (cq u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{ap},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gp u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aK (w.map (cq u)) (cq u (gv w g)) ∨
        ((if aN g then 0 else 1) = 1 ∧ cF u (w.map (cq u)) (cq u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=d2 ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aN g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma gk (i) (w:List aC) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aU _).symm
  | some a=>rfl
private lemma hA (i) (g:Gate) (w:List aC)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,gk]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bh _
    | cons a l ih =>
      change bit i (bQ false _ _) = (_ && _)
      rw [bN];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aU _
    | cons a l ih =>
      change bit i (bQ true _ _) = (_ || _)
      rw [bN];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (eU zero) = !false
      rw [cm,aU]
    | cons a l=>exact cm _ _
private lemma ee (gs:List Gate) (i) (w:List aC)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bJ gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bJ gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,hA i g w (hg g (List.mem_cons_self ..))]
abbrev al (R:Type):=R → Bool
def eB {R} (a:al R):al R:=fun r => !(a r)
def ay {R} (isOr:Bool) (a b:al R):al R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dd {R} (d:Nat) (a b:al R):al R :=
  if d = 0 then ay false a b else if d = 1 then ay true a b else
    if d = 2 then ay false a (eB b) else ay false (eB a) b
def af {R} (a:al R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bI {R} (a:al R):Nat:=by
  classical exact if af a then 1 else 0
noncomputable def dA {R} (xs:List (al R)):Nat:=(xs.map bI).sum
def D {R} (u:Bool) (g9:List (al R)) (v:al R):Prop :=
  v ∈ g9 ∨ af v ∨ (u = true ∧ eB v ∈ g9)
def dP {R} (u:Bool) (g9 xs:List (al R)) := ∀ a ∈ xs,D u g9 a
def Reach {R} (u:Bool) (ac:List (al R)):Nat → List (al R) → Prop
  | 0,b=>b = ac
  | p + 1,c => ∃ (op:Bool) (O:List (al R)) (a b:al R),Reach u ac p O ∧ D u O a ∧
      D u O b ∧ c = ay op a b :: O
theorem Reach.start {R u} {ac:List (al R)}:Reach u ac 0 ac:=rfl
theorem Reach.two {R u} {ac:List (al R)} {p O a b} (op:Bool) (h:Reach u ac p O)
    (ha:D u O a) (hb:D u O b):Reach u ac (p + 1) (ay op a b :: O) :=
  ⟨op,O,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {ac:List (al R)} {aZ : ∀ p O,Reach u ac p O → Prop}
    (start:aZ 0 ac Reach.start)
    (two : ∀ {p O a b} (op:Bool) (h:Reach u ac p O) (ha:D u O a)
      (hb:D u O b),aZ p O h →
      aZ (p + 1) (ay op a b :: O) (Reach.two op h ha hb))
    {p O} (h:Reach u ac p O):aZ p O h:=by
  induction p generalizing O with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,O,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aA {α:Type} (j5:Bool) (x:α) (xs:List α):=if j5 then x :: xs else xs
def Run {R} (u:Bool) (bo:al R):Nat → List (al R) → Prop
  | 0,zs=>List.Perm [bo] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:al R) (ad:List (al R)),aD u op ∧ (a :: b :: ad).Perm zs ∧
      Run u bo s (dd op a b :: aA ka a (aA kb b ad))
theorem Run.stop {R u} {bo:al R}:Run u bo 0 [bo]:=List.Perm.refl _
theorem Run.perm {R u} {bo:al R} {s:Nat} {xs zs:List (al R)} (p:xs.Perm zs)
    (h:Run u bo s xs):Run u bo s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ad,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ad,hd,q.trans p,h⟩
theorem Run.two {R u} {bo:al R} {s:Nat} {a b:al R} {ad:List (al R)} (op:Nat) (hd:aD u op) (ka kb:Bool)
    (h:Run u bo s (dd op a b :: aA ka a (aA kb b ad))):Run u bo (s + 1) (a :: b :: ad) :=
  ⟨op,ka,kb,a,b,ad,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bo:al R} {aZ : ∀ s ws,Run u bo s ws → Prop}
    (stop:aZ 0 [bo] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bo s xs),aZ s xs h → aZ s zs (Run.perm p h))
    (two : ∀ {s a b ad} (op:Nat) (hd:aD u op) (ka kb:Bool) (h:Run u bo s (dd op a b :: aA ka a (aA kb b ad))),
      aZ s _ h → aZ (s + 1) (a :: b :: ad) (Run.two op hd ka kb h))
    {s ws} (h:Run u bo s ws):aZ s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ad,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ch {R} (a:al R) (xs):dA (a :: xs) = bI a + dA xs:=by simp only [dA,List.map_cons,List.sum_cons]
theorem dZ {R} (a:al R) (xs) (k:Bool):dA xs ≤ dA (aA k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bK {R} {a:al R} (h:af a):af (eB a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cf {R} (a:al R):eB (eB a) = a:=by funext r;simp only [eB,Bool.not_not]
theorem eE {R} (a:al R):bI (eB a) = bI a:=by
  have:af (eB a) ↔ af a:=⟨fun h=>cf a ▸ bK h,bK⟩
  by_cases h:af a
  · simp only [bI,h,this.mpr h,ite_true]
  · simp only [bI,h,show ¬af (eB a) from fun x=>h (this.mp x),ite_false]
theorem bu {R u} {O:List (al R)} {a} (hu:u = true) (h:D u O a):D u O (eB a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cf a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bK h))
  · exact Or.inl h
theorem dT {R} {a b:al R} (op) (h:af a) (g:af b):af (ay op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dU {R u} (op) {a b:al R} {O}
    (h:af a ∨ af b) (ha:D u O a) (hb:D u O b):D u O (ay op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [ay,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [ay,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [ay,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [ay,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [ay,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [ay,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [ay,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [ay,ite_true,Bool.or_true]⟩)
theorem bf {R u} {O v} (w:al R) (h:D u O v):D u (w :: O) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem eW {R u} (ac:List (al R)) {p O a b} (op) (hp:Reach u ac p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q aj,Reach u ac q aj ∧ D u aj (ay op a b) ∧
      (∀ v,D u O v → D u aj v) ∧ q + bI a + bI b ≤ p + 1 + bI (ay op a b):=by
  classical
  by_cases c:af a ∨ af b
  · refine ⟨p,O,hp,dU op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:af a <;> by_cases cb:af b
    · simp only [bI,ca,cb,dT op ca cb,ite_true];omega
    · simp only [bI,ca,cb,ite_true,ite_false];omega
    · simp only [bI,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬af a:=fun h=>c (Or.inl h)
    have cb : ¬af b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bf _ h,?_⟩
    simp only [bI,ca,cb,ite_false];omega
theorem dG {R u} {O:List (al R)} {d a b} (hd:aD u d) (ha:D u O a) (hb:D u O b) :
    ∃ op x y,dd d a b = ay op x y ∧ D u O x ∧ D u O y ∧ bI x = bI a ∧ bI y = bI b:=by
  rcases aE hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,eB b,rfl,ha,bu hu hb,rfl,eE b⟩
  · exact ⟨false,eB a,b,rfl,bu hu ha,hb,eE a,rfl⟩
theorem eF {R u} (ac:List (al R)) {p O a b} (d) (hd:aD u d) (hp:Reach u ac p O)
    (ha:D u O a) (hb:D u O b) :
    ∃ q aj,Reach u ac q aj ∧ D u aj (dd d a b) ∧
      (∀ v,D u O v → D u aj v) ∧ q + bI a + bI b ≤ p + 1 + bI (dd d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dG hd ha hb
  rw [e,← cx,← cy]
  exact eW ac op hp hx hy
theorem cZ {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aA k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dm {R u} {bo:al R} (nc : ¬af bo) {s ws}
    (h:Run u bo s ws) (ac:List (al R)) {p O}
    (hp:Reach u ac p O) (hs:dP u O ws) :
    ∃ q aj,Reach u ac q aj ∧ D u aj bo ∧ q + dA ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p O with
  | stop=>exact ⟨p,O,hp,hs _ (List.mem_cons_self ..),by simp only [dA,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bI,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have gq:dP u O _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp gq
    exact ⟨q,W,hW,hv,by simpa only [dA,← (eq.map bI).sum_eq] using hl⟩
  | @two s a b ad op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eF ac op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dP u T (dd op a b :: aA ka a (aA kb b ad)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases cZ hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (cZ hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dy:=dZ a (aA kb b ad) ka
    have hlen' := dZ b ad kb
    rw [ch] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ch,ch]
    omega
def ab (a:aC):al aL:=fun r=>bit r a
def bH (f:al aL):aC:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bd (f:al aL) (r:aL):bit r (bH f) = f r:=by
  simp only [bit,bH,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem ce (v:aC):bH (ab v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bd (ab v) ⟨j,hj⟩
theorem dV (f:al aL):ab (bH f) = f:=by funext r;exact bd f r
theorem g7 (a:aC):ab (eU a) = eB (ab a):=by funext r;exact cm _ _
theorem fM (d:Nat) (a b:aC):ab (bv d a b) = dd d (ab a) (ab b):=by
  funext r;simp only [ab,bT,dd];split_ifs <;> rfl
theorem eJ {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aA d a l).map f = aA d (f a) (l.map f):=by cases d <;> rfl
theorem cC {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aA k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cX (k:Bool) (a:aC) (l:List aC) :
    (aA k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bU (a b:aC) (U:Finset aC) :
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
theorem eH {u} {T:aC} {k S} (h:Live u T k S) (v:List aC)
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
    have bm:=cC kb b ad hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aA];rw [h];exact ar
      · dsimp only [mid,aA];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cC ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aA ka a (aA kb b ad)).toFinset = U
      rw [cX,cX,er]
      exact bU a b U
    have hf:bv d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bv d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bv d a b :: aA ka a (aA kb b ad)).map ab) at progress
    rw [List.map_cons,eJ,eJ,fM] at progress
    have perm:(a :: b :: ad).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem gg (f:al aL):bH (eB f) = eU (bH f):=by
  rw [← ce (eU (bH f)),g7,dV]
theorem eR (d:Bool) (f g:al aL):bH (ay d f g) = bQ d (bH f) (bH g):=by
  apply aR;intro r;rw [bd,bN,bd,bd];cases d <;> rfl
theorem bZ {u} {O:List (al aL)} {a} (h:D u O a) :
    cG u ((O.map bH).map (cq u)) (bH a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bR
    cases b
    · exact Or.inl (aR fun i=>(bd _ i).trans (aU i).symm)
    · exact Or.inr (aR fun i=>(bd _ i).trans (bh i).symm)
  · have:=gg a
    refine Or.inl ?_
    rw [← fL,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dN {u} {ac:List (al aL)} {p O}
    (h:Reach u ac p O) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (O.map bH).map (cq u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (ac.map bH).map (cq u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p O a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eR] at sub
    have rep:=d1 d (bZ ha) (bZ hb)
    obtain ⟨k',S',hk,run',sub'⟩:=d2 (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aP (a:aC):Bool := !(bit 0 a)
theorem fK {u} {w:List aC} (h:w.all aP = true):w.map (cq u) = w:=by
  have e:w.map (cq u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fw (by have hw:=List.all_eq_true.mp h a ha;simp only [aP,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fB {u} {ac:List aC} {p O T} (hp:aB T) (nT:aP T = true) (nR:ac.all aP = true)
    (h:Reach u (ac.map ab) p O) (hit:D u O (ab T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ ac:=by
  have hm:=bZ hit
  rw [ce] at hm
  unfold cG at hm
  rw [fw (by simp only [aP,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dN h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(ac.map ab).map bH = ac:=by simp only [List.map_map,Function.comp_def,ce,List.map_id']
  rw [e,fK nR] at hs
  exact hs
theorem bG {u T k S} (h:Live u T k S) {r s:aL}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bT,bT,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem c8 {u T k S} (h:Live u T k S) (ac:List aC) (a:aC)
    (sub : ∀ v ∈ S,v ∈ ac) (r s:aL) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ ac,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bG h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cI {u T k S} (h:Live u T k S) (none:u = false) {r s:aL}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bT] at hp hn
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
def hL (u:Bool) (ac:List aC) (T:aC) (L:Nat):Prop :=
  ∀ p O,Reach u (ac.map ab) p O → D u O (ab T) → L ≤ p
def ae (u:Bool) (T:aC) (cap:Nat) (S:Finset aC):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def db (T:aC) (ac:List aC) (a:aC):Prop :=
  ∃ r s:aL,bit r T ≠ bit s T ∧ ∀ v ∈ ac,v ≠ a → bit r v = bit s v
theorem df {u ac T L} (hp:aB T) (nT:aP T = true) (nR:ac.all aP = true)
    (essential : ∀ a ∈ ac,db T ac a)
    (noRun:ae u T L ac.toFinset):hL u ac T (L + 1):=by
  intro p O h ha
  obtain ⟨k,S,hk,run,hs⟩:=fB hp nT nR h ha
  have he:ac.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact c8 run ac a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bP {v:aC} (hv:aB v) : ¬af (ab v):=by
  rintro ⟨b,h⟩
  have hr:cG false [] v:=by
    apply bR
    cases b
    · exact Or.inl (aR fun i=>(congrFun h i).trans (aU i).symm)
    · exact Or.inr (aR fun i=>(congrFun h i).trans (bh i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aC:=BitVec.ofNat 64 a
def bw:Nat:=18446744073709551615
def ex (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fF (w p:Nat):ex w p = w.testBit p:=by
  unfold ex
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def ey (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem an (r:aL) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem aq (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bx (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cw (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem g5 {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bY (w p:Nat):ey w (Nat.pow 2 p) = w.testBit p:=by
  unfold ey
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
    rw [g5 hnz];rfl
theorem gi (o a b:Nat):W (nb o a b) = bv o (W a) (W b):=by
  apply aR;intro r;rw [bT,an,an,an]
  by_cases h0:o = 0
  · subst h0;exact aq a b _
  by_cases h1:o = 1
  · subst h1;exact bx a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cw,aq];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [g5 h0,g5 h1,g5 h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cw,aq];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem gl (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aD u e ∧ ∀ a b,bv o a b = bv e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bv,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem hU:W bw = da:=by
  apply aR;intro r;rw [an,bh];revert r;decide +kernel
theorem hO {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def ba (R:List Nat):List aC:=R.map fun i=>W (xN i)
def fQ (u:Bool) (R:List Nat) (T L:Nat):Prop:=hL u (ba R) (W T) L
def bg (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (ba R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ix (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aP (W T) = true ∧ (ba R).Nodup ∧ (ba R).all aP = true ∧
  (∀ a ∈ ba R,db (W T) (ba R) a) ∧ aB (W T)
theorem bM {T R E} (h:bg T R E = true):ix T R:=by
  simp only [bg,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ ba R,db (W T) (ba R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [an,an];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [an,an]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(an 0 T).trans h0;simp only [aP,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(an 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aP,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aU,aU] at hd;exact hd rfl
      · intro hh;rw [hh,bh,bh] at hd;exact hd rfl
theorem iB {u T R E K} (hB:bg T R E = true) (h:ae u (W T) K (ba R).toFinset) :
    fQ u R T (K + 1):=by
  have b:=bM hB
  exact df b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem d6 : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aV (ws:List aC) (a b:aC) (d:Nat) (ka kb:Bool):List aC :=
  bv d a b :: aA ka a (aA kb b ((ws.erase a).erase b))
theorem dX {l:List aC} (h:l.Nodup) (a:aC):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fT {u} {T:aC} {cap:Nat} {ws:List aC} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aD u d → ∀ ka kb,a ≠ b → bv d a b ∉ ws →
      aB (bv d a b) → (aV ws a b d ka kb).length ≤ cap →
      ae u T (cap - 1) (aV ws a b d ka kb).toFinset) :
    ae u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bv d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dp tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ad:=(ws.erase a).erase b
    have er:ad.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ad = (ws.erase a).erase b by rfl,dX (hn.erase _) b,dX hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aA ka a (aA kb b ad)).toFinset = U:=by
      rw [cX,cX,er,he,her]
      exact bU a b U
    have rn:ad.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ad:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ad:=(hn.erase a).not_mem_erase
    have nk:=cC kb b ad rn br
    have ax:a ∉ aA kb b ad:=by cases hkb:kb;exact ar;simp only [aA,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aV ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cC ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aV ws a b d ka kb).toFinset = insert (bv d a b) U:=by
      change (bv d a b :: aA ka a (aA kb b ad)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fZ tail
    have len:(aV ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ep (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bA (ad:List Nat) (a b z:Nat) (ka kb:Bool):List aC:=W z :: aA ka (W a) (aA kb (W b) (ad.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aY (ad:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ad else ad) else bif kb then b :: ad else ad)
theorem dI (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aY ad a b z ka kb).map W).toFinset = (bA ad a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aY,bA,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem e7 (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aY ad a b z ka kb).length = (bA ad a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aY,bA,aA,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem e8 {ad:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aY ad a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ad:=by
  cases ka <;> cases kb <;> simp only [aY,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fY {ad:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bA ad a b z ka kb).Nodup) :
    ((aY ad a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aY ad a b z ka kb).map W).toFinset.card = (bA ad a b z ka kb).length:=by
    rw [dI,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,e7]
def jw:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>jw xs n
theorem eo : ∀ {l:List α} {n:Nat} {x:α},jw l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (eo h)
def hV:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && hV (y :: l)
theorem gj {l:List Nat} (h:hV l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [hV,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [hV,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fR {l:List Nat} (h:hV l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=gj h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>hO (h2 x hx) (h2 y hy) e⟩
def cl (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ae u (W T) k (s.map W).toFinset
theorem eV (u T k):cl u T k []:=fun _ h=>by cases h
theorem dS {u T k D1 D2} (h1:cl u T k D1) (h2:cl u T k D2):cl u T k (D1 ++ D2):=by
  intro st hst;rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma be {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ da) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bw || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bw || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact hU))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem aW {u R T E K W'} (hB:bg T R E = true) (hI:cl u T K W')
    (h:W'.contains (R.map xN) = true):fQ u R T (K + 1):=by
  apply iB hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [ba,List.map_map,Function.comp_def] using this
def X {R S:Type} (rows:S → R) (a:al R):al S:=fun r=>a (rows r)
theorem dW {R S:Type} (rows:S → R) (k:Bool) (a:al R) (ws) :
    (aA k a ws).map (X rows) = aA k (X rows a) (ws.map (X rows)):=by cases k <;> rfl
theorem cM {R S:Type} (rows:S → R) (d) (a b:al R) :
    X rows (dd d a b) = dd d (X rows a) (X rows b):=by unfold dd;split_ifs <;> rfl
theorem es {R S:Type} {u} (rows:S → R) {bo s ws} (h:Run u bo s ws) :
    Run u (X rows bo) s (ws.map (X rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dW,cM] at ih ⊢;exact Run.two op hd ka kb ih
theorem dB {R S:Type} {u} (rows:S → R) {bo s ws} (h:Run u bo s ws)
    (nc : ¬af (X rows bo)) {ac:List (al S)} {p O L}
    (hp:Reach u ac p O) (hs:dP u O (ws.map (X rows)))
    (hl : ∀ q bs,Reach u ac q bs → D u bs (X rows bo) → L ≤ q) :
    L + dA (ws.map (X rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dm nc (es rows h) ac hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aS:=Nat × Nat × List Nat × Bool
def cA (u:Bool) (R:List Nat) (T:Nat) (s:aS):Prop :=
  (∃ (f:aL → aL) (ac:List aC),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ ba R,D u (ac.map ab) (X f (ab a))) ∧
    ¬af (X f (ab (W T))) ∧
    ∀ p O,Reach u (ac.map ab) p O → D u O (X f (ab (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def eP (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eP d l)
def e9 (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>e9 u (bif ep u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eG (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aL → aL) (v:Nat):al aL:=X f (ab (W v))
def PS (u:Bool) (f:aL → aL) (O:List (al aL)) (P:List Nat):Prop := ∀ v ∈ P,D u O (RF f v)
theorem cv (f:aL → aL) (v:Nat) (r:aL):RF f v r = v.testBit (f r).val:=an _ _
theorem dD {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [an] at h;rw [cv,cv]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem et {f:aL → aL}:RF f 0 = fun _=>false:=by funext r;rw [cv];exact Nat.zero_testBit _
theorem gE {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fE {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = eB (RF f m):=by
  funext r;have h:=dom r;rw [an] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cv,cv]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem gn {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bI (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:af (RF f v):=by
      rw [← dD dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,et];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gE dom];exact ⟨true,rfl⟩
    simp only [bI,c,↓reduceIte];exact Nat.le_refl 1
theorem iy {u} {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P v} (hP:PS u f O P)
    (h:av u d P v = true):D u O (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dD dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,et];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gE dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fE dom] at e
    have e' := bu hu e;rwa [cf] at e'
theorem gB {u} {f:aL → aL} {ac O p P} (o a b:Nat) (ho:ep u o = true) (hr:Reach u ac p O) (hP:PS u f O P)
    (ha:D u O (RF f a)) (hb:D u O (RF f b)) :
    ∃ aj,Reach u ac (p + 1) aj ∧ PS u f aj P ∧ D u aj (RF f (nb o a b)) ∧ ∀ v,D u O v → D u aj v:=by
  obtain ⟨e,he,heq⟩:=gl u o ho
  have hn:RF f (nb o a b) = dd e (RF f a) (RF f b):=by unfold RF;rw [gi,heq,fM,cM]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dG (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bf _ (hP v hv),?_,fun v hv=>bf _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fH {u} {f:aL → aL} {O P} (hP:PS u f O P) (i:Nat):D u O (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,et⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem f0 {u} {f:aL → aL} {ac} (cs:List (Nat × Nat × Nat)) {O p P} (hr:Reach u ac p O)
    (hP:PS u f O P) : ∃ aj,Reach u ac (p + cs.length) aj ∧ PS u f aj (e9 u P cs):=by
  induction cs generalizing O p P with
  | nil=>exact ⟨O,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ aj,Reach u ac (p + 1) aj ∧ PS u f aj (bif ep u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:ep u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bf _ (hP v hv)⟩
      · obtain ⟨aj,h1,h2,h3,_⟩:=gB c.1 _ _ ho hr hP (fH hP c.2.1) (fH hP c.2.2)
        refine ⟨aj,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨aj,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bO:=Nat × Nat × Nat × List Nat
def cB (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cB u d m)
def co (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then co u d P vs (Nat.add acc 1)
    else if avD u d P m then co u d P vs acc
    else none
def dn (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def ec (u:Bool) (k:Nat) (ad:List Nat) (a b z:Nat) (ka kb:Bool) (c:bO):Bool :=
  match co u c.1 c.2.2.2 ad 0 with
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
theorem cO {u} {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    D u O (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact iy dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cB u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dD dom v]
    unfold cB at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fE dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bu hn.1 got
      rwa [cf] at out
    · exact got
theorem cP {u} {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {O P} (hP:PS u f O P) :
    ∀ (l:List Nat) (acc s0:Nat),co u d P l acc = some s0 →
      (∀ v ∈ l,D u O (RF f v)) ∧ acc + eP d l = s0
  | [],acc,s0,h=>by
    simp only [co,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eP,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold co at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cP dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cO dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eP d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cP dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cO dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eP d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem hH {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eP d l ≤ dA (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ch];exact Nat.add_le_add (gn dom v) ih
theorem dY {f:aL → aL} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (al aL)) :
    dn d ka a + dA l ≤ dA (aA ka (RF f a) l):=by
  cases ka
  · simp only [dn,aA,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (gn dom a) _
theorem fJ (f:aL → aL) (ad:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bA ad a b z ka kb).map ab).map (X f) =
      RF f z :: aA ka (RF f a) (aA kb (RF f b) (ad.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bA,aA,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gG (u:Bool) (_R:List Nat) (T:Nat) (c:bO):Prop :=
  ∃ (f:aL → aL) (ac:List aC) (O:List (al aL)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬af (X f (ab (W T))) ∧ Reach u (ac.map ab) c.2.2.1 O ∧ PS u f O c.2.2.2 ∧
    ∀ p O,Reach u (ac.map ab) p O → D u O (X f (ab (W T))) → c.2.1 ≤ p
theorem fS {u R T c k ad a b o ka kb} (hc:gG u R T c) (ho:ep u o = true)
    (nd:(bA ad a b (nb o a b) ka kb).Nodup)
    (h:ec u k ad a b (nb o a b) ka kb c = true) :
    ae u (W T) k (bA ad a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,ac,O,dom,nc,hr,hP,lo⟩:=hc
  unfold ec at h
  cases hr0:co u c.1 c.2.2.2 ad 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cP dom hP ad 0 s0 hr0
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
        (eP c.1 ad + cn c.1 (nb o a b)) + (dn c.1 ka a + dn c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dn c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dn c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (ac.map ab) q bank' ∧ PS u f bank' c.2.2.2 ∧ D u bank' (RF f (nb o a b)) ∧
        (∀ v,D u O v → D u bank' v) ∧
        k + q < c.2.1 + ((eP c.1 ad + cn c.1 (nb o a b)) + (dn c.1 ka a + dn c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨aj,n1,n2,n3,n4⟩:=gB o a b ho hr hP (cO dom hP ha') (cO dom hP hb')
        refine ⟨_,aj,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,O,hr,hP,cO dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dP u bank' (((bA ad a b (nb o a b) ka kb).map ab).map (X f)):=by
      rw [fJ]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aA kb (RF f b) (ad.map (RF f)),D u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cO dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cO dom r2 (hka rfl)
        · exact kb' v hv
    have cS:=dB f (eH run _ nd rfl) nc r1 supp lo
    rw [fJ,ch] at cS
    have m1:=dY dom ka a (aA kb (RF f b) (ad.map (RF f)))
    have m2:=dY dom kb b (ad.map (RF f))
    have m3:=hH dom ad
    have m4:=gn dom (nb o a b)
    omega
def bV (u:Bool) (Z:List aS) (c:Nat × List (Nat × Nat × Nat)):bO :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(e9 u (eG s.1 s.2.2.1) c.2).map (cB u s.1))
theorem ed {u d} {f:aL → aL} {O P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f O P):PS u f O (P.map (cB u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cB
  dsimp only
  split
  · rename_i hn
    rw [fE dom]
    simp only [Bool.and_eq_true] at hn
    exact bu hn.1 (hP x hx)
  · exact hP x hx
theorem bi {u R T} {Z:List aS} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cA u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (bV u Z),gG u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,ac,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (ac.map ab) (eG (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dD dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨O,b1,b2⟩:=f0 q.2 (Reach.start (u:=u) (ac:=ac.map ab)) ps
  exact ⟨f,ac,O,dom,nc,by simpa only [bV,Nat.zero_add] using b1,
    by simpa only [bV] using ed dom b2,lo⟩
def bn (f:aL → aL) (a:aC):=bH fun r=>bit (f r) a
theorem aT (f:aL → aL) (a:aC) (r:aL):bit r (bn f a) = bit (f r) a:=bd _ _
theorem fC (f:aL → aL) (d:Nat) (a b:aC):bn f (bv d a b) = bv d (bn f a) (bn f b):=by
  apply aR;intro r;simp only [aT,bT]
theorem fD (f:aL → aL) (onto:Function.Surjective f):Function.Injective (bn f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aT,aT,hr] at he
  exact he
theorem dk (f:aL → aL):bn f zero = zero ∧ bn f da = da:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aT f zero ⟨j,hj⟩).trans ((aU _).trans (aU ⟨j,hj⟩).symm)
  · exact (aT f da ⟨j,hj⟩).trans ((bh _).trans (bh ⟨j,hj⟩).symm)
theorem eI {u T k S} (h:Live u T k S) (f:aL → aL) (onto:Function.Surjective f) :
    Live u (bn f T) k (S.image (bn f)):=by
  have inj:=fD f onto
  obtain ⟨fz,fo⟩:=dk f
  have pp (v) (p:aB v):aB (bn f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bn f (bv d a b) ∉ (insert a (insert b U)).image (bn f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fC] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gJ:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gK:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def iz:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def c9:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cj (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (iz i)) (Nat.land v (gJ i) <<< c9 i)) (Nat.land v (gK i) >>> c9 i)
def fO (i:Nat) (r:aL):aL :=
  if (gJ i).testBit r.val then Fin.ofNat 64 (r.val + c9 i) else
    if (gK i).testBit r.val then Fin.ofNat 64 (r.val - c9 i) else r
def d5 (i:Nat) (r:aL):Prop :=
  ((iz i).testBit r.val = true ∧ (fO i r).val = r.val ∧ (decide (c9 i ≤ r.val) && (gJ i).testBit (r.val - c9 i)) = false ∧ (gK i).testBit (c9 i + r.val) = false) ∨
  ((iz i).testBit r.val = false ∧ c9 i ≤ r.val ∧ (fO i r).val = r.val - c9 i ∧ (gJ i).testBit (r.val - c9 i) = true ∧ (gK i).testBit (c9 i + r.val) = false) ∨
  ((iz i).testBit r.val = false ∧ (fO i r).val = c9 i + r.val ∧ (decide (c9 i ≤ r.val) && (gJ i).testBit (r.val - c9 i)) = false ∧ (gK i).testBit (c9 i + r.val) = true)
theorem cQ : ∀ (i:Fin 5) (r:aL),d5 i.val r ∧ fO i.val (fO i.val r) = r:=by
  unfold d5;decide +kernel
theorem dE (i:Nat) (hi:i < 5) (v:Nat):W (cj i v) = bn (fO i) (W v):=by
  apply aR;intro r;rw [an,aT,an]
  have e:(cj i v).testBit r.val = (((v.testBit r.val && (iz i).testBit r.val) ||
      (decide (c9 i ≤ r.val) && (v.testBit (r.val - c9 i) && (gJ i).testBit (r.val - c9 i)))) ||
      (v.testBit (c9 i + r.val) && (gK i).testBit (c9 i + r.val))):=by
    have s1:((Nat.land v (gJ i) <<< c9 i).testBit r.val) =
        (decide (c9 i ≤ r.val) && (Nat.land v (gJ i)).testBit (r.val - c9 i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gJ i))
    have s2:((Nat.land v (gK i) >>> c9 i).testBit r.val) =
        (Nat.land v (gK i)).testBit (c9 i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gK i))
    unfold cj;rw [bx,bx,s1,s2,aq,aq,aq]
  rw [e]
  rcases (cQ ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (fO i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (c9 i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (fO i r).val = r.val - c9 i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (fO i r).val = c9 i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (c9 i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bD (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cj i v) v
theorem d0 : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bD l a) = W (bD l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cj i a) = W (cj i b):=d0 l hl' h
    rw [dE i hi a,dE i hi b] at e
    apply aR;intro r
    have e' := congrArg (bit (fO i r)) e
    rw [aT,aT,(cQ ⟨i,hi⟩ r).2] at e'
    exact e'
def eQ (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bD l T) T
theorem fx {u T k} (l:List Nat) (hT:eQ T l = true) (s:List Nat)
    (h:ae u (W T) k ((s.map (bD l)).map W).toFinset):ae u (W T) k (s.map W).toFinset:=by
  simp only [eQ,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ae u (W (bD l T)) k ((s.map (bD l)).map W).toFinset),
      ae u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bD [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ae u (W (cj i T)) k ((s.map (cj i)).map W).toFinset:=by
        apply ih hl' (cj i T) (s.map (cj i))
        have e1:(s.map (cj i)).map (bD l) = s.map (bD (i :: l)):=by rw [List.map_map];rfl
        have e2:bD l (cj i T) = bD (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (fO i):=fun r=>⟨fO i r,(cQ ⟨i,hi⟩ r).2⟩
      have r2:=eI run (fO i) onto
      rw [← dE i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cj i)).map W).toFinset = (s.map W).toFinset.image (bn (fO i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dE i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev jz:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev gh:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bB (q:jz):gh :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def iA (T:Nat) (q:jz):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  ex T q.1 && ex T q.2.2.2.1 && ex T q.2.2.2.2.2 &&
  !(ex T q.2.1) && !(ex T q.2.2.1) && !(ex T q.2.2.2.2.1)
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
theorem dF (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bE (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dF b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem du {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem d8 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aq,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dv {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← d8 hv]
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
def aO (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aO N m) (Nat.pow 2 N))
theorem c6 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aO N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aO,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c6 N m x hx
    change x * (1 + aO N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aO N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aO N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aO N m * x * 2 ^ N < 2 ^ N + aO N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aO N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aO N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aO N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem c7 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aO N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aO N (m + 1)) = 2 ^ N * Nat.mul x (aO N m) + x:=by
      change x * (1 + aO N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aO N m)]
      rw [Nat.mul_comm (aO N m) x,Nat.mul_comm (x * aO N m) (2 ^ N)]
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
      exact c7 N m x hx i' j (by omega) hj
def bk (bS aX:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif ey w m then bS else 0) (Nat.mul (bk bS aX w ms) aX)
theorem eL (N w:Nat) : ∀ P:List Nat,
    bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bk,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eL N w ps
    simp only [List.map_cons,bk,List.length_cons,Nat.succ_mul,bY]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eM (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bk,bx,bY]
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
      have gq:i' * N + N + j - N = i' * N + j:=by omega
      rw [gq]
      exact eM N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ao (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif ey w m then 1 else 0) (Nat.mul (ao w ms) 2)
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
theorem dt (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ao w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ao,bx,bY]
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cI run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [an];exact hpi.2) (by rw [an];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [an] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bG run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [an,an,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [an,an];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dg:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dg fuel mid (xs.take mid)) (dg fuel (Nat.sub n mid) (xs.drop mid))
def bt (l:List α):Index α:=dg 16 l.length l
def cV:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>jw xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cV l i else cV r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cJ {ez:Index α} {i:Nat} {x:α} (h:cV ez i = some x) :
    x ∈ Index.flatten ez:=by
  induction ez generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact eo h
    | inr mid =>
      simp only [cV] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bO × List jz × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bO:=t.1
def Tabs.kws (t:Tabs):List jz:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ef (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bO) (_kwms:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ad:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cV cuts i with
    | some c=>ec u k ad a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match jw perms (Nat.div d nl),cV nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aY ad a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bD l w) s))
    | _,_=>false
def aH:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aH ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cT (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bO) (aG:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (H aw:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m au) then some hs
  else match hs with
    | h :: hs' => if ef u k n0 n1 nl cuts aG perms nx (H ++ aw) a b z ka kb h then some hs' else none
    | []=>none
def aI (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bO) (aG:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cK dC ah kz:Nat) (H aw hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor ah kz
  match cT u au k rlen n0 n1 nl cuts aG perms nx H aw a b z true true (Nat.lor m0 (Nat.lor cK dC)) hs with
  | none=>none
  | some hs1 =>
  match cT u au k rlen n0 n1 nl cuts aG perms nx H aw a b z true false (Nat.lor m0 cK) hs1 with
  | none=>none
  | some hs2 =>
  match cT u au k rlen n0 n1 nl cuts aG perms nx H aw a b z false true (Nat.lor m0 dC) hs2 with
  | none=>none
  | some hs3 =>
  cT u au k rlen n0 n1 nl cuts aG perms nx H aw a b z false false m0 hs3
def bC (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bO) (aG:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cK b ub vb dC ah:Nat) (H aw hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bw || mem1 z0 s then some hs
      else aI true au k rlen n0 n1 nl cuts aG perms nx a b z0 cK dC ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aw hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bw || mem1 z1 s then some hs1
      else aI true au k rlen n0 n1 nl cuts aG perms nx a b z1 cK dC ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aw hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bw || mem1 z2 s then some hs2
      else aI true au k rlen n0 n1 nl cuts aG perms nx a b z2 cK dC ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aw hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bw || mem1 z3 s then some hs3
    else aI true au k rlen n0 n1 nl cuts aG perms nx a b z3 cK dC ah (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) H aw hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bw || mem1 z0 s then some hs
      else aI false au k rlen n0 n1 nl cuts aG perms nx a b z0 cK dC ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aw hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bw || mem1 z1 s then some hs1
    else aI false au k rlen n0 n1 nl cuts aG perms nx a b z1 cK dC ah (Nat.land (Nat.lor ua ub) (Nat.land va vb)) H aw hs1
def eY (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bO) (aG:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cK:Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dC) :: bs,_ :: aw,_ :: sfs,aJ,hs =>
    let hF:=match sfs with | x :: _=>x | []=>0
    let ah:=Nat.lor aJ hF
    match bC u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK b ub vb dC ah H aw hs with
    | none=>none
    | some hs' => eY u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK (b :: H) bs aw sfs (Nat.lor aJ dC) hs'
  | _,_,_,_,hs=>some hs
def fW (u:Bool) (au k rlen n0 n1 nl:Nat) (cuts:Index bO) (aG:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (H:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cK) :: as,_ :: asWs,_ :: sfs,aJ,hs =>
    match eY u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK H as asWs sfs aJ hs with
    | none=>none
    | some hs' => fW u au k rlen n0 n1 nl cuts aG perms nx s (a :: H) as asWs sfs (Nat.lor aJ cK) hs'
  | _,_,_,_,hs=>some hs
def iC (u:Bool) (bS aX cp au:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bk bS aX w PM
  let vw:=Nat.mul (ao w QM) cp
  let vw' := bif u then vw else Nat.sub au vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def hG (u:Bool) (T:Nat) (k n0 n1 nl bS aX cp au:Nat) (PM QM:List Nat)
    (cuts:Index bO) (aG:Index gh)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(hV s && !(mem1 T s)) then none
  else
    let cN:=s.map (iC u bS aX cp au PM QM)
    fW u au k (s.length - 2) n0 n1 nl cuts aG perms nx s [] cN s (aH cN) 0 hs
def cg (u:Bool) (T k n0 n1 nl bS aX cp au:Nat) (PM QM:List Nat)
    (cuts:Index bO) (aG:Index gh) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match hG u T k n0 n1 nl bS aX cp au PM QM cuts aG perms nx s hs with
    | none=>false
    | some hs' => cg u T k n0 n1 nl bS aX cp au PM QM cuts aG perms nx ss hs'
abbrev bq (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gG u R T c) ∧ t.kws.all (iA T) = true ∧ t.perms.all (eQ T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dQ (T:Nat) (t:Tabs):Bool :=
  t.kws.all (iA T) && t.perms.all (eQ T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ex T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ex T n))
theorem bL {u R T t} (hc : ∀ c ∈ t.cuts,gG u R T c) (h:dQ T t = true):bq u R T t:=by
  simp only [dQ,fF,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem eZ {u R T t k aj o ad a b ja jb i} {ct:Index bO} {nx:Index (List Nat)} (ht:bq u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ s ∈ aj,ae u (W T) k (s.map W).toFinset)
    (ho4:ep u o = true) (nk:(bA ad a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aY ad a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ef u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx ad a b (nb o a b) ja jb i = true) :
    ae u (W T) k (bA ad a b (nb o a b) ja jb).toFinset:=by
  unfold ef at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:jw t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cV nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) aj.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dy,hall0⟩:=hi
        have hall : ∀ x ∈ aY ad a b (nb o a b) ja jb,mem1 (bD l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (eo hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eQ,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dI]
        apply fx l hsym
        have gq:(((aY ad a b (nb o a b) ja jb).map (bD l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aY ad a b (nb o a b) ja jb).map (bD l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bD l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,d0 l hlt5 he⟩
          exact hgen _ (fY nk)
        have hcard:(s.map W).toFinset.card ≤ (((aY ad a b (nb o a b) ja jb).map (bD l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dy]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le gq hcard]
        exact hn s (hnx ▸ cJ hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cV ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fS (ht.1 q (hct ▸ cJ hg)) ho4 nk hi
def cR (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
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
theorem dK (u:Bool) (P Q:List Nat):ag u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aF {u P Q m1 m2 l1 l2} (h1:ag u P Q m1 l1) (h2:ag u P Q m2 l2) :
    ag u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bx,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bj {u P Q x} (hx:cR u P Q x):ag u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem hK (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ao w (Q.map (Nat.pow 2))) (aO Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cR u P Q (w,bk (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bk (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bk (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bk (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ao w (Q.map (Nat.pow 2))) (aO N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eL N w P
  have hvw:vw < 2 ^ (M * N):=c6 N M (ao w (Q.map (Nat.pow 2))) (cu w Q)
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
  have etu:=eM N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [c7 N M (ao w (Q.map (Nat.pow 2))) (cu w Q) i j hi hj,dt w Q j hj]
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
    rw [Bool.cond_false,aq,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cw,etu,etv']
    simp only [↓reduceIte]
theorem d4 (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cR u P Q x) →
    ag u P Q ((aH ws).headD 0) (ws.map Prod.fst)
  | [],_=>dK u P Q
  | x :: xs,hxs=>by
    have ih:=d4 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bj (hxs x (List.mem_cons_self ..))
    unfold aH
    cases hs:aH xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bx,Nat.zero_testBit,Bool.or_false]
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
theorem eg {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ag u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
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
  · rw [aq,dv hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cw,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bc (ad:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ad ++ z :: aA ja a (aA jb b [])).map W).toFinset = (bA ad a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bA,aA,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cU {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bO} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {H aw hs hs' : List Nat} {extra:List Nat}
    (ht:bq u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ae u (W T0) k (sx.map W).toFinset)
    (ho4:ep u o = true) (nk:(bA (H ++ aw) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aY (H ++ aw) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (H ++ aw).length) (hfit:(H ++ aw).length + (bl ja + bl jb) ≤ k)
    (hmc:ag u t.mts t.xts m ((H ++ aw) ++ extra))
    (hefin:(((H ++ aw) ++ extra).map W).toFinset = (bA (H ++ aw) a b (nb o a b) ja jb).toFinset)
    (hbr:cT u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
      H aw a b (nb o a b) ja jb m hs = some hs') :
    ae u (W T0) k (bA (H ++ aw) a b (nb o a b) ja jb).toFinset:=by
  unfold cT at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ef u k t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx (H ++ aw) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact eZ ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dJ ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem d9 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bO} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cK dC ah kz:Nat} {H aw hs hs' : List Nat}
    (ht:bq u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ae u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aD u o)
    (hperm:(a :: b :: (H ++ aw)).Perm s)
    (hfit:(H ++ aw).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ag u t.mts t.xts ah (H ++ aw))
    (hka:ag u t.mts t.xts cK [a]) (hkb:ag u t.mts t.xts dC [b])
    (hkz:ag u t.mts t.xts kz [nb o a b])
    (hchk:aI u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
      a b (nb o a b) cK dC ah kz H aw hs = some hs') :
    ae u (W T0) k (bA (H ++ aw) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:ep u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [ep,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (H ++ aw)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bA (H ++ aw) a b z ja jb).Nodup:=by
    have n1:=cC jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aA jb (W b) ((H ++ aw).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aA,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cC ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (H ++ aw)).map W:=by
      rcases cZ hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases cZ h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aY (H ++ aw) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases e8 hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aI at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (H ++ aw).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set au:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=aj.length
  set cuts:=ct
  set aG:=bt (t.kws.map bB)
  set m0:=Nat.lor ah kz
  cases h1:cT u au k (s.length - 2) n0 n1 nl cuts aG t.perms nx H aw a b z true true (Nat.lor m0 (Nat.lor cK dC)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cT u au k (s.length - 2) n0 n1 nl cuts aG t.perms nx H aw a b z true false (Nat.lor m0 cK) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cT u au k (s.length - 2) n0 n1 nl cuts aG t.perms nx H aw a b z false true (Nat.lor m0 dC) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cU ht hct hnx hn opk nk sub rlen_eq hfit (aF hkR hkz) (bc (H ++ aw) a b z false false) hchk
        · exact cU ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aF (aF hkR hkz) hkb;rwa [List.append_assoc] at h) (bc (H ++ aw) a b z false true) h3
        · exact cU ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aF (aF hkR hkz) hka;rwa [List.append_assoc] at h) (bc (H ++ aw) a b z true false) h2
        · exact cU ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aF (aF hkR hkz) (aF hka hkb);rwa [List.append_assoc] at h) (bc (H ++ aw) a b z true true) h1
theorem eN {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {aj:List (List Nat)} {ct:Index bO} {nx:Index (List Nat)} {s:List Nat} {a ua va cK b ub vb dC ah o:Nat} {ja jb:Bool}
    {H aw hs hs_out:List Nat}
    (ht:bq u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj) (hn : ∀ sx ∈ aj,ae u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aD u o)
    (hperm:(a :: b :: (H ++ aw)).Perm s) (hfit:(H ++ aw).length + (bl ja + bl jb) ≤ k)
    (ha:cR u t.mts t.xts (a,ua,va,cK)) (hb:cR u t.mts t.xts (b,ub,vb,dC))
    (hkR:ag u t.mts t.xts ah (H ++ aw))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ da)
    (hpk:bC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
      s a ua va cK b ub vb dC ah H aw hs = some hs_out) :
    ae u (W T) k (bA (H ++ aw) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    d9 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bj ha) (bj hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
        else aI false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
          a b (Nat.land a b) cK dC ah (Nat.land (Nat.land ua ub) (Nat.lor va vb)) H aw hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=be hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dL (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aq,aq,bx,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aq,aq];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=be hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bw || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dL (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aq,bx,aq,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bx,bx];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s then some hs
        else aI true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
          a b (Nat.land a b) cK dC ah (Nat.xor (Nat.land ua ub) (Nat.land va vb)) H aw hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bw || mem1 (Nat.lor a b) s then some hs1
          else aI true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
            a b (Nat.lor a b) cK dC ah (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) H aw hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bw || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aI true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cK dC ah (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) H aw hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bw || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=eg (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aq,aq];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bw || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=eg (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bx,bx];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bw || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=eg (u:=true) (z:=nb 2 a b) (@bX ua ub _ ha.1) (@bX va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bE,bE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cw,aq,cw,aq]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=be hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bw || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=eg (u:=true) (z:=nb 3 a b) (@bX ub ua _ hb.1) (@bX vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bE,bE,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cw,aq,cw,aq]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fI {u:Bool} {au k rlen n0 n1 nl:Nat} {cuts:Index bO} {aG:Index gh}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cK:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aJ:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cR u P Q x) → ag u P Q aJ H →
    eY u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK H ws wsWs (aH ws) aJ hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
      ag u P Q ah (pW ++ bW) ∧
      bC u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK w.1 w.2.1 w.2.2.1 w.2.2.2 ah pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs H aJ hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cR u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cR u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=d4 u P Q tl htl
      unfold eY at hgo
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
        have hsf_cov:ag u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aF hkP hsf_cov
        cases hpk_eq:bC u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aJ sf) H tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨H,tlWs,Nat.lor aJ sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ag u P Q (Nat.lor aJ hd.2.2.2) (hd.1 :: H):=by
              have hc:=aF (bj hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aJ = Nat.lor aJ hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : eY u au k rlen n0 n1 nl cuts aG perms nx s a ua va cK (hd.1 :: H) tl tlWs (aH tl) (Nat.lor aJ hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: H) (Nat.lor aJ hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,ah,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gI {u:Bool} {au k rlen n0 n1 nl:Nat} {cuts:Index bO} {aG:Index gh}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs H:List Nat) (aJ:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cR u P Q x) → ag u P Q aJ H →
    fW u au k rlen n0 n1 nl cuts aG perms nx s H ws wsWs (aH ws) aJ hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bC u au k rlen n0 n1 nl cuts aG perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 ah pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (ah:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (H ++ ws.map Prod.fst) ∧
        ag u P Q ah (pW ++ bW) ∧
        bC u au k rlen n0 n1 nl cuts aG perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 ah pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs H aJ hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cR u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cR u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fW at hgo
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
        cases hbk0:eY u au k rlen n0 n1 nl cuts aG perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (sf :: sfs) aJ hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:eY u au k rlen n0 n1 nl cuts aG perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 H tl tlWs (aH tl) aJ hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fI tl tlWs H aJ hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩:=fI tl tlWs H aJ hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,ah,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ag u P Q (Nat.lor aJ hd.2.2.2) (hd.1 :: H):=by
              have hc:=aF (bj hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aJ = Nat.lor aJ hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fW u au k rlen n0 n1 nl cuts aG perms nx s (hd.1 :: H) tl tlWs (aH tl) (Nat.lor aJ hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: H) (Nat.lor aJ hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: H) ++ tl.map Prod.fst).Perm (H ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,ah,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,ah,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem iw {u R T E t k aj s hs hs_out} {ct:Index bO} {nx:Index (List Nat)} (hB:bg T R E = true) (ht:bq u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ae u (W T) k (sx.map W).toFinset)
    (h:hG u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aO t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bt (t.kws.map bB)) t.perms nx s hs = some hs_out) :
    ae u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bM hB
  unfold hG at h
  dsimp only at h
  cases hpre:hV s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fR ha
    have lt:=(gj ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=hO (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cN:=s.map (iC u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aO t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cN.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cN,cR u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact hK u t.mts t.xts (lt w hw)
    apply fT ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dy
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cN,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cN,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : fW u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
        s [] cN s (aH cN) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gI cN s [] 0 hs hs_out hfst.symm hwinfo (dK u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb},
        cR u t.mts t.xts (p1,u1,v1,k1) → cR u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ag u t.mts t.xts ah (pW ++ bW) →
        bC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) aj.length ct (bt (t.kws.map bB)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 ah pW bW hs' = some hs_r →
        aD u o → W (nb o p1 p2) = bv d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ae u (W T) k (bA (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW ah hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eN ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,ah,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dy;unfold aV at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (gi d a c) fits
      have e:(aV (s.map W) (W a) (W c) d ka kb).toFinset = (bA (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aV bA;rw [gi];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dy;unfold aV at h
        cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fU hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [gi];exact (eC hd _ _).symm) fits
      have e:(aV (s.map W) (W a) (W c) d ka kb).toFinset = (bA (pW ++ bW) c a (nb (de d) c a) kb ka).toFinset:=by
        unfold aV bA;rw [gi,eC hd];ext v;cases ka <;> cases kb <;> simp only [aA,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cY {u R T E t k aj} {ct:Index bO} {nx:Index (List Nat)} (hB:bg T R E = true) (ht:bq u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = aj)
    (hn : ∀ sx ∈ aj,ae u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cg u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aO t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bt (t.kws.map bB)) t.perms nx Ws hs = true →
    cl u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cg at hl
    cases h1:hG u T k t.cuts.length (t.cuts.length + t.kws.length) aj.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aO t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bt (t.kws.map bB)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact iw hB ht hct hnx hn h1
      · exact cY hB ht hct hnx hn ss hs' hl st hst
def gm (t:Tabs) (n0 n1 bS M N aX cp au:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aX (Nat.pow 2 t.xts.length) &&
  Nat.beq bS (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cp (aO t.xts.length t.mts.length) &&
  Nat.beq au (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def d7 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bS M N aX cp au:Nat) (PM QM:List Nat) (cuts:Index bO) (aG:Index gh):Prop :=
  bg T R E = true ∧ bq u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aX = Nat.pow 2 t.xts.length ∧
  bS = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cp = aO t.xts.length t.mts.length ∧
  au = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aG = bt (t.kws.map bB)
theorem aQ {u R T E t n0 n1 bS M N aX cp au PM QM cuts} (hB:bg T R E = true) (ht:bq u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:gm t n0 n1 bS M N aX cp au PM QM = true) :
    d7 u R T E t n0 n1 bS M N aX cp au PM QM cuts (bt (t.kws.map bB)):=by
  simp only [gm,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dz {u R T E t k aj Wpart n0 n1 nl bS M N aX cp au PM QM cuts aG} {nx:Index (List Nat)}
    (hs:List Nat) (hC:d7 u R T E t n0 n1 bS M N aX cp au PM QM cuts aG)
    (hI:cl u T k aj) (hnl:nl = aj.length) (hnx:(Index.flatten nx) = aj)
    (h:cg u T k n0 n1 nl bS aX cp au PM QM cuts aG t.perms nx Wpart hs = true) :
    cl u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cY hB ht ecuts hnx hI Wpart hs h
def hR (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def g8 (T:Nat):Nat:=if T.testBit 0 then T ^^^ bw else T
def ai:List aC:=ba [0,1,2,3,4,5]
def cd (r:aL) (i:Fin 6):Bool:=bit r (ai.getD i.val zero)
theorem hJ:List.ofFn (fun i:Fin 6=>ai.getD i.val zero) = ai:=rfl
theorem hD (r:aL):List.ofFn (cd r) = ai.map (bit r):=by rw [← hJ,List.map_ofFn];rfl
theorem gF : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem d3 (r:aL) (i:Fin 6):cd r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (an r (xN 0)).trans (d6 0 r)
  | ⟨1,_⟩=>exact (an r (xN 1)).trans (d6 1 r)
  | ⟨2,_⟩=>exact (an r (xN 2)).trans (d6 2 r)
  | ⟨3,_⟩=>exact (an r (xN 3)).trans (d6 3 r)
  | ⟨4,_⟩=>exact (an r (xN 4)).trans (d6 4 r)
  | ⟨5,_⟩=>exact (an r (xN 5)).trans (d6 5 r)
theorem gf (r:aL):PEqualNP.MetaComplexity.tableIndex (cd r) = r.val:=by
  have he:cd r = fun i:Fin 6=>r.val.testBit i.val:=funext (d3 r)
  rw [he];exact gF r
theorem eS (T:Nat) : ∀ r:aL,bit r (W T) = hR T (cd r):=by
  intro r;rw [an];simp only [hR,gf]
theorem fP (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aL) :
    bit r ((bJ C.gates ai).getD i zero) = (C.wires (List.ofFn (cd r))).getD i false:=by
  rw [← gk,ee _ _ _ (fun g hg=>(h g hg).1),hD];rfl
def fN (b0 b1 b2 b3 b4 b5:Bool):aL :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem ew (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cd (fN b0 b1 b2 b3 b4 b5) i =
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
theorem eO (x:Fin 6 → Bool) :
    cd (fN (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [ew]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem eT {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bJ C.gates ai).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = hR T x:=by
  have heq' : (bJ C.gates ai).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eO x]
  change (C.wires (List.ofFn (cd (fN (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fP C h C.output (fN (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',eS]
theorem gC {T_raw:Nat} {E} (hB:bg (if T_raw.testBit 0 then T_raw ^^^ bw else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aN g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = hR T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aN g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bw else T_raw)) k ai.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bw else T_raw
  have b:=bM hB
  have goalEq:(bJ C.gates ai).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aL:=⟨j,hj⟩
    exact (fP C legal C.output r).trans ((computes (cd r)).trans (eS T_raw r).symm)
  have hnorm:cq u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(an 0 T_raw).trans hb0
      rw [ht,fw hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bw:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(an 0 T_raw).trans hb0
      rw [ht];unfold cq;simp only [hbw,Bool.true_and,ite_true]
      apply aR;intro r;rw [cm,an,an]
      have hfr:bw.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cW (u:=u) (bJ C.gates ai) C.output
  unfold cG at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gH (u:=u) C.gates ai legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ai at sub
  rw [fK b.2.2.2.1] at sub
  have eq:S = ai.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact c8 run ai a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem go {u:Bool} {T L:Nat} {E} (hB:bg T [0,1,2,3,4,5] E = true) (low:fQ u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ai.toFinset:=by
  intro k small run
  have nd:ai.Nodup:=(bM hB).2.2.1
  have steps:=eH run ai nd rfl
  obtain ⟨q,O,built,hit,_⟩:=dm (bP (bM hB).2.2.2.2.2) steps (ai.map ab) Reach.start (fun _ h=>Or.inl h)
  have cS:=low q O built hit
  omega
theorem fV (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bz (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact fV g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ci (gs:List Gate)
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
private lemma dx (gs:List Gate) (h:gs.countP aN = 1) :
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
private lemma dM {wa wb:List Bool} {va vb:Bool} (dy:wa.length = wb.length)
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
private lemma ea (gs:List Gate) :
    gs.countP aN + gs.countP (fun q => !aN q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aN g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def hS (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dl {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (g8 T) Tp = true)
    (hnm:hS T p0 p1 p2 p3 = true)
    (hB:bg Tp [0,1,2,3,4,5] E = true)
    (hf:fQ true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (hR T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bw else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bg (if T.testBit 0 then T ^^^ bw else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [hS,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold hR;have:=gF ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aN) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aN g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bz C.gates (ci C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cD p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aN = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dx C.gates h1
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
        bz pre (ci pre lgpre hpre) (x p0) (x p1) rfl (cD p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bz pre (ci pre lgpre hpre) (x p1) (x p2) rfl (cD p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bz pre (ci pre lgpre hpre) (x p2) (x p3) rfl (cD p2 p3 h23)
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
        have hstep23:=dM l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bz post (ci post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=cc g hgop hpre01 hv1
        have hstep01:=dM l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bz post (ci post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=ea C.gates
  have lt:C.gates.countP (fun q => !aN q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=gC hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact go hB hf k (by omega) (hTpEq ▸ run)
def dH (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dH base n (Nat.div w base)
def fX (base jx:Nat) (jy:List Nat):List Nat :=
  jy.flatMap (dH base jx)
def eh (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cr (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ex (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ex c 0
def ei (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cr (eh m i) r then Nat.pow 2 i else 0)) 0) 64

def dq (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=eh m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ex (xN i) (ei m r) == cr c r)) &&
  (List.range 64).all (fun r=>let q:=ei m r;ex d q && ((ex T q ^^ fl) == ex G r))
theorem dr {R T R' E' G d k vs m fl} (b:bg G R' E' = true) (lo:fQ true R' G k)
    (h:dq R T R' G d vs m fl = true):cA true R T (d,k,vs,fl):=by
  have bp:=bM b
  simp only [dq,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fF] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aL → aL:=fun r=>⟨ei m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aL):bit (f r) (W d) = true:=(an _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ ba R,D true ((ba R').map ab) (X f (ab a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=eh m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cr c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [an]
      exact (he r.val r.isLt).trans (by simp only [cr,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:D true ((ba R').map ab) (ab (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:X f (ab (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ex c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ex c 0)
        rw [an,an]
        exact (he r.val r.isLt).trans (by simp only [cr,hc,Bool.cond_false,j,fF])
      rw [e]
      cases hp:ex c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bu rfl av
  have e:X f (ab (W T)) = if fl then eB (ab (W G)) else ab (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [an]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (an _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (ei m r.val) = !(bit r (W G))
      rw [an,← hr,Bool.not_not]
  refine ⟨⟨f,ba R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bP bp.2.2.2.2.2
    · intro hc
      apply bP bp.2.2.2.2.2
      rw [← cf (ab (W G))]
      exact bK hc
  · rw [e]
    cases fl
    · exact lo
    · intro p O hp ha
      change D true O (eB (ab (W G))) at ha
      have hh:=bu rfl ha
      rw [cf] at hh
      exact lo p O hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fX b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bt ((U b n ws).take len)
def eX (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ad:=Nat.div w base
    let gates:=(dH 256 count ad).map eX
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ad (Nat.pow 256 count))
def dR (dict:Index Nat) (cS:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cS then dR dict cS xs ((cV dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dR dict cS xs ((row.take (Nat.sub x cS)).reverse)
def F (dict:Index Nat) (cS:Nat) (ws:List Nat):List (List Nat) :=
  dR dict cS ws []
abbrev L:=cl true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=eV true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=dS hd he
theorem S {T R E t n0 n1 bS M N aX cp au PM QM cuts aG k iv nl} {nx:Index (List Nat)}
    (hc:d7 true R T E t n0 n1 bS M N aX cp au PM QM cuts aG)
    (hp:L T k iv) (hn:nl = iv.length) (hx:Index.flatten nx = iv)
    (d:List (List Nat)) (hs:List Nat)
    (h:cg true T k n0 n1 nl bS aX cp au PM QM cuts aG t.perms nx d hs = true) :
    L T (k + 1) d :=
  dz hs hc hp hn hx h
abbrev ck:=BinaryTree (Option Nat)
abbrev V (value:Nat):ck := .node (some value) .nil .nil
abbrev J (left right:ck):ck := .node none left right
def dc:Nat → Nat → List Nat → List ck → ck
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ad:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dc fuel ad more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dc fuel ad xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):ck :=
  dc len shape (U b n ws) []
def dO:ck → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dO l (Nat.div w 2) else dO r (Nat.div w 2)
def dj (ez:ck) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ad):=dO ez w
      if Nat.beq v escape then Nat.mod ad b :: dj ez escape b fuel (Nat.div ad b)
      else v :: dj ez escape b fuel ad
def Y (ez:ck) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dj ez escape b 512)
abbrev ak R T (ss:List aS) := ∀ s ∈ ss,cA true R T s
theorem eA {R T}:ak R T []:=fun _ h=>by cases h
theorem dw {R T s ss} (h:cA true R T s) (hs:ak R T ss) :
    ak R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bg T R E = true
abbrev Lo R T k:=fQ true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  d7 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aO n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aM (z:List aS):Index (Nat × List (Nat × Nat × Nat)) → Index bO
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (bV true z))
  | .node (.inr k) l r=>Index.branch k (aM z l) (aM z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem az (z b):Index.flatten (aM z b) = (Index.flatten b).map (bV true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aM,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 239 18446744073709551616 32 [0x1e1e1e1e1e1e1e1e130013001300130011ee11ee11ee11ee11101110111011101100110011001100105010501050105010101010101010100ff00ff00ff00ff00fcc0fcc0fcc0fcc0faa0faa0faa0faa0f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f000f000f000f000eee0eee0eee0eee0e0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0cae0cae0cae0cae0c0e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0ace0ace0ace0ace0a0a0a0a0a0a0a0a08aa08aa08aa08aa00fc00fc00fc00fc00fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00ec00ec00ec00ec00cc00cc00cc00cc00ae00ae00ae00ae00aa00aa00aa00aa,0x445444544454445444444444444444443f2a3f2a3f2a3f2a3f0e3f0e3f0e3f0e3f0a3f0a3f0a3f0a3f003f003f003f003b0a3b0a3b0a3b0a33f033f033f033f033cc33cc33cc33cc33aa33aa33aa33aa33303330333033303322332233223322332033203320332033103310331033103302330233023302330033003300330032fa32fa32fa32fa3232323232323232322232223222322230ba30ba30ba30ba303030303030303030103010301030102f222f222f222f22232223222322232222f222f222f222f222ee22ee22ee22ee22aa22aa22aa22aa223222322232223222222222222222221f0e1f0e1f0e1f0e1f0a1f0a1f0a1f0a1f001f001f001f00,0x88aa88aa88aa88aa888888888888888880f080f080f080f080cc80cc80cc80cc777077707770777077447744774477447700770077007700753075307530753073507350735073505f4c5f4c5f4c5f4c5f005f005f005f005d0c5d0c5d0c5d0c55f055f055f055f055cc55cc55cc55cc55aa55aa55aa55aa55505550555055505544554455445544554055405540554055105510551055105504550455045504550055005500550054fc54fc54fc54fc54545454545454545444544454445444510051005100510050dc50dc50dc50dc50505050505050504f444f444f444f444e4e4e4e4e4e4e4e4c4c4c4c4c4c4c4c454445444544454444f444f444f444f4,0xbfaabfaabfaabfaabbbabbbabbbabbbabbb0bbb0bbb0bbb0bbaabbaabbaabbaabb00bb00bb00bb00bababababababababa30ba30ba30ba30b3a0b3a0b3a0b3a0afaaafaaafaaafaaaf8caf8caf8caf8caf00af00af00af00aeaeaeaeaeaeaeaeae0cae0cae0cae0cae00ae00ae00ae00aafeaafeaafeaafeaafaaafaaafaaafaaaf0aaf0aaf0aaf0aaeeaaeeaaeeaaeeaaccaaccaaccaaccaaaaaaaaaaaaaaaaaa88aa88aa88aa88aa08aa08aa08aa08aa00aa00aa00aa00a8fca8fca8fca8fca2a2a2a2a2a2a2a2a0f0a0f0a0f0a0f0a0eca0eca0eca0eca0a0a0a0a0a0a0a08f888f888f888f888a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc,0xe0eee0eee0eee0eee0e0e0e0e0e0e0e0e0a0e0a0e0a0e0a0dfccdfccdfccdfccdddcdddcdddcdddcddd0ddd0ddd0ddd0ddccddccddccddccdd88dd88dd88dd88dd00dd00dd00dd00dcdcdcdcdcdcdcdcdc50dc50dc50dc50d5c0d5c0d5c0d5c0cfcccfcccfcccfcccf8acf8acf8acf8acf00cf00cf00cf00cecececececececece0ace0ace0ace0accfeccfeccfeccfeccfcccfcccfcccfcccf0ccf0ccf0ccf0cceecceecceecceeccccccccccccccccccaaccaaccaaccaacc88cc88cc88cc88cc80cc80cc80cc80cc44cc44cc44cc44cc00cc00cc00cc00c8fac8fac8fac8fac0f0c0f0c0f0c0f0c0eac0eac0eac0eac0e0c0e0c0e0c0e0c0c0c0c0c0c0c0c0,0xf3a0f3a0f3a0f3a0f300f300f300f300f222f222f222f222f1f0f1f0f1f0f1f0f1e0f1e0f1e0f1e0f1a0f1a0f1a0f1a0f0f0f0f0f0f0f0f0f0e0f0e0f0e0f0e0f0ccf0ccf0ccf0ccf0c0f0c0f0c0f0c0f0aaf0aaf0aaf0aaf0a0f0a0f0a0f0a0f080f080f080f080f000f000f000f000efeeefeeefeeefeeefccefccefccefccefaaefaaefaaefaaeefeeefeeefeeefeeeeeeeeeeeeeeeeeeee0eee0eee0eee0eecceecceecceecceeaaeeaaeeaaeeaaee44ee44ee44ee44ee0eee0eee0eee0eee00ee00ee00ee00ecececececececececa0eca0eca0eca0ec00ec00ec00ec00eaeaeaeaeaeaeaeaeac0eac0eac0eac0e2e2e2e2e2e2e2e2e0f0e0f0e0f0e0f0,0xff0eff0eff0eff0eff0cff0cff0cff0cff0aff0aff0aff0aff00ff00ff00ff00fefefefefefefefefefafefafefafefafeeefeeefeeefeeefeccfeccfeccfeccfeaafeaafeaafeaafdccfdccfdccfdccfcfefcfefcfefcfefcfcfcfcfcfcfcfcfcccfcccfcccfcccfca8fca8fca8fca8fc54fc54fc54fc54fc00fc00fc00fc00fbaafbaafbaafbaafafafafafafafafafac8fac8fac8fac8faaafaaafaaafaaafa32fa32fa32fa32fa00fa00fa00fa00f8f8f8f8f8f8f8f8f888f888f888f888f7f0f7f0f7f0f7f0f5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4f500f500f500f500f444f444f444f444f3f0f3f0f3f0f3f0f3e0f3e0f3e0f3e0f3a2f3a2f3a2f3a2,0xffffffff00000000ffff0000ffff0000fff0fff0fff0fff0ffeeffeeffeeffeeffecffecffecffecffccffccffccffccffc0ffc0ffc0ffc0ffaeffaeffaeffaeffaaffaaffaaffaaffa0ffa0ffa0ffa0ff88ff88ff88ff88ff50ff50ff50ff50ff44ff44ff44ff44ff30ff30ff30ff30ff22ff22ff22ff22]
def ej:=0x5252525252525252
def gr:List Nat:=[0,1,2]
def iE:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4)]
theorem hX:Bp ej gr iE:=by decide +kernel
def hY:List aS:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gL:ak gr ej hY :=
  eA
def iD:=(BC [])
def jB:=aM hY iD
def iF:Tabs:=((Index.flatten iD).map (bV true hY),[],[[]],[1,4,6],[0,2,3,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iG:bq true gr ej iF :=
  bL (bi gL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fa:Cf gr ej iE iF 0 3 5 jB:=aQ hX iG (az _ _) (by decide +kernel)
def j6:ck:=K 21 0x1f2164 256 512 [0x675e230befb96cffd4c98a]
def gM:=F Wd 239 (Y j6 255 256 [0x189bf])
def jC:=(B gM)
def gN:=F Wd 239 (Y j6 255 256 [0x1466cf6d76c7])
def jD:=(B gN)
def iH:=F Wd 239 ((U 256 64 [0xb98a6c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jA:Lo gr ej 4:=by
  have f1:=S fa (nx:=B []) (nl:=0) (Z ej 0) rfl rfl
  have q1:L ej 1 gM:=(f1 gM (U 2 512 []) (by decide +kernel))
  have e1:2 = gM.length:=by decide +kernel
  have f2:=S fa (nx:=jC) q1 e1 rfl
  have q2:L ej 2 gN:=(f2 gN (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = gN.length:=by decide +kernel
  have f3:=S fa (nx:=jD) q2 e2 rfl
  have q3:L ej 3 iH:=(f3 iH (U 4 256 [0x36]) (by decide +kernel))
  exact aW hX q3 (by decide +kernel)
def ek:=0x7a7a7a7a7a7a7a7a
def gt:List Nat:=[0,1,2]
def iJ:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4)]
theorem h6:Bp ek gt iJ:=by decide +kernel
def h7:List aS:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gO:ak gt ek h7 :=
  eA
def iI:=(BC [])
def jF:=aM h7 iI
def iK:Tabs:=((Index.flatten iI).map (bV true h7),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:bq true gt ek iK :=
  bL (bi gO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fb:Cf gt ek iJ iK 0 5 3 jF:=aQ h6 iL (az _ _) (by decide +kernel)
def j8:ck:=K 15 0x7914 256 512 [0x8a625e23b96cffef]
def gP:=F Wd 239 ((U 256 64 [0xb962]).take 2)
def jG:=(B gP)
def gQ:=F Wd 239 (Y j8 255 256 [0xb5863])
def jH:=(B gQ)
def iM:=F Wd 239 ((U 256 64 [0xb98a6c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jE:Lo gt ek 4:=by
  have f1:=S fb (nx:=B []) (nl:=0) (Z ek 0) rfl rfl
  have q1:L ek 1 gP:=(f1 gP (U 2 512 []) (by decide +kernel))
  have e1:1 = gP.length:=by decide +kernel
  have f2:=S fb (nx:=jG) q1 e1 rfl
  have q2:L ek 2 gQ:=(f2 gQ (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gQ.length:=by decide +kernel
  have f3:=S fb (nx:=jH) q2 e2 rfl
  have q3:L ek 3 iM:=(f3 iM (U 4 256 [0xb1]) (by decide +kernel))
  exact aW h6 q3 (by decide +kernel)
def el:=0xdededededededede
def gu:List Nat:=[0,1,2]
def iO:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem h8:Bp el gu iO:=by decide +kernel
def h9:List aS:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gR:ak gu el h9 :=
  eA
def iN:=(BC [])
def jJ:=aM h9 iN
def iP:Tabs:=((Index.flatten iN).map (bV true h9),[],[[],[1,0,1]],[1,2,3,4,6,7],[0,5])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:bq true gu el iP :=
  bL (bi gR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fc:Cf gu el iO iP 0 6 2 jJ:=aQ h8 iQ (az _ _) (by decide +kernel)
def j9:ck:=K 13 0x1c94 256 512 [0xd4b96c238affef]
def gS:=F Wd 239 ((U 256 64 [0xd423]).take 2)
def jK:=(B gS)
def gT:=F Wd 239 (Y j9 255 256 [0xfa871])
def jL:=(B gT)
def iR:=F Wd 239 ((U 256 64 [0xb98a6c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jI:Lo gu el 4:=by
  have f1:=S fc (nx:=B []) (nl:=0) (Z el 0) rfl rfl
  have q1:L el 1 gS:=(f1 gS (U 2 512 []) (by decide +kernel))
  have e1:1 = gS.length:=by decide +kernel
  have f2:=S fc (nx:=jK) q1 e1 rfl
  have q2:L el 2 gT:=(f2 gT (U 2 512 [0x0]) (by decide +kernel))
  have e2:2 = gT.length:=by decide +kernel
  have f3:=S fc (nx:=jL) q2 e2 rfl
  have q3:L el 3 iR:=(f3 iR (U 4 256 [0x93]) (by decide +kernel))
  exact aW h8 q3 (by decide +kernel)
def em:=0x1414141414141414
def gw:List Nat:=[0,1,2]
def iT:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem ia:Bp em gw iT:=by decide +kernel
def ib:List aS:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gU:ak gw em ib :=
  eA
def iS:=(BC [])
def jN:=aM ib iS
def iU:Tabs:=((Index.flatten iS).map (bV true ib),[],[[],[1]],[2,4],[0,1,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iV:bq true gw em iU :=
  bL (bi gU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fd:Cf gw em iT iU 0 2 6 jN:=aQ ia iV (az _ _) (by decide +kernel)
def j7:ck:=K 17 0x1d264 256 512 [0x6cad45efceb98a3eff]
def gV:=F Wd 239 (Y j7 255 256 [0x26e9c])
def jO:=(B gV)
def gW:=F Wd 239 (Y j7 255 256 [0x257bbc])
def jP:=(B gW)
def iW:=F Wd 239 ((U 256 64 [0xb98a6c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jM:Lo gw em 4:=by
  have f1:=S fd (nx:=B []) (nl:=0) (Z em 0) rfl rfl
  have q1:L em 1 gV:=(f1 gV (U 2 512 []) (by decide +kernel))
  have e1:2 = gV.length:=by decide +kernel
  have f2:=S fd (nx:=jO) q1 e1 rfl
  have q2:L em 2 gW:=(f2 gW (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = gW.length:=by decide +kernel
  have f3:=S fd (nx:=jP) q2 e2 rfl
  have q3:L em 3 iW:=(f3 iW (U 4 256 [0x93]) (by decide +kernel))
  exact aW ia q3 (by decide +kernel)
def fe:=0x4e4e4e4e4e4e4e4e
def gx:List Nat:=[0,1,2]
def iY:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem ic:Bp fe gx iY:=by decide +kernel
def ie:List aS:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gX:ak gx fe ie :=
  eA
def iX:=(BC [])
def jR:=aM ie iX
def iZ:Tabs:=((Index.flatten iX).map (bV true ie),[],[],[1,2,3,6],[0,4,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i0:bq true gx fe iZ :=
  bL (bi gX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ig:Cf gx fe iY iZ 0 4 4 jR:=aQ ic i0 (az _ _) (by decide +kernel)
def i3:=F Wd 239 ((U 256 64 [0xb98a6c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jQ:Lo gx fe 3:=by
  have f2:=S ig (nx:=B []) (nl:=0) (Z fe 1) rfl rfl
  have q2:L fe 2 i3:=(f2 i3 (U 2 512 []) (by decide +kernel))
  exact aW ic q2 (by decide +kernel)
def ff:=0xe2e2e2e2e2e2e2e2
def gy:List Nat:=[0,1,2]
def i5:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6)]
theorem ii:Bp ff gy i5:=by decide +kernel
def ij:List aS:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gY:ak gy ff ij :=
  eA
def i4:=(BC [])
def jT:=aM ij i4
def i6:Tabs:=((Index.flatten i4).map (bV true ij),[],[],[1,5,6,7],[0,2,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:bq true gy ff i6 :=
  bL (bi gY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ik:Cf gy ff i5 i6 0 4 4 jT:=aQ ii i7 (az _ _) (by decide +kernel)
def i8:=F Wd 239 ((U 256 64 [0xb98a6c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jS:Lo gy ff 3:=by
  have f2:=S ik (nx:=B []) (nl:=0) (Z ff 1) rfl rfl
  have q2:L ff 2 i8:=(f2 i8 (U 2 512 []) (by decide +kernel))
  exact aW ii q2 (by decide +kernel)
def dh:=0x1d4e1d4e1d4e1d4e
def ga:List Nat:=[0,1,2,3]
def jc:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem il:Bp dh ga jc:=by decide +kernel
def jj:List aS:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0xff00,3,[0,1,2],true)]
def im:List aS:=jj
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gZ:ak ga dh im :=
  (show ak ga dh jj from dw (dr (m:=0x6420) h6 jE (by decide +kernel)) (dw (dr (m:=0x6402) hX jA (by decide +kernel)) (dw (dr (m:=0x6042) h8 jI (by decide +kernel)) (dw (dr (m:=0x6142) ia jM (by decide +kernel)) (dw (dr (m:=0x642) ic jQ (by decide +kernel)) (dw (dr (m:=0x1642) ii jS (by decide +kernel)) (eA)))))))
def i9:=(IC 16 (BC (JC 64 16 0x45450d94745059a202005822048592147490485a21450200)) (BC (JC 32 14 0x11928647a470a29148850748a9472192205a88844096920511248f2451)))
def jV:=aM im i9
def jd:Tabs:=((Index.flatten i9).map (bV true im),[],[[]],[1,2,3,6,8,10,11,12],[0,4,5,7,9,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem je:bq true ga dh jd :=
  bL (bi gZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem di:Cf ga dh jc jd 30 8 8 jV:=aQ il je (az _ _) (by decide +kernel)
def fv:ck:=K 129 0x1d7964f24a3b5388758be4c98cb25b8b0 256 512 [0xdcff9ebeb2897b5f341b0905008023850ba7adf2c2d47c69110f3ea6746cb9f0e6b430e9efe4deccbf9d93704f8364f4e54beceb887a5e8af3ce99aa8b2be045f1]
def g2:ck:=K 61 0x1c773ac189792670 32 819 [0x3e477708f35923f163a962954ce6d0692de6c]
def g0:=F Wd 239 (Y fv 255 256 [0x1b60df58310703971c9cc74720bab1a6])
def jW:=(B g0)
def fg:=F Wd 239 (Y fv 255 256 [0xf586984eeb10e7368aa610bac430f5373bc197586999b5f6503aeb9186dd7901bdbf7d73901e06d432eb1062e389d3991845d398d6d3a54ccd04bafb41cc8cd3,0xf6e442ddfdcc3eb0fcfb30e711e67d61e9766181ca2f19906654d4d5fcd49aeac565d6da03669d9a2629d78a4575e290dd28d9420baf147ee8c51dbaea03cc5c,0x7dd5cef234bb344cd6bf5cc6a55f68e33afa4ab575c8d5eeb68d5155b6af6d5449b5e29e5d78a7775c8cdaeac466b75f30c33ac44667756da16ee2])
def fh:=F Wd 239 (Y fv 255 256 [0x7cfb128d94ab7791e675f30d055888e1eeb110f987275f68e5b5c8de2eb9901b56da1f06c7ce63f3efe6d1df6839991c88da1f06c2ddc5dfd3901c9cc3dddc5,0xd82df6f7d2b0fa361f02c2ddcfb7323ae5446d723a5baea237655c8e56eb95122adb43dd580d987d63597d8887cca3ac13])
def jf:=(fg ++ fh)
def jX:=(I 64 (B fg) (B fh))
def fi:=F Wd 239 (Y fv 255 256 [0x98a9b8c5f4fbc566825d731aa0775cc6af18aab7dca975815d7303406ebd691f72a039a3b0e3f30e5a2772393ee606f7dbd73303cd25ee469bb8e337b91c4cd3,0x1e1ace2f73065de29d5f59c54ce9d3998a117462a607ba3151718a981aeb95139ce01899af18ab37c47ddb140aa6a6ee612df71ac4ed3ab11cefe7178c545c47d,0x3c7023b8fbe2a6ef17d3ef1466d9b5fbca89dd4450ebae6286dd7ef3203c88a19756e47dcd5d878d0e3f30e64062ee2f17b8d4a275cc50abae544])
def fj:=F Wd 239 (Y fv 255 256 [0x38f15375bc2989dd7c8c512bab11cee64062efcb0883db6681cc35af71c52eb1853e6d731442eadc73b8e06f60b0362dfbc7de13eff381c726bdc714bbc544cd,0x542fb9832ee624df58c4c53ae63547aeb98a3975fce2fa75ca883575e28c5d0d8e628bdd73145aeb8e28add5b8e77cdde381e2083c935ef151778a9bde2867d6,0x3cc529bae62945d73149eeb91a935d42e612dd731492ea1606b778eff7dc885b1f34ee64b7b9902ee63bdf72b20fb6079a4bdcc])
def fk:=F Wd 239 (Y fv 255 256 [0x57b91a977238cfb955abee5465c46a8bb918477dbdb1e9b3efd2502a89378c538b4d5cc52fba1b90e46bdcaa6975d7314b6eb98a5975cb4073217115cc852ab,0xd7314c6eaddb723eb11cee472defb7b6c73d3663023098731a1c7e61cc85873202db7b6c62c70de1118ddbc5c8f6d8f8cddfe700cccc38fb69a4064c8396eb,0xf314daeb91858c5e3151772a9a6b756e47dc8c39efcd17b954d0ceb16398a6775cc532b])
def fm:=F Wd 239 (Y fv 255 256 [0xf2393ee6375845731512eb91c43bae62a0dd731502eb98a7f75cc9977da1f4efbf42c872d01ccb58731b61f3454dae629edd58c53abae629cdd7314e2eb9537b,0x154dba796398a9975cc81773037b6f46c745e38ef1c578e1bc3c8f7e6eff3e95940852a60637d818db6a8ab98a9575c8e24dd731522eb981a8f75cc546bae544e,0x350b18f662f18abb6b375cc558bae62abdd73155ae863d3397178c55cb55bae62aa5d73154eeb98aa575cc51bae47142ebf410e473b981cc9a8cab98a9d75cc,0x3cc55bb])
def fn:=F Wd 239 (Y fv 255 256 [0xf31bef86c731b6d69e462b55d73205dcc0de7918a2dae62b45d731596eb9513b91c9f781bdcc6ebef8738aa55cc563bae62b0dd7db03cd258ceb9932ee564a02,0x334bb99057dfbcc80f2240df72d01cc80856eeedf953ee63fdf731fafb98fb7df6f7981e694b7ac6267dcc79bee63c5f731dafac63adf731cefb98e37c31932e,0x8d8b191b0e63ec398eb0e632e75b1ccccfbe6882ec4643df73670d7dcc6871f98732161cc80c47bf3493ee6425f0d8b7efdbde3])
def fp:=F Wd 239 (Y fv 255 256 [0x3cd65873516182c0d8b1098734b61cd15871d058733f6182c0d8b7efdbbef1f784fcc3a8d90733961ccdd8733561cb4042c0c65ec3995b0e652c2c5641cc95c5,0x1cbbe8d8b655f7e45f7e2df46c4befc3befc0bedb19f6e7df7b6439b7b0b639b5b01b307c8d9d87cb1c566cc39b1b0e6c2c39afb0e6bac3edefbcbefb8befcc30,0x11b16fb43ecdf7ec5f7ebdf7eb5f7e95f7e8df46d0befcfbefcdbe8d72ef])
def fq:=F Wd 239 (Y fv 255 256 [0x18ef75cf78b73036b981ae575f687d3befd0befc3991f7ad3577dd5781b98dee63692fb91d0df7ad1871c6f9f72368ee472d7dc8e36fbeadf7d690e6ce475b6c5,0x7b6c62c71dfefb910b63e61f5b9abbe858b7efdabefe82a3b91d4df588c27d6e68efadc7e7dfbca8d975b968eb733172adc8d0556e47275c8e4b6b91c815723,0xdbd691d42c0d6ee2])
def jg:=((fi ++ (fj ++ fk)) ++ ((fm ++ fn) ++ (fp ++ fq)))
def jY:=(I 192 (I 64 (B fi) (I 64 (B fj) (B fk))) (I 128 (I 64 (B fm) (B fn)) (I 64 (B fp) (B fq))))
def fr:=F Wd 239 (Y fv 255 256 [0x1ae7bc8e2825d7e83de6ce2f73145bdcc552ee62a2ee6284772a9bb98bcdee62ba60575c8e77ad3de6ce07324c399535ee622ee62a6ee62e23b98bcdee62c4cd3,0x545bde2a977315144e86e7bece07324c3ca9af731533a75cc507bae62835d0c7bc8e07324d7b98a2dee6280bb98a8bb98a9bdc918a9bb98a53ef179bde2c4ed3,0xf3de4717d3ae471466e86e628a5d5b1fb6e6289dd5b0312b73de4717bc552ee6280b8c545dcc54dee6294f9b5fbf1c8e2b36b9185b98bdcc])
def fs:=F Wd 239 (Y fv 255 256 [0x87325abdcc552ee62c67c62a2ee6284772a9a9ab98a5d74312b73de4717b98a2dee62a2ee62a6c4573096eadcce84486f8f5a7bcd9c5ee604773153773171053,0x4c544115caa15d7ad210895be3f41ef36717b98a8bb98a109b5cc53abae629add589731433a1b90e461f6f6d88448625625f1eb71fa31f69e9b3ef2381f1ccd2,0x3eb71fa31f1acf791f796881cca9af73159afb98ac168ab98a9375c8e70c4adcf791c0e649af7])
def ft:=F Wd 239 (Y fv 255 256 [0x98ad7756e67422437c7ad3039953516d7319eeb91ce1b981cc93552a85cf79b38a02af831566ebe0c555bae62a85d0c4b98a32ab733a1606c4224312b12e62a2,0x872b20e646c3990b0e636c39913adcc417730d7c3721c8c2112b7c7e8324fbcd2e85fb6e654fb992dee6267dcc817731defb98eb7dcc0dee64cbb98dd6b437,0x3eb71fa0f79b318735761ca80e7bc8c261cc68734761fbf1c8fcc39680e65ec3996b])
def fu:=F Wd 239 (Y fv 255 256 [0x78ef1c578e1bc2230f2c6edfe8c4adeb7bf4efbf42fa312b7e8efb977e55f7e25f7e1cc80dcdb585b1fb6e73042fd1b0312b7366108960890c4ac4be3edd91c5,0xdb91f72a2573036bd691f731bdcc8efb421606b77177e5d79770581b1d178b63163e58])
def jh:=((fr ++ fs) ++ (ft ++ fu))
def jZ:=(I 128 (I 64 (B fr) (B fs)) (I 64 (B ft) (B fu)))
def g1:=F Wd 239 (Y fv 255 256 [0x7f7d6f7f410e6cc391cee649f732a6b5cc516d73154ab98a02ae62a2ae62845731536b98a9ab98b88ae6294eb98bcdae62c4eb98ae9d7316d3ae62815d7314d3,0x18581b16])
def j0:=(B g1)
def ji:=F Wd 239 ((U 256 64 [0xdcb98a6c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:Lo ga dh 8:=by
  have f2:=S di (nx:=B []) (nl:=0) (Z dh 1) rfl rfl
  have q2:L dh 2 g0:=(f2 g0 (U 32 102 [0x2b5]) (by decide +kernel))
  have e2:8 = g0.length:=by decide +kernel
  have f3:=S di (nx:=jW) q2 e2 rfl
  have q3:L dh 3 jf:=(A (f3 fg (U 64 85 [0x5625558605525441156445c511f1441441648925175e15df5254c51444957dc1556956551451135c77875618d34d3253893555115]) (by decide +kernel)) (f3 fh (U 64 85 [0x11786410726211711711325e5c44c45d34d71055655648e2555853560]) (by decide +kernel)))
  have e3:107 = jf.length:=by decide +kernel
  have f4:=S di (nx:=jX) q3 e3 rfl
  have q4:L dh 4 jg:=(A (A (f4 fi (U 256 64 [0x14071402511215221515016608081d21180d15150605113f21070009002001342007016c85017d0114000a73016c1f0c18671e1501661d5c1f4b502d121e0729,0x70726270925072825660b006c09030484830a0014140914071407690902660b006c070724130760621313130913071323611307072423071207595a14141409,0x12202b070712075238351212142a2a1429010700010707]) (by decide +kernel)) (A (f4 fj (U 128 73 [0x650ce5dcb0418488bda0a0a146c48766c419b045090b36ccdb316c468c16228b22c0c21b605811326c0a1078bc18724afd945979607ba484920e1ca140eb8907,0xf4002000003a025881672e81967821d8a]) (by decide +kernel)) (f4 fk (Y g2 30 256 [0x9242c6923b185a283e4e5465114168a181a1012c48323421aca9095c6c50848147e982e04a6c36a96ac2d5d24b555ff82c2b27ca5aa8b7995d537fa0bf7f5dd0,0x4c5e046521e06cad455d143509568855931fd1d7361d445b7c52d6e531675616e5056b7f4b6c72f781256ec745506a7bae2cea0298d5096814253008caf50d25,0x2a0fe9ed8e9e81cc7cc9ca5bc939a13509ac03e643376]) (by decide +kernel)))) (A (A (f4 fm (Y g2 30 128 [0x7d65e6fdf2ae650963c9b983a6d54c18029311a12f873fcbf878fcfd96b66a6d46c667cdb4b06d3b166a2]) (by decide +kernel)) (f4 fn (Y g2 30 256 [0x28718954102546e410515b019a9b95b68f9bb6ae365ffea785c0a4383008c30c378189ad2e18570e16521c3870c0afae1c3870e3fa587301999daecb8975aad6,0x33c31bb76203d3a25d3d39aca84ce4a6775020717bc3e053d50fdf540e0f78686f533bbd94595da8190]) (by decide +kernel))) (A (f4 fp (Y g2 30 256 [0xf855a62cfbb0137847a8020dea008240a4d458b15074bd3c8362068320f8e6190190f0420a990b0f28ccd17c8ee01190439c26e9081aa33b2478fdf92c78b6,0x73730b50e8d3c26e9a19]) (by decide +kernel)) (f4 fq (U 256 64 [0x9551f88876b0606181800020021061e835a210606692282171559171501010006020600008106090009070a6800000007000c0d60630c0a0e0c0c543b887c6b,0x4e7248030312144647447a6f030316160a337712012d0076000201147614453675122a14141414147f2a0a7801810a0032724b6f504b00000108030301060607,0x86040300794f04007a014b30032e034d712403130313000003014b03304a70230103014977]) (by decide +kernel)))))
  have e4:434 = jg.length:=by decide +kernel
  have f5:=S di (nx:=jY) q4 e4 rfl
  have q5:L dh 5 jh:=(A (A (f5 fr (Y g2 30 512 [0x7f77a069326c235473e95095e295d41abbc50a083a1afd21e5455fd099affc41ae2044288daec15b0d6ead3ecea1780d9b1b138a8043c8892e2446199357caaf,0x11aa3346cd3ef8b17915f32d866608b5262e677933dca9f4503622f7831bcd74544dd5536b35bcd3a40b3bb24bea83e89d1022543c8a9ff96fc3f01edffc54e59,0xce6fbdbb0e51db451d40e92c5450dd0b454ed13badfc4dbe4eddba366c837a76edd86e8f9aeddbb76eddbb669dbb0c3768432488689114ee8cbfe4fb7c6290c1,0x24414bba7f195697e4e458b162a3b766cb16658b3658b32d337a0ed1bb7665f18f44e1e8edd8708fdaca532478978fbe489e462248e5ec3d49b91eea5c762e82,0xbe84748cfc6bcbe3126d08891df1e13264c513264de3c7242ea2bf5b7915f03784104282a1e3c20820446752f56c46bb81fdc424bb76ee8dc723e5347f7101,0x119bd63ad5b761e9d7fb7fa0051714b27894bec99cca0d4b1f2d7b9abc618949030c313125a30c313d206186923254820840818693a31031062753f9f0569c4d,0x12f231911bc0c6346eeeef03778e1bc770c5a4609993125c4c08c307d343e3c781bc0d2d49851ac17d33a5978c2d8b05d4becefb1bb6258909c87928b80c4a70,0x7afef587f68b66cd8d6b66c7049b366cd9b268410d9b36ea37ae3cfe91bdb36946201460c187dbf9831e7fe4eb59be77acd4b6a372d1cf47bf93af2dbe0caf8,0x1223ca4d89b1d13f308fab600ea911e93cad89b1e16c7c5b736eeeeee6ddcd8b8fa8004e00121b59461b363527270a80000057dfeb0c96e805611e8724d6dbd,0xd555495ddd52c8d4f1a18b45a50adc1bd25a476c96596a7b46ed52e2859b66c77488f69d9]) (by decide +kernel)) (f5 fs (Y g2 30 512 [0xf58d4a5d6d10a59dcbebffcb7a2de976cafef634a73453d2cd91e5ec49225f3f79d61374a33e1dfd64abfb7fad87eb74428c51af48b4be592d76b3fa419d3f7,0x2a57bbadd651aa4688a9fefbbc9fa74e95d4ba579852b8974f3bd8fb57cb9f272f6a069fef8335232c9d4bf7a74a1c29969b6db6ffffffffffffce8f5924a4d,0x1a164d3016c6677a9c3e962b60ad86c8190b5e78aa1573450ea9b05aa31044c540dafeabbffb56b4513a5461839554aa155ad9364adb54b6b3a5b5958fed608b1,0x1a28743a1911a285e2aa590d14514e87432d43268b6ae16d9aba4b7b7d17fb66bb576a3b52d554ab67b76a635d4a6a40d4edaa28a1d5299cd82b2a6633b67afaa,0x2ca6b0add5aa06790184917af5415659cdb74c73a9d55d2c88aa99cd5da5b9c6bd14374e982b64adc95ddd51d7a9e3c84d39dd27101aa6bdd53a863a6a529ea,0x4866931d2e2c555c88167ace594ab5592db6b66c6c1b0cb7f61a5fac5663c74d566acd4c2558b2dcd9a529aceb5216a7ad1d9a172aeda0993aa55a8859eb35,0xb92a374e148ac6e492546dbf5407d1411766eccda5b6b656e2e46f377773eee8667ef3bad54889b0bec16b913516baff73ba117a9e3db2a57a545db6ea876b21,0xf5405e9d2493fffffdb6db6ffeffb59ceb7fdace3b0db2bcd3e5f33c2e35a8b55b3c5939d25cb546b8f9ce552dd0d6019d1e2d6a87b73350069c316dcacec23e,0xbe9a81339d1175605d73153abc0da7647b912bd9a22aedff27eec0bae182b578b861fe1c97f6f0c1bc307376142c5ba7e9d26c974fdce6f46bc5ef25cb0afc,0x1306256f75105a9dd2773062750d1a2f2fc55cba26f48f2df0369d56e9]) (by decide +kernel))) (A (f5 ft (Y g2 30 512 [0xc2d222330e514c35edf9dd3d591e45f9151517fffadd260c3693061f4fe61f2c801183155fcc57c258b364460a64d14c1e795faffcc18a81bfd7fe77475645fa,0x5bffffff9dd1b6fffdb6ffffffff8d351b69b6fffe49285ac59affffe491d59d7fff249ffffff249146a2ad7ff917722d87be4ffbbb433665f72bd222ee06abd,0x2db6db7ffffffffff9adc3b02fb860b2650929c08c08fffe63ca7e1ddcf6fffd0b45de5e2c93d4a411287ca5aa7aea6bf727c75fde38956059f1cfa1e31c69b,0x1e93b80cdb6dc8b4666feef3f8d30df164523a98fb22cd6df22f3ba3fd913c1932db7c8a18c0d7f9115514412f5ff15892628a22c0d7bbfbbd5b39fb8bfbaddd6,0xb6dcee9dbf53a6bcf1f251153fdfeef0665cc89076ac93f9fbbbbb669c6febaae6dcd91eed1ee924f27757e5d4d96cdbbf7a22afddddc67fb82a24764cb5c386,0x34e5937560bb77f0d532f9fe0b5da98f69276ed276a10b4b6bb231a4bda49276cd9bb3566cd99041f4d09e9425c4b26e14bef97fb9dd3b592f549176cd50f5a,0x935d03437ffffffffcf6d59644d6582fdc3f869b122aa2db6db7ffffffff7fb744de49d385a454d91181a92c95bb09a5895dbaf1650b7df7c9bee6cc997889e9,0x1ee7db5f5dafbfbd1cc79924723aaebcf9d571af7d7d1153eeee7e188d45ef1de3fc3ffffefb9c7d9c908a769da475bef8f723a259139dc527a4a2ac348aa0a7d,0x77a904118108108430b6b789ce997f0c1fedf9dd2a940d11aa133ba618f2ee6748d58dfe774ab134ec8bffd7fffafffa22aedf924efddcae8d2c5a371f73aaee,0x45cea5a9b09ec22423fffffffa22a9d0f2473bec50ef988441b6e49170916d484211210fc50b628108440842d4a08546adb9b4bc634c2b15a928204e74a89d,0x70fc869ba9dd2a8a0eadfffe2bfffffafea77159e92d0b7df7429786d3c9243c1652b6db7553ba55d1efbaaab9aebba7eaea989b4a4c77bdfbdd115464392319,0x19fbf46f67b8f9f4522f0e90d2e6d8c85ebd]) (by decide +kernel)) (f5 fu (Y g2 30 512 [0x31b8bb10f7f393fb7968aea999b72d761ad72e5744cadb564b0d7f353e37869932b9a646d8b5d6ca7ff44553b8c6f496a592b763ffcb70efbff98d9d6b548bd9,0x29926f1d91349172ae92c1a54e6491faa624d1344ce3524a6e3378531f5846d4b80f220de9d33664c98b1641258b16aa1b23a58b6492c816ba2010290cf75dde,0xbcc2fffff6f87cd51dd4754eee8db6db7422712d57ca3fa4abd6bc3e68eea1b6db6e886e21aa3bba48d0dbd62dc22dccb264dc47d4da935522ab2bb489fa9262,0xf77738e56558e3af997b9dd73c5d934b20a9570e7f4e858f7a77fd226f3c9178e49512f36baa922689928f21eeeef3cac834f34bac7b3ce9937fddd3a5631a,0xffd3a1b926b2c9af92ffffdbe9d38b7166db6db83bcbbf922963ff774e29ddc4d05935ea5d417ffffe9d0b2af47c5d974003a73de6f9c72aa491eafcdbdd0ebd,0x593602454f496cfffffffca7fe9d0de916056db6dbffffffee49e791a2b27dfbc0524abc95be9d0b0093efbe4db70c7978024dc91c7273e6bf4b36684bcbbfd2,0xb6db70848a5e96ee2cdb645c5d3a1426b24450c5be9d0b16a74db863cbc0d26e49246db6e14f2f024bfe2e9d0a00035964d82957afffe5bf949248704a492349,0x20010a36d000a1207e072309779cbfdf00022d8348b130526c9972e50352cf353832491a69155584c6493ffffffffcc7f39a45825b6db6ffffffffeffe2dc59b,0xc9221d17baa750c27b249ffffffffe7148b3eb0d22a829e4a894dd0b4768cfffffffffff9bbbbbab3675cdd9bb3411a11b9e738d77773a5cc8d760dedcd3f9c0,0x16cf59cb35e6bb74a2f3dfe87ef11aa14bc369089612bbc2778eed6db6db6db6fb0ec1b6db6de88add9bb170eee93b836dd8d72dcfe7962699153cf6c7b1f0c1b,0x7f3f38719e3b81c9e734df0d74366b7e9a1dead85ee1]) (by decide +kernel))))
  have e5:241 = jh.length:=by decide +kernel
  have f6:=S di (nx:=jZ) q5 e5 rfl
  have q6:L dh 6 g1:=(f6 g1 (Y g2 30 512 [0x910bd152db6db6d8b1221722b4508c116adb7015b8dbe6db6fb6d70bec3e9109510a442444087913223444ffffffffff13bfbfdfe7ffbfec85fffc25653fffff,0x488c20a2848a90d9ddc4267ffcfffffffddcffdeefffbf7ff663ffff8d1924906c8dd21f243c60cd9241ca443b6490708d51ea3a7a49239232d8e7922e59e0a5,0x4a8d4eee29309e93929a51649ddcfbb99cf3efddcbc7bf70cd9dd1b6e36db64643c9252433bb88ec6d9296dd8bb56db81af85b6f9b6dac5edb70c574b7df74e,0xc9232f26a5b35923e99236fa4f245eb3c272354c89852facc6b2f2cc4bff995fcc0ffff7ffffb41ffbe5ffcfff7fdbeffff1a3277494294aad4ee850683e959,0x1152da093ead99d67a59c1a10a7f4f8d1bd20a794e49b965f5029d96db6130ea9d1ea843c804f0ca80a824faf38a5d697e9cdf52486759b171b91b342204d69a5,0x1911ef493e7f27e874c0f4a2917aed923f1927fdc919ec73a427a38518a25372db6db68d5b443d16f43bd14f7fb7faf96dbed6dc6df36ffedf5ba1b2374fc9dda,0x7ffe7ffbfeffff941a1caa3542d1c1a162a2540d1a12329d530889fd48a7dfd1ef4e3d10f4d3fff12ef5726d94d2c975a68a995d3fd5229f6490de8ad49a9064,0xbffb69ffffca4c9243922d55eab98476493fffffe7fff583faa154bfff055fcfffcfd1cbfff852d67ffffe51474ab5562db6db7ffffffffeff552ab7ffe08bf5,0x5b196db332fb86adb2bee48c1646db6db8da196dc016dc6db698446b01593084c9236db7db557dd0ed5ab542e568d1a5242b3564fffad9fffffffd3cff3ffdff,0x92de6f2d4634d692814ecb70ac659a9252e16b757ff4d2277c39703d28a45edc560f6db7fbfe878b15a6db63adb6d9ed6e36f9b6dba122c4692090d61aae5b,0x3e4927f3f453db8f92473b2749243bb42f5ccb95a92491c7a31ca12ae46a11192493c7833c44a615b6ab129a3d5c6b6d2ea5c4648c5812e25b0b5d85b49af131,0xa2d32be1cb81fdc407bb9e6f74e8db3d2decb9248dc6d3a8997aab352af7eeefd3ba235662616b757dc3f7bb9def74e9ff3ca305e4b0d36bcfbb9f4ee89c7bc5,0x941925a29348abc957acc6b857ff2c25978aec2e274aea63a12b2544a0e939141a845940926c94fe9f128324c44d69257aac0548a794faa453efeb67f493de2f,0x1ee7c7e4898aceee60b14ef7eeefca3542941d25ab3ba231322e355ab6f8b4c2e28eb4aa8f922732e55049ed3ea824fab6c75b362decb52aa6794092eb7544a81,0x649ddddd239d910af3e]) (by decide +kernel))
  have e6:24 = g1.length:=by decide +kernel
  have f7:=S di (nx:=j0) q6 e6 rfl
  have q7:L dh 7 ji:=(f7 ji (U 64 85 [0x8e0d7099fd2e962cada5ececa21c6b9e4bea]) (by decide +kernel))
  exact aW il q7 (by decide +kernel)
def eK:=0x13b320ec13b320ec
def gb:List Nat:=[0,1,2,3,4]
def jl:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem io:Bp eK gb jl:=by decide +kernel
def jp:List aS:=[(0xaaaaaaaa,8,[1,2,3,4],false)]
def ip:List aS:=jp
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g3:ak gb eK ip :=
  (show ak gb eK jp from dw (dr (m:=0x86421) il jU (by decide +kernel)) (eA))
def jk:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314214114012312212112010)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def j2:=aM ip jk
def jm:Tabs:=((Index.flatten jk).map (bV true ip),[],[],[2,3,5,6,7,13,16,17,20,21,23,24,25,28],[0,1,4,8,9,10,11,12,14,15,18,19,22,26,27,29])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:bq true gb eK jm :=
  bL (bi g3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iq:Cf gb eK jl jm 25 14 16 j2:=aQ io jn (az _ _) (by decide +kernel)
def kf:ck:=K 11 0x724 256 512 [0xdcb98a6cffed]
def kc:ck:=K 51 0x7e4c9c993c4c8 32 819 [0x25183dcd62d4941cc520c41ce2f6ad260]
def jo:=F Wd 239 (Y kf 255 256 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j1:Lo gb eK 9:=by
  have f8:=S iq (nx:=B []) (nl:=0) (Z eK 7) rfl rfl
  have q8:L eK 8 jo:=(f8 jo (Y kc 25 32 [0xd4b94c43fbf79fbaf38fdb75979a7187eba00000]) (by decide +kernel))
  exact aW io q8 (by decide +kernel)
def en:=0x20ace0a0c00eca0
def gc:List Nat:=[0,1,2,3,4,5]
def jr:List (Nat × Nat × Nat):=[(0,4,5),(1,8,10),(2,1,5),(3,2,10),(4,5,21),(5,1,33)]
theorem ir:Bp en gc jr:=by decide +kernel
def jv:List aS:=[(0xaaaaaaaaaaaaaaaa,9,[1,2,3,4,5],false)]
def it:List aS:=jv
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g4:ak gc en it :=
  (show ak gc en jv from dw (dr (m:=0xa86421) io j1 (by decide +kernel)) (eA))
def jq:=(IC 16 (BC (JC 16 16 0x6216116014112312212112018e18d16616414314210401)) (IC 16 (BC (JC 16 16 0x681871861851841671651471461451441831821811801631)) (BC (JC 16 9 0x8f18c18b18a18918816b16a1691))))
def j4:=aM it jq
def js:Tabs:=((Index.flatten jq).map (bV true it),[],[],[5,7,10,13,14,26,27,33,35,41,42,46,47,49,51,57],[1,2,3,4,6,8,9,12,19,21,25,30,31,39,45,59])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jt:bq true gc en js :=
  bL (bi g4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:Cf gc en jr js 41 16 16 j4:=aQ ir jt (az _ _) (by decide +kernel)
def kh:ck:=K 13 0x1c98 256 512 [0xeeeddcb98a6cff]
def kg:ck:=K 83 0x6e9939327c99393279264 64 682 [0x40a689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c61440c2]
def ju:=F Wd 239 (Y kh 255 256 [0x7ba72])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:Lo gc en 10:=by
  have f9:=S iu (nx:=B []) (nl:=0) (Z en 8) rfl rfl
  have q9:L en 9 ju:=(f9 ju (Y kg 41 64 [0x4da5084d55945e59a49c51841f9ec62e420ed96986e9aa8ac928a100002ef7bdf1cb0cffffffffffffff]) (by decide +kernel))
  exact aW ir q9 (by decide +kernel)

def raw:Nat:=18299587593320207199
def wit:Circuit:=⟨[⟨.or,[5,2]⟩,⟨.and,[5,2]⟩,⟨.not,[7]⟩,⟨.and,[3,1]⟩,⟨.and,[8,0]⟩,⟨.and,[10,6]⟩,⟨.or,[11,9]⟩,⟨.not,[12]⟩,⟨.and,[9,6]⟩,⟨.or,[14,2]⟩,⟨.and,[15,4]⟩,⟨.or,[16,13]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (hR raw) 12 :=
  ⟨wit,legal,by decide,eT legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (hR raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dl (T:=raw) (Tp:=en) (V:=12) (p0:=0) (p1:=5) (p2:=37) (p3:=47)
    (by decide +kernel) (by decide +kernel) ir j3 h hlt
end PEqualNP.Outside.V_meta_128848__k12

theorem PEqualNP.Outside.V_meta_128848__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18299587593320207199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18299587593320207199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128848__k12.upper, PEqualNP.Outside.V_meta_128848__k12.lower⟩
