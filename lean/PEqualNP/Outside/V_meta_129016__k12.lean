import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129016__k12
open PEqualNP.CircuitLowerBounds
abbrev az:=BitVec 64
abbrev aI:=Fin 64
def zero:az:=0
def c7:az:=BitVec.allOnes 64
def eP (a:az):az := ~~~a
def bn (d:Nat) (a b:az):az :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def ay (a:az):Prop:=a ≠ zero ∧ a ≠ c7
def aA (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dc (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aB {u d} (h:aA u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem ex {u d} (h:aA u d) (a b:az):bn d a b = bn (dc d) b a:=by
  rcases aB h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bn,dc,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fA {u d} (h:aA u d):aA u (dc d) ∧ dc (dc d) = d:=by
  rcases aB h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (al:az):Nat → Finset az → Prop
  | 0,S=>S = {al} ∧ ay al
  | k + 1,S => ∃ (U:Finset az) (a b:az) (d:Nat),aA u d ∧ S = insert a (insert b U) ∧
      ay a ∧ ay b ∧ a ≠ b ∧
      bn d a b ∉ insert a (insert b U) ∧ Live u al k (insert (bn d a b) U)
theorem Live.stop {u} {al:az} (hp:ay al):Live u al 0 {al}:=⟨rfl,hp⟩
theorem Live.binary {u} {al:az} {k:Nat} {U:Finset az} {a b:az} {d:Nat} (hd:aA u d)
    (ha:ay a) (hb:ay b) (hab:a ≠ b)
    (hfresh:bn d a b ∉ insert a (insert b U)) (tail:Live u al k (insert (bn d a b) U)) :
    Live u al (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {al:az} {aU : ∀ (k:Nat) (S:Finset az),Live u al k S → Prop}
    (stop : ∀ (hp:ay al),aU 0 {al} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset az} {a b:az} {d:Nat} (hd:aA u d)
      (ha:ay a) (hb:ay b) (hab:a ≠ b)
      (hfresh:bn d a b ∉ insert a (insert b U)) (tail:Live u al k (insert (bn d a b) U)),
      aU k (insert (bn d a b) U) tail →
      aU (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset az} (h:Live u al k S):aU k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dm {u al k S} (h:Live u al k S) : ∀ a ∈ S,ay a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fF {u al k S} (h:Live u al k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bn d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aI) (a:az):Bool:=a.getLsbD i.val
private lemma aP (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma be (i):bit i c7 = true:=by simp only [bit,c7,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cg (i) (a:az):bit i (eP a) = !(bit i a):=by simp only [bit,eP,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bQ (i d) (a b:az):bit i (bn d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bn
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aN {a b:az} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cl (u:Bool) (a:az):az:=if u && bit 0 a then eP a else a
theorem fK (a:az):cl false a = a:=rfl
theorem gK (a:az):bit 0 (cl true a) = false:=by
  cases h:bit 0 a <;> simp only [cl,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cg,Bool.not_true]
theorem e9 {u} {a:az} (h:bit 0 a = false):cl u a = a:=by simp only [cl,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gc (a:az):eP (eP a) = a:=by simp only [eP,BitVec.not_not]
theorem fq (a:az):cl true (eP a) = cl true a:=by
  cases h:bit 0 a <;> simp only [cl,cg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gc]
theorem fb {a:az} (h:ay (eP a)):ay a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fc {u} {a:az} (h:ay (cl u a)):ay a:=by
  unfold cl at h
  split at h
  · exact fb h
  · exact h
def bN (d:Bool) (a b:az):=if d then a ||| b else a &&& b
theorem bJ (i) (d:Bool) (a b:az):bit i (bN d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bN,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bN,bit,ite_true,BitVec.getLsbD_or]]
theorem fL (d:Bool) (a b:az) :
    ∃ e,e < 4 ∧ cl true (bN d a b) = bn e (cl true a) (cl true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aN
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cl,bJ,ha,hb,bQ,cg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List az) (g:Gate):az :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bN false) c7
  | .or=>xs.foldr (bN true) zero
  | .not=>eP (xs.headD zero)
  | _=>zero
def bG:List Gate → List az → List az
  | [],w=>w
  | g :: gs,w=>bG gs (w ++ [gv w g])
def aH (w:List az) (v:az):Prop:=v ∈ w ∨ ¬ay v
def cD (u:Bool) (w:List az) (v:az):Prop:=aH w (cl u v)
private lemma ey (a:az) :
    bn 0 a c7 = a ∧ bn 1 a zero = a ∧
    bn 0 a zero = zero ∧ bn 1 a c7 = c7 ∧
    bn 0 a a = a ∧ bn 1 a a = a ∧ bn 2 a a = zero ∧ bn 3 a a = zero ∧ bn 2 a zero = a ∧
    bn 3 zero a = a ∧ bn 2 zero a = zero ∧ bn 3 a zero = zero ∧ bn 0 zero a = zero ∧ bn 1 zero a = a ∧
    bn 0 c7 a = a ∧ bn 1 c7 a = c7:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aN <;> intro i <;>
    simp only [bQ,aP,be,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gb:eP zero = c7 ∧ eP c7 = zero:=by decide
private lemma cI {w:List az} {a:az} (h:aH w a) :
    a = zero ∨ a = c7 ∨ a ∈ w ∧ ay a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = c7
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cB (u:Bool) (w:List az) (z:az):Prop :=
  ∃ d a b,aA u d ∧ a ∈ w ∧ b ∈ w ∧ ay a ∧ ay b ∧ a ≠ b ∧ z = bn d a b
private lemma fj {u w a b} (d:Nat) (hd:aA u d) (ha:aH w a) (hb:aH w b)
    (no:u = true → a ≠ c7 ∧ b ≠ c7) :
    aH w (bn d a b) ∨ cB u w (bn d a b):=by
  have rz:aH w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aH w c7:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=ey a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=ey b
  by_cases he:a = b
  · subst b
    left
    rcases aB hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cI ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases aB hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases aB hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases cI hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases aB hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases aB hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem dq (a:az):cl true a ≠ c7:=by
  intro h
  have:=gK a
  rw [h,be] at this
  exact Bool.noConfusion this
theorem dY {u w a b} (d:Bool) (ha:cD u w a) (hb:cD u w b) :
    cD u w (bN d a b) ∨ cB u w (cl u (bN d a b)):=by
  cases u
  · have e:bN d a b = bn (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fj (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cD
    simp only [fK] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=fL d a b
    unfold cD
    rw [eq]
    exact fj e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dq a,dq b⟩)
theorem bO {u w} {v:az} (h:v = zero ∨ v = c7):cD u w v:=by
  refine Or.inr fun hp => ?_
  have:=fc hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cT {u} (w:List az) (i:Nat):cD u (w.map (cl u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bO (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gf {w a} (h:cD true w a):cD true w (eP a):=by
  unfold cD
  rwa [fq]
def aK (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma fW (u:Bool) (w:List az) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aK g = false) :
    cD u (w.map (cl u)) (gv w g) ∨ (aK g = false ∧ cB u (w.map (cl u)) (cl u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cD u (w.map (cl u)) ((l.map (fun i=>w.getD i zero)).foldr (bN d) (if d then zero else c7)) ∨
      cB u (w.map (cl u)) (cl u ((l.map (fun i=>w.getD i zero)).foldr (bN d) (if d then zero else c7))):=by
    have unit (v:az):bN d v (if d then zero else c7) = v:=by
      apply aN
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bJ,be,Bool.and_true];simp only [ite_true,bJ,aP,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bO (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (cT w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl;omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact dY d (cT w i) (cT w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bO (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gb]))
    | cons i l=>exact gf (cT w i)
private lemma dZ {u al} {w:List az} {z:az} {k S c} (h:Live u al k S)
    (hz:aH w z ∨ (c = 1 ∧ cB u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u al k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dm h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bn d a b)
        have ht:Live u al k (insert (bn d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bn d a b ∉ insert a (insert b U):=by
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
private lemma gj {u al} (gs:List Gate) (w:List az)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aK g = false)
    (hp:ay al) (hout:al ∈ (bG gs w).map (cl u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aK g) ∧ Live u al k S ∧ ∀ a ∈ S,a ∈ w.map (cl u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{al},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=fW u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aH (w.map (cl u)) (cl u (gv w g)) ∨
        ((if aK g then 0 else 1) = 1 ∧ cB u (w.map (cl u)) (cl u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=dZ ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aK g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma fR (i) (w:List az) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aP _).symm
  | some a=>rfl
private lemma gO (i) (g:Gate) (w:List az)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,fR]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact be _
    | cons a l ih =>
      change bit i (bN false _ _) = (_ && _)
      rw [bJ];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aP _
    | cons a l ih =>
      change bit i (bN true _ _) = (_ || _)
      rw [bJ];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (eP zero) = !false
      rw [cg,aP]
    | cons a l=>exact cg _ _
private lemma ea (gs:List Gate) (i) (w:List az)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bG gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bG gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,gO i g w (hg g (List.mem_cons_self ..))]
abbrev ai (R:Type):=R → Bool
def ew {R} (a:ai R):ai R:=fun r => !(a r)
def au {R} (isOr:Bool) (a b:ai R):ai R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def db {R} (d:Nat) (a b:ai R):ai R :=
  if d = 0 then au false a b else if d = 1 then au true a b else
    if d = 2 then au false a (ew b) else au false (ew a) b
def ad {R} (a:ai R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bF {R} (a:ai R):Nat:=by
  classical exact if ad a then 1 else 0
noncomputable def dy {R} (xs:List (ai R)):Nat:=(xs.map bF).sum
def A {R} (u:Bool) (gN:List (ai R)) (v:ai R):Prop :=
  v ∈ gN ∨ ad v ∨ (u = true ∧ ew v ∈ gN)
def dN {R} (u:Bool) (gN xs:List (ai R)) := ∀ a ∈ xs,A u gN a
def Reach {R} (u:Bool) (X:List (ai R)):Nat → List (ai R) → Prop
  | 0,b=>b = X
  | p + 1,c => ∃ (op:Bool) (H:List (ai R)) (a b:ai R),Reach u X p H ∧ A u H a ∧
      A u H b ∧ c = au op a b :: H
theorem Reach.start {R u} {X:List (ai R)}:Reach u X 0 X:=rfl
theorem Reach.two {R u} {X:List (ai R)} {p H a b} (op:Bool) (h:Reach u X p H)
    (ha:A u H a) (hb:A u H b):Reach u X (p + 1) (au op a b :: H) :=
  ⟨op,H,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {X:List (ai R)} {aU : ∀ p H,Reach u X p H → Prop}
    (start:aU 0 X Reach.start)
    (two : ∀ {p H a b} (op:Bool) (h:Reach u X p H) (ha:A u H a)
      (hb:A u H b),aU p H h →
      aU (p + 1) (au op a b :: H) (Reach.two op h ha hb))
    {p H} (h:Reach u X p H):aU p H h:=by
  induction p generalizing H with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,H,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aw {α:Type} (jk:Bool) (x:α) (xs:List α):=if jk then x :: xs else xs
def Run {R} (u:Bool) (bi:ai R):Nat → List (ai R) → Prop
  | 0,zs=>List.Perm [bi] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ai R) (ab:List (ai R)),aA u op ∧ (a :: b :: ab).Perm zs ∧
      Run u bi s (db op a b :: aw ka a (aw kb b ab))
theorem Run.stop {R u} {bi:ai R}:Run u bi 0 [bi]:=List.Perm.refl _
theorem Run.perm {R u} {bi:ai R} {s:Nat} {xs zs:List (ai R)} (p:xs.Perm zs)
    (h:Run u bi s xs):Run u bi s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ab,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ab,hd,q.trans p,h⟩
theorem Run.two {R u} {bi:ai R} {s:Nat} {a b:ai R} {ab:List (ai R)} (op:Nat) (hd:aA u op) (ka kb:Bool)
    (h:Run u bi s (db op a b :: aw ka a (aw kb b ab))):Run u bi (s + 1) (a :: b :: ab) :=
  ⟨op,ka,kb,a,b,ab,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bi:ai R} {aU : ∀ s ws,Run u bi s ws → Prop}
    (stop:aU 0 [bi] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bi s xs),aU s xs h → aU s zs (Run.perm p h))
    (two : ∀ {s a b ab} (op:Nat) (hd:aA u op) (ka kb:Bool) (h:Run u bi s (db op a b :: aw ka a (aw kb b ab))),
      aU s _ h → aU (s + 1) (a :: b :: ab) (Run.two op hd ka kb h))
    {s ws} (h:Run u bi s ws):aU s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ab,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cd {R} (a:ai R) (xs):dy (a :: xs) = bF a + dy xs:=by simp only [dy,List.map_cons,List.sum_cons]
theorem dW {R} (a:ai R) (xs) (k:Bool):dy xs ≤ dy (aw k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bH {R} {a:ai R} (h:ad a):ad (ew a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem bZ {R} (a:ai R):ew (ew a) = a:=by funext r;simp only [ew,Bool.not_not]
theorem ez {R} (a:ai R):bF (ew a) = bF a:=by
  have:ad (ew a) ↔ ad a:=⟨fun h=>bZ a ▸ bH h,bH⟩
  by_cases h:ad a
  · simp only [bF,h,this.mpr h,ite_true]
  · simp only [bF,h,show ¬ad (ew a) from fun x=>h (this.mp x),ite_false]
theorem bk {R u} {H:List (ai R)} {a} (hu:u = true) (h:A u H a):A u H (ew a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(bZ a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bH h))
  · exact Or.inl h
theorem dQ {R} {a b:ai R} (op) (h:ad a) (g:ad b):ad (au op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dR {R u} (op) {a b:ai R} {H}
    (h:ad a ∨ ad b) (ha:A u H a) (hb:A u H b):A u H (au op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [au,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [au,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [au,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [au,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x;simp only [au,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [au,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [au,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x;simp only [au,ite_true,Bool.or_true]⟩)
theorem bc {R u} {H v} (w:ai R) (h:A u H v):A u (w :: H) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem eR {R u} (X:List (ai R)) {p H a b} (op) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q ah,Reach u X q ah ∧ A u ah (au op a b) ∧
      (∀ v,A u H v → A u ah v) ∧ q + bF a + bF b ≤ p + 1 + bF (au op a b):=by
  classical
  by_cases c:ad a ∨ ad b
  · refine ⟨p,H,hp,dR op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ad a <;> by_cases cb:ad b
    · simp only [bF,ca,cb,dQ op ca cb,ite_true];omega
    · simp only [bF,ca,cb,ite_true,ite_false];omega
    · simp only [bF,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ad a:=fun h=>c (Or.inl h)
    have cb : ¬ad b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bc _ h,?_⟩
    simp only [bF,ca,cb,ite_false];omega
theorem dE {R u} {H:List (ai R)} {d a b} (hd:aA u d) (ha:A u H a) (hb:A u H b) :
    ∃ op x y,db d a b = au op x y ∧ A u H x ∧ A u H y ∧ bF x = bF a ∧ bF y = bF b:=by
  rcases aB hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,ew b,rfl,ha,bk hu hb,rfl,ez b⟩
  · exact ⟨false,ew a,b,rfl,bk hu ha,hb,ez a,rfl⟩
theorem eA {R u} (X:List (ai R)) {p H a b} (d) (hd:aA u d) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q ah,Reach u X q ah ∧ A u ah (db d a b) ∧
      (∀ v,A u H v → A u ah v) ∧ q + bF a + bF b ≤ p + 1 + bF (db d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dE hd ha hb
  rw [e,← cx,← cy]
  exact eR X op hp hx hy
theorem cW {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aw k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dk {R u} {bi:ai R} (nc : ¬ad bi) {s ws}
    (h:Run u bi s ws) (X:List (ai R)) {p H}
    (hp:Reach u X p H) (hs:dN u H ws) :
    ∃ q ah,Reach u X q ah ∧ A u ah bi ∧ q + dy ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p H with
  | stop=>exact ⟨p,H,hp,hs _ (List.mem_cons_self ..),by simp only [dy,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bF,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have fX:dN u H _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp fX
    exact ⟨q,W,hW,hv,by simpa only [dy,← (eq.map bF).sum_eq] using hl⟩
  | @two s a b ab op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eA X op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dN u T (db op a b :: aw ka a (aw kb b ab)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases cW hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (cW hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dw:=dW a (aw kb b ab) ka
    have hlen' := dW b ab kb
    rw [cd] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cd,cd]
    omega
def O (a:az):ai aI:=fun r=>bit r a
def bE (f:ai aI):az:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem aZ (f:ai aI) (r:aI):bit r (bE f) = f r:=by
  simp only [bit,bE,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem bY (v:az):bE (O v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact aZ (O v) ⟨j,hj⟩
theorem dS (f:ai aI):O (bE f) = f:=by funext r;exact aZ f r
theorem gL (a:az):O (eP a) = ew (O a):=by funext r;exact cg _ _
theorem fr (d:Nat) (a b:az):O (bn d a b) = db d (O a) (O b):=by
  funext r;simp only [O,bQ,db];split_ifs <;> rfl
theorem eE {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aw d a l).map f = aw d (f a) (l.map f):=by cases d <;> rfl
theorem cv {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aw k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem cU (k:Bool) (a:az) (l:List az) :
    (aw k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k;rfl;exact List.toFinset_cons ..
private lemma bR (a b:az) (U:Finset az) :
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
theorem eC {u} {T:az} {k S} (h:Live u T k S) (v:List az)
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
    let mid:=aw kb b ab
    let tail:=aw ka a mid
    have er:ab.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ ab:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ ab:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:ab.Nodup:=Finset.nodup_toList _
    have bm:=cv kb b ab hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aw];rw [h];exact ar
      · dsimp only [mid,aw];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cv ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aw ka a (aw kb b ab)).toFinset = U
      rw [cU,cU,er]
      exact bR a b U
    have hf:bn d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bn d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bn d a b :: aw ka a (aw kb b ab)).map O) at progress
    rw [List.map_cons,eE,eE,fr] at progress
    have perm:(a :: b :: ab).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem fN (f:ai aI):bE (ew f) = eP (bE f):=by
  rw [← bY (eP (bE f)),gL,dS]
theorem eM (d:Bool) (f g:ai aI):bE (au d f g) = bN d (bE f) (bE g):=by
  apply aN;intro r;rw [aZ,bJ,aZ,aZ];cases d <;> rfl
theorem bU {u} {H:List (ai aI)} {a} (h:A u H a) :
    cD u ((H.map bE).map (cl u)) (bE a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bO
    cases b
    · exact Or.inl (aN fun i=>(aZ _ i).trans (aP i).symm)
    · exact Or.inr (aN fun i=>(aZ _ i).trans (be i).symm)
  · have:=fN a
    refine Or.inl ?_
    rw [← fq,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dL {u} {X:List (ai aI)} {p H}
    (h:Reach u X p H) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (H.map bE).map (cl u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (X.map bE).map (cl u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p H a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eM] at sub
    have rep:=dY d (bU ha) (bU hb)
    obtain ⟨k',S',hk,run',sub'⟩:=dZ (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aM (a:az):Bool := !(bit 0 a)
theorem fp {u} {w:List az} (h:w.all aM = true):w.map (cl u) = w:=by
  have e:w.map (cl u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact e9 (by have hw:=List.all_eq_true.mp h a ha;simp only [aM,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fd {u} {X:List az} {p H T} (hp:ay T) (nT:aM T = true) (nR:X.all aM = true)
    (h:Reach u (X.map O) p H) (hit:A u H (O T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ X:=by
  have hm:=bU hit
  rw [bY] at hm
  unfold cD at hm
  rw [e9 (by simp only [aM,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dL h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(X.map O).map bE = X:=by simp only [List.map_map,Function.comp_def,bY,List.map_id']
  rw [e,fp nR] at hs
  exact hs
theorem bD {u T k S} (h:Live u T k S) {r s:aI}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bQ,bQ,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem cZ {u T k S} (h:Live u T k S) (X:List az) (a:az)
    (sub : ∀ v ∈ S,v ∈ X) (r s:aI) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ X,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bD h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cF {u T k S} (h:Live u T k S) (none:u = false) {r s:aI}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bQ] at hp hn
      subst none
      rcases aB hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def gV (u:Bool) (X:List az) (T:az) (L:Nat):Prop :=
  ∀ p H,Reach u (X.map O) p H → A u H (O T) → L ≤ p
def ac (u:Bool) (T:az) (cap:Nat) (S:Finset az):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def c8 (T:az) (X:List az) (a:az):Prop :=
  ∃ r s:aI,bit r T ≠ bit s T ∧ ∀ v ∈ X,v ≠ a → bit r v = bit s v
theorem dd {u X T L} (hp:ay T) (nT:aM T = true) (nR:X.all aM = true)
    (essential : ∀ a ∈ X,c8 T X a)
    (noRun:ac u T L X.toFinset):gV u X T (L + 1):=by
  intro p H h ha
  obtain ⟨k,S,hk,run,hs⟩:=fd hp nT nR h ha
  have he:X.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact cZ run X a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bM {v:az} (hv:ay v) : ¬ad (O v):=by
  rintro ⟨b,h⟩
  have hr:cD false [] v:=by
    apply bO
    cases b
    · exact Or.inl (aN fun i=>(congrFun h i).trans (aP i).symm)
    · exact Or.inr (aN fun i=>(congrFun h i).trans (be i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):az:=BitVec.ofNat 64 a
def bo:Nat:=18446744073709551615
def ep (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fh (w p:Nat):ep w p = w.testBit p:=by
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
theorem aj (r:aI) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem an (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bt (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cq (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem gJ {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bT (w p:Nat):es w (Nat.pow 2 p) = w.testBit p:=by
  unfold es
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [an,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [an,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [gJ hnz];rfl
theorem fP (o a b:Nat):W (nb o a b) = bn o (W a) (W b):=by
  apply aN;intro r;rw [bQ,aj,aj,aj]
  by_cases h0:o = 0
  · subst h0;exact an a b _
  by_cases h1:o = 1
  · subst h1;exact bt a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cq,an];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [gJ h0,gJ h1,gJ h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cq,an];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem fS (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aA u e ∧ ∀ a b,bn o a b = bn e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bn,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem gZ:W bo = c7:=by
  apply aN;intro r;rw [aj,be];revert r;decide +kernel
theorem gW {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def aV (R:List Nat):List az:=R.map fun i=>W (xN i)
def fv (u:Bool) (R:List Nat) (T L:Nat):Prop:=gV u (aV R) (W T) L
def bd (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (aV R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev hO (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aM (W T) = true ∧ (aV R).Nodup ∧ (aV R).all aM = true ∧
  (∀ a ∈ aV R,c8 (W T) (aV R) a) ∧ ay (W T)
theorem bI {T R E} (h:bd T R E = true):hO T R:=by
  simp only [bd,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ aV R,c8 (W T) (aV R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [aj,aj];intro eq;simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [aj,aj]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(aj 0 T).trans h0;simp only [aM,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aj 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aM,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,aP,aP] at hd;exact hd rfl
      · intro hh;rw [hh,be,be] at hd;exact hd rfl
theorem hV {u T R E K} (hB:bd T R E = true) (h:ac u (W T) K (aV R).toFinset) :
    fv u R T (K + 1):=by
  have b:=bI hB
  exact dd b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem d3 : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aQ (ws:List az) (a b:az) (d:Nat) (ka kb:Bool):List az :=
  bn d a b :: aw ka a (aw kb b ((ws.erase a).erase b))
theorem dU {l:List az} (h:l.Nodup) (a:az):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fy {u} {T:az} {cap:Nat} {ws:List az} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aA u d → ∀ ka kb,a ≠ b → bn d a b ∉ ws →
      ay (bn d a b) → (aQ ws a b d ka kb).length ≤ cap →
      ac u T (cap - 1) (aQ ws a b d ka kb).toFinset) :
    ac u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bn d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dm tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ab:=(ws.erase a).erase b
    have er:ab.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ab = (ws.erase a).erase b by rfl,dU (hn.erase _) b,dU hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aw ka a (aw kb b ab)).toFinset = U:=by
      rw [cU,cU,er,he,her]
      exact bR a b U
    have rn:ab.Nodup:=(hn.erase _).erase _
    have ar:a ∉ ab:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ ab:=(hn.erase a).not_mem_erase
    have nk:=cv kb b ab rn br
    have ax:a ∉ aw kb b ab:=by cases hkb:kb;exact ar;simp only [aw,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(aQ ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cv ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aQ ws a b d ka kb).toFinset = insert (bn d a b) U:=by
      change (bn d a b :: aw ka a (aw kb b ab)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fF tail
    have len:(aQ ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def el (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bv (ab:List Nat) (a b z:Nat) (ka kb:Bool):List az:=W z :: aw ka (W a) (aw kb (W b) (ab.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aT (ab:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ab else ab) else bif kb then b :: ab else ab)
theorem dG (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aT ab a b z ka kb).map W).toFinset = (bv ab a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aT,bv,aw,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem eV (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aT ab a b z ka kb).length = (bv ab a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aT,bv,aw,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem eW {ab:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aT ab a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ab:=by
  cases ka <;> cases kb <;> simp only [aT,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fE {ab:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bv ab a b z ka kb).Nodup) :
    ((aT ab a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aT ab a b z ka kb).map W).toFinset.card = (bv ab a b z ka kb).length:=by
    rw [dG,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,eV]
def iO:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>iO xs n
theorem ek : ∀ {l:List α} {n:Nat} {x:α},iO l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (ek h)
def g0:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && g0 (y :: l)
theorem fQ {l:List Nat} (h:g0 l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [g0,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [g0,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fw {l:List Nat} (h:g0 l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=fQ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>gW (h2 x hx) (h2 y hy) e⟩
def c9 (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ac u (W T) k (s.map W).toFinset
theorem eQ (u T k):c9 u T k []:=fun _ h=>by cases h
private lemma ba {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ c7) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bo || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bo || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact gZ))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem bq {u R T E K W'} (hB:bd T R E = true) (hI:c9 u T K W')
    (h:W'.contains (R.map xN) = true):fv u R T (K + 1):=by
  apply hV hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [aV,List.map_map,Function.comp_def] using this
def I {R S:Type} (rows:S → R) (a:ai R):ai S:=fun r=>a (rows r)
theorem dT {R S:Type} (rows:S → R) (k:Bool) (a:ai R) (ws) :
    (aw k a ws).map (I rows) = aw k (I rows a) (ws.map (I rows)):=by cases k <;> rfl
theorem cJ {R S:Type} (rows:S → R) (d) (a b:ai R) :
    I rows (db d a b) = db d (I rows a) (I rows b):=by unfold db;split_ifs <;> rfl
theorem em {R S:Type} {u} (rows:S → R) {bi s ws} (h:Run u bi s ws) :
    Run u (I rows bi) s (ws.map (I rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dT,cJ] at ih ⊢;exact Run.two op hd ka kb ih
theorem dz {R S:Type} {u} (rows:S → R) {bi s ws} (h:Run u bi s ws)
    (nc : ¬ad (I rows bi)) {X:List (ai S)} {p H L}
    (hp:Reach u X p H) (hs:dN u H (ws.map (I rows)))
    (hl : ∀ q bs,Reach u X q bs → A u bs (I rows bi) → L ≤ q) :
    L + dy (ws.map (I rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dk nc (em rows h) X hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aX:=Nat × Nat × List Nat × Bool
def cr (u:Bool) (R:List Nat) (T:Nat) (s:aX):Prop :=
  (∃ (f:aI → aI) (X:List az),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ aV R,A u (X.map O) (I f (O a))) ∧
    ¬ad (I f (O (W T))) ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def eK (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (eK d l)
def eX (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>eX u (bif el u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eB (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aI → aI) (v:Nat):ai aI:=I f (O (W v))
def PS (u:Bool) (f:aI → aI) (H:List (ai aI)) (P:List Nat):Prop := ∀ v ∈ P,A u H (RF f v)
theorem cp (f:aI → aI) (v:Nat) (r:aI):RF f v r = v.testBit (f r).val:=aj _ _
theorem dB {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aj] at h;rw [cp,cp]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem en {f:aI → aI}:RF f 0 = fun _=>false:=by funext r;rw [cp];exact Nat.zero_testBit _
theorem gg {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fg {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = ew (RF f m):=by
  funext r;have h:=dom r;rw [aj] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cp,cp]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem fU {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bF (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ad (RF f v):=by
      rw [← dB dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,en];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gg dom];exact ⟨true,rfl⟩
    simp only [bF,c,↓reduceIte];exact Nat.le_refl 1
theorem hR {u} {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P v} (hP:PS u f H P)
    (h:av u d P v = true):A u H (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dB dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,en];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gg dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fg dom] at e
    have e' := bk hu e;rwa [bZ] at e'
theorem gd {u} {f:aI → aI} {X H p P} (o a b:Nat) (ho:el u o = true) (hr:Reach u X p H) (hP:PS u f H P)
    (ha:A u H (RF f a)) (hb:A u H (RF f b)) :
    ∃ ah,Reach u X (p + 1) ah ∧ PS u f ah P ∧ A u ah (RF f (nb o a b)) ∧ ∀ v,A u H v → A u ah v:=by
  obtain ⟨e,he,heq⟩:=fS u o ho
  have hn:RF f (nb o a b) = db e (RF f a) (RF f b):=by unfold RF;rw [fP,heq,fr,cJ]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dE (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bc _ (hP v hv),?_,fun v hv=>bc _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fk {u} {f:aI → aI} {H P} (hP:PS u f H P) (i:Nat):A u H (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,en⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem fG {u} {f:aI → aI} {X} (cs:List (Nat × Nat × Nat)) {H p P} (hr:Reach u X p H)
    (hP:PS u f H P) : ∃ ah,Reach u X (p + cs.length) ah ∧ PS u f ah (eX u P cs):=by
  induction cs generalizing H p P with
  | nil=>exact ⟨H,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ah,Reach u X (p + 1) ah ∧ PS u f ah (bif el u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:el u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bc _ (hP v hv)⟩
      · obtain ⟨ah,h1,h2,h3,_⟩:=gd c.1 _ _ ho hr hP (fk hP c.2.1) (fk hP c.2.2)
        refine ⟨ah,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ah,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bK:=Nat × Nat × Nat × List Nat
def cu (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cu u d m)
def ch (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then ch u d P vs (Nat.add acc 1)
    else if avD u d P m then ch u d P vs acc
    else none
def dl (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def d8 (u:Bool) (k:Nat) (ab:List Nat) (a b z:Nat) (ka kb:Bool) (c:bK):Bool :=
  match ch u c.1 c.2.2.2 ab 0 with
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
theorem cL {u} {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u H (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact hR dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cu u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dB dom v]
    unfold cu at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fg dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bk hn.1 got
      rwa [bZ] at out
    · exact got
theorem cM {u} {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) :
    ∀ (l:List Nat) (acc s0:Nat),ch u d P l acc = some s0 →
      (∀ v ∈ l,A u H (RF f v)) ∧ acc + eK d l = s0
  | [],acc,s0,h=>by
    simp only [ch,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eK,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold ch at h;dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h;cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cM dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact cL dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eK d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cM dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cL dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (eK d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem gS {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eK d l ≤ dy (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cd];exact Nat.add_le_add (fU dom v) ih
theorem dV {f:aI → aI} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ai aI)) :
    dl d ka a + dy l ≤ dy (aw ka (RF f a) l):=by
  cases ka
  · simp only [dl,aw,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (fU dom a) _
theorem fn (f:aI → aI) (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bv ab a b z ka kb).map O).map (I f) =
      RF f z :: aw ka (RF f a) (aw kb (RF f b) (ab.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bv,aw,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gi (u:Bool) (_R:List Nat) (T:Nat) (c:bK):Prop :=
  ∃ (f:aI → aI) (X:List az) (H:List (ai aI)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ad (I f (O (W T))) ∧ Reach u (X.map O) c.2.2.1 H ∧ PS u f H c.2.2.2 ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → c.2.1 ≤ p
theorem fx {u R T c k ab a b o ka kb} (hc:gi u R T c) (ho:el u o = true)
    (nd:(bv ab a b (nb o a b) ka kb).Nodup)
    (h:d8 u k ab a b (nb o a b) ka kb c = true) :
    ac u (W T) k (bv ab a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,X,H,dom,nc,hr,hP,lo⟩:=hc
  unfold d8 at h
  cases hr0:ch u c.1 c.2.2.2 ab 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cM dom hP ab 0 s0 hr0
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
        (eK c.1 ab + cn c.1 (nb o a b)) + (dl c.1 ka a + dl c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dl c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dl c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (X.map O) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u H v → A u bank' v) ∧
        k + q < c.2.1 + ((eK c.1 ab + cn c.1 (nb o a b)) + (dl c.1 ka a + dl c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨ah,n1,n2,n3,n4⟩:=gd o a b ho hr hP (cL dom hP ha') (cL dom hP hb')
        refine ⟨_,ah,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,H,hr,hP,cL dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:dN u bank' (((bv ab a b (nb o a b) ka kb).map O).map (I f)):=by
      rw [fn]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aw kb (RF f b) (ab.map (RF f)),A u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact cL dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv;exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact cL dom r2 (hka rfl)
        · exact kb' v hv
    have cP:=dz f (eC run _ nd rfl) nc r1 supp lo
    rw [fn,cd] at cP
    have m1:=dV dom ka a (aw kb (RF f b) (ab.map (RF f)))
    have m2:=dV dom kb b (ab.map (RF f))
    have m3:=gS dom ab
    have m4:=fU dom (nb o a b)
    omega
def ck (u:Bool) (Z:List aX) (c:Nat × List (Nat × Nat × Nat)):bK :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(eX u (eB s.1 s.2.2.1) c.2).map (cu u s.1))
theorem d9 {u d} {f:aI → aI} {H P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f H P):PS u f H (P.map (cu u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cu
  dsimp only
  split
  · rename_i hn
    rw [fg dom]
    simp only [Bool.and_eq_true] at hn
    exact bk hn.1 (hP x hx)
  · exact hP x hx
theorem bL {u R T} {Z:List aX} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cr u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ck u Z),gi u R T c:=by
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
  obtain ⟨H,b1,b2⟩:=fG q.2 (Reach.start (u:=u) (X:=X.map O)) ps
  exact ⟨f,X,H,dom,nc,by simpa only [ck,Nat.zero_add] using b1,
    by simpa only [ck] using d9 dom b2,lo⟩
def bh (f:aI → aI) (a:az):=bE fun r=>bit (f r) a
theorem aO (f:aI → aI) (a:az) (r:aI):bit r (bh f a) = bit (f r) a:=aZ _ _
theorem fe (f:aI → aI) (d:Nat) (a b:az):bh f (bn d a b) = bn d (bh f a) (bh f b):=by
  apply aN;intro r;simp only [aO,bQ]
theorem ff (f:aI → aI) (onto:Function.Surjective f):Function.Injective (bh f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aO,aO,hr] at he
  exact he
theorem di (f:aI → aI):bh f zero = zero ∧ bh f c7 = c7:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aO f zero ⟨j,hj⟩).trans ((aP _).trans (aP ⟨j,hj⟩).symm)
  · exact (aO f c7 ⟨j,hj⟩).trans ((be _).trans (be ⟨j,hj⟩).symm)
theorem eD {u T k S} (h:Live u T k S) (f:aI → aI) (onto:Function.Surjective f) :
    Live u (bh f T) k (S.image (bh f)):=by
  have inj:=ff f onto
  obtain ⟨fz,fo⟩:=di f
  have pp (v) (p:ay v):ay (bh f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bh f (bn d a b) ∉ (insert a (insert b U)).image (bh f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,fe] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gl:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gm:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def hS:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def c6:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cf (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (hS i)) (Nat.land v (gl i) <<< c6 i)) (Nat.land v (gm i) >>> c6 i)
def ft (i:Nat) (r:aI):aI :=
  if (gl i).testBit r.val then Fin.ofNat 64 (r.val + c6 i) else
    if (gm i).testBit r.val then Fin.ofNat 64 (r.val - c6 i) else r
def d2 (i:Nat) (r:aI):Prop :=
  ((hS i).testBit r.val = true ∧ (ft i r).val = r.val ∧ (decide (c6 i ≤ r.val) && (gl i).testBit (r.val - c6 i)) = false ∧ (gm i).testBit (c6 i + r.val) = false) ∨
  ((hS i).testBit r.val = false ∧ c6 i ≤ r.val ∧ (ft i r).val = r.val - c6 i ∧ (gl i).testBit (r.val - c6 i) = true ∧ (gm i).testBit (c6 i + r.val) = false) ∨
  ((hS i).testBit r.val = false ∧ (ft i r).val = c6 i + r.val ∧ (decide (c6 i ≤ r.val) && (gl i).testBit (r.val - c6 i)) = false ∧ (gm i).testBit (c6 i + r.val) = true)
theorem cN : ∀ (i:Fin 5) (r:aI),d2 i.val r ∧ ft i.val (ft i.val r) = r:=by
  unfold d2;decide +kernel
theorem dC (i:Nat) (hi:i < 5) (v:Nat):W (cf i v) = bh (ft i) (W v):=by
  apply aN;intro r;rw [aj,aO,aj]
  have e:(cf i v).testBit r.val = (((v.testBit r.val && (hS i).testBit r.val) ||
      (decide (c6 i ≤ r.val) && (v.testBit (r.val - c6 i) && (gl i).testBit (r.val - c6 i)))) ||
      (v.testBit (c6 i + r.val) && (gm i).testBit (c6 i + r.val))):=by
    have s1:((Nat.land v (gl i) <<< c6 i).testBit r.val) =
        (decide (c6 i ≤ r.val) && (Nat.land v (gl i)).testBit (r.val - c6 i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gl i))
    have s2:((Nat.land v (gm i) >>> c6 i).testBit r.val) =
        (Nat.land v (gm i)).testBit (c6 i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gm i))
    unfold cf;rw [bt,bt,s1,s2,an,an,an]
  rw [e]
  rcases (cN ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (ft i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (c6 i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (ft i r).val = r.val - c6 i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (ft i r).val = c6 i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (c6 i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bz (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cf i v) v
theorem dX : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bz l a) = W (bz l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cf i a) = W (cf i b):=dX l hl' h
    rw [dC i hi a,dC i hi b] at e
    apply aN;intro r
    have e' := congrArg (bit (ft i r)) e
    rw [aO,aO,(cN ⟨i,hi⟩ r).2] at e'
    exact e'
def eL (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bz l T) T
theorem fa {u T k} (l:List Nat) (hT:eL T l = true) (s:List Nat)
    (h:ac u (W T) k ((s.map (bz l)).map W).toFinset):ac u (W T) k (s.map W).toFinset:=by
  simp only [eL,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ac u (W (bz l T)) k ((s.map (bz l)).map W).toFinset),
      ac u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bz [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ac u (W (cf i T)) k ((s.map (cf i)).map W).toFinset:=by
        apply ih hl' (cf i T) (s.map (cf i))
        have e1:(s.map (cf i)).map (bz l) = s.map (bz (i :: l)):=by rw [List.map_map];rfl
        have e2:bz l (cf i T) = bz (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (ft i):=fun r=>⟨ft i r,(cN ⟨i,hi⟩ r).2⟩
      have r2:=eD run (ft i) onto
      rw [← dC i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cf i)).map W).toFinset = (s.map W).toFinset.image (bh (ft i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dC i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev iR:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev fO:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bw (q:iR):fO :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def hU (T:Nat) (q:iR):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  ep T q.1 && ep T q.2.2.2.1 && ep T q.2.2.2.2.2 &&
  !(ep T q.2.1) && !(ep T q.2.2.1) && !(ep T q.2.2.2.2.1)
theorem cE (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
  have hadd:=cE (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem bS {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bA (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dD b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem ds {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem d5 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [an,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dt {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← d5 hv]
  rw [bA,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bB {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
def aL (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aL N m) (Nat.pow 2 N))
theorem cX (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aL N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aL,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=cX N m x hx
    change x * (1 + aL N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aL N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aL N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aL N m * x * 2 ^ N < 2 ^ N + aL N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aL N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aL N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aL N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem cY (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aL N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aL N (m + 1)) = 2 ^ N * Nat.mul x (aL N m) + x:=by
      change x * (1 + aL N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aL N m)]
      rw [Nat.mul_comm (aL N m) x,Nat.mul_comm (x * aL N m) (2 ^ N)]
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
      exact cY N m x hx i' j (by omega) hj
def bg (bP aS:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif es w m then bP else 0) (Nat.mul (bg bP aS w ms) aS)
theorem eG (N w:Nat) : ∀ P:List Nat,
    bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bg,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eG N w ps
    simp only [List.map_cons,bg,List.length_cons,Nat.succ_mul,bT]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eH (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bg,bt,bT]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have fX:i' * N + N + j - N = i' * N + j:=by omega
      rw [fX]
      exact eH N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def ak (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif es w m then 1 else 0) (Nat.mul (ak w ms) 2)
theorem co (w:Nat) : ∀ Q:List Nat,ak w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,ak,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=co w qs
    simp only [List.map_cons,ak,List.length_cons,Nat.pow_succ,bT]
    change ((bif w.testBit q then 1 else 0) ||| (ak w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dr (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (ak w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,ak,bt,bT]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (ak w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (ak w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ak w (qs.map (Nat.pow 2)) * 2 = ak w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (ak w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ak w (qs.map (Nat.pow 2)) * 2 = ak w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
  obtain ⟨idx,hidx,htb⟩:=bB hlt hne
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
  · obtain ⟨v,hv,hvp,hvq⟩:=cF run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aj];exact hpi.2) (by rw [aj];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aj] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bD run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aj,aj,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aj,aj];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def de:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (de fuel mid (xs.take mid)) (de fuel (Nat.sub n mid) (xs.drop mid))
def bj (l:List α):Index α:=de 16 l.length l
def cS:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>iO xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cS l i else cS r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cG {et:Index α} {i:Nat} {x:α} (h:cS et i = some x) :
    x ∈ Index.flatten et:=by
  induction et generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact ek h
    | inr mid =>
      simp only [cS] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bK × List iR × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bK:=t.1
def Tabs.kws (t:Tabs):List iR:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ec (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bK) (_kwms:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ab:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cS cuts i with
    | some c=>d8 u k ab a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match iO perms (Nat.div d nl),cS nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aT ab a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bz l w) s))
    | _,_=>false
def aE:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aE ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cQ (u:Bool) (ao k rlen n0 n1 nl:Nat) (cuts:Index bK) (aD:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D ap:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m ao) then some hs
  else match hs with
    | h :: hs' => if ec u k n0 n1 nl cuts aD perms nx (D ++ ap) a b z ka kb h then some hs' else none
    | []=>none
def aF (u:Bool) (ao k rlen n0 n1 nl:Nat) (cuts:Index bK) (aD:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cH dA af kz:Nat) (D ap hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor af kz
  match cQ u ao k rlen n0 n1 nl cuts aD perms nx D ap a b z true true (Nat.lor m0 (Nat.lor cH dA)) hs with
  | none=>none
  | some hs1 =>
  match cQ u ao k rlen n0 n1 nl cuts aD perms nx D ap a b z true false (Nat.lor m0 cH) hs1 with
  | none=>none
  | some hs2 =>
  match cQ u ao k rlen n0 n1 nl cuts aD perms nx D ap a b z false true (Nat.lor m0 dA) hs2 with
  | none=>none
  | some hs3 =>
  cQ u ao k rlen n0 n1 nl cuts aD perms nx D ap a b z false false m0 hs3
def bx (u:Bool) (ao k rlen n0 n1 nl:Nat) (cuts:Index bK) (aD:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cH b ub vb dA af:Nat) (D ap hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bo || mem1 z0 s then some hs
      else aF true ao k rlen n0 n1 nl cuts aD perms nx a b z0 cH dA af (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D ap hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bo || mem1 z1 s then some hs1
      else aF true ao k rlen n0 n1 nl cuts aD perms nx a b z1 cH dA af (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D ap hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bo || mem1 z2 s then some hs2
      else aF true ao k rlen n0 n1 nl cuts aD perms nx a b z2 cH dA af (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D ap hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bo || mem1 z3 s then some hs3
    else aF true ao k rlen n0 n1 nl cuts aD perms nx a b z3 cH dA af (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D ap hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bo || mem1 z0 s then some hs
      else aF false ao k rlen n0 n1 nl cuts aD perms nx a b z0 cH dA af (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D ap hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bo || mem1 z1 s then some hs1
    else aF false ao k rlen n0 n1 nl cuts aD perms nx a b z1 cH dA af (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D ap hs1
def eT (u:Bool) (ao k rlen n0 n1 nl:Nat) (cuts:Index bK) (aD:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cH:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dA) :: bs,_ :: ap,_ :: sfs,aG,hs =>
    let gQ:=match sfs with | x :: _=>x | []=>0
    let af:=Nat.lor aG gQ
    match bx u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH b ub vb dA af D ap hs with
    | none=>none
    | some hs' => eT u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH (b :: D) bs ap sfs (Nat.lor aG dA) hs'
  | _,_,_,_,hs=>some hs
def fC (u:Bool) (ao k rlen n0 n1 nl:Nat) (cuts:Index bK) (aD:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cH) :: as,_ :: asWs,_ :: sfs,aG,hs =>
    match eT u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH D as asWs sfs aG hs with
    | none=>none
    | some hs' => fC u ao k rlen n0 n1 nl cuts aD perms nx s (a :: D) as asWs sfs (Nat.lor aG cH) hs'
  | _,_,_,_,hs=>some hs
def hX (u:Bool) (bP aS cj ao:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bg bP aS w PM
  let vw:=Nat.mul (ak w QM) cj
  let vw' := bif u then vw else Nat.sub ao vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def gR (u:Bool) (T:Nat) (k n0 n1 nl bP aS cj ao:Nat) (PM QM:List Nat)
    (cuts:Index bK) (aD:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(g0 s && !(mem1 T s)) then none
  else
    let cK:=s.map (hX u bP aS cj ao PM QM)
    fC u ao k (s.length - 2) n0 n1 nl cuts aD perms nx s [] cK s (aE cK) 0 hs
def cc (u:Bool) (T k n0 n1 nl bP aS cj ao:Nat) (PM QM:List Nat)
    (cuts:Index bK) (aD:Index fO) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match gR u T k n0 n1 nl bP aS cj ao PM QM cuts aD perms nx s hs with
    | none=>false
    | some hs' => cc u T k n0 n1 nl bP aS cj ao PM QM cuts aD perms nx ss hs'
abbrev bC (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gi u R T c) ∧ t.kws.all (hU T) = true ∧ t.perms.all (eL T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dO (T:Nat) (t:Tabs):Bool :=
  t.kws.all (hU T) && t.perms.all (eL T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ep T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ep T n))
theorem ci {u R T t} (hc : ∀ c ∈ t.cuts,gi u R T c) (h:dO T t = true):bC u R T t:=by
  simp only [dO,fh,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem eU {u R T t k ah o ab a b ja jb i} {ct:Index bK} {nx:Index (List Nat)} (ht:bC u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah)
    (hn : ∀ s ∈ ah,ac u (W T) k (s.map W).toFinset)
    (ho4:el u o = true) (nk:(bv ab a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aT ab a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ec u k t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx ab a b (nb o a b) ja jb i = true) :
    ac u (W T) k (bv ab a b (nb o a b) ja jb).toFinset:=by
  unfold ec at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:iO t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ah.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cS nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ah.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dw,hall0⟩:=hi
        have hall : ∀ x ∈ aT ab a b (nb o a b) ja jb,mem1 (bz l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (ek hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eL,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dG]
        apply fa l hsym
        have fX:(((aT ab a b (nb o a b) ja jb).map (bz l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aT ab a b (nb o a b) ja jb).map (bz l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bz l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,dX l hlt5 he⟩
          exact hgen _ (fE nk)
        have hcard:(s.map W).toFinset.card ≤ (((aT ab a b (nb o a b) ja jb).map (bz l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dw]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le fX hcard]
        exact hn s (hnx ▸ cG hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cS ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact fx (ht.1 q (hct ▸ cG hg)) ho4 nk hi
def cO (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ae (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem dI (u:Bool) (P Q:List Nat):ae u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aC {u P Q m1 m2 l1 l2} (h1:ae u P Q m1 l1) (h2:ae u P Q m2 l2) :
    ae u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bt,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bf {u P Q x} (hx:cO u P Q x):ae u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem gU (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (ak w (Q.map (Nat.pow 2))) (aL Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cO u P Q (w,bg (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bg (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bg (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bg (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (ak w (Q.map (Nat.pow 2))) (aL N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eG N w P
  have hvw:vw < 2 ^ (M * N):=cX N M (ak w (Q.map (Nat.pow 2))) (co w Q)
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
  have etu:=eH N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [cY N M (ak w (Q.map (Nat.pow 2))) (co w Q) i j hi hj,dr w Q j hj]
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
    rw [Bool.cond_false,an,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cq,etu,etv']
    simp only [↓reduceIte]
theorem d1 (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cO u P Q x) →
    ae u P Q ((aE ws).headD 0) (ws.map Prod.fst)
  | [],_=>dI u P Q
  | x :: xs,hxs=>by
    have ih:=d1 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bf (hxs x (List.mem_cons_self ..))
    unfold aE
    cases hs:aE xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bt,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aC hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aC hx ih
theorem dJ {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ae u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem ed {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ae u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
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
  · rw [an,dt hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cq,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem aW (ab:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ab ++ z :: aw ja a (aw jb b [])).map W).toFinset = (bv ab a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bv,aw,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cR {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ah:List (List Nat)} {ct:Index bK} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D ap hs hs' : List Nat} {extra:List Nat}
    (ht:bC u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah) (hn : ∀ sx ∈ ah,ac u (W T0) k (sx.map W).toFinset)
    (ho4:el u o = true) (nk:(bv (D ++ ap) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aT (D ++ ap) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ ap).length) (hfit:(D ++ ap).length + (bl ja + bl jb) ≤ k)
    (hmc:ae u t.mts t.xts m ((D ++ ap) ++ extra))
    (hefin:(((D ++ ap) ++ extra).map W).toFinset = (bv (D ++ ap) a b (nb o a b) ja jb).toFinset)
    (hbr:cQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
      D ap a b (nb o a b) ja jb m hs = some hs') :
    ac u (W T0) k (bv (D ++ ap) a b (nb o a b) ja jb).toFinset:=by
  unfold cQ at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ec u k t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx (D ++ ap) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact eU ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dH ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem d6 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ah:List (List Nat)} {ct:Index bK} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cH dA af kz:Nat} {D ap hs hs' : List Nat}
    (ht:bC u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah) (hn : ∀ sx ∈ ah,ac u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aA u o)
    (hperm:(a :: b :: (D ++ ap)).Perm s)
    (hfit:(D ++ ap).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ae u t.mts t.xts af (D ++ ap))
    (hka:ae u t.mts t.xts cH [a]) (hkb:ae u t.mts t.xts dA [b])
    (hkz:ae u t.mts t.xts kz [nb o a b])
    (hchk:aF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
      a b (nb o a b) cH dA af kz D ap hs = some hs') :
    ac u (W T0) k (bv (D ++ ap) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:el u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [el,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ ap)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bv (D ++ ap) a b z ja jb).Nodup:=by
    have n1:=cv jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aw jb (W b) ((D ++ ap).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aw,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cv ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ ap)).map W:=by
      rcases cW hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases cW h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aT (D ++ ap) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases eW hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aF at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ ap).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set ao:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ah.length
  set cuts:=ct
  set aD:=bj (t.kws.map bw)
  set m0:=Nat.lor af kz
  cases h1:cQ u ao k (s.length - 2) n0 n1 nl cuts aD t.perms nx D ap a b z true true (Nat.lor m0 (Nat.lor cH dA)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cQ u ao k (s.length - 2) n0 n1 nl cuts aD t.perms nx D ap a b z true false (Nat.lor m0 cH) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cQ u ao k (s.length - 2) n0 n1 nl cuts aD t.perms nx D ap a b z false true (Nat.lor m0 dA) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (aC hkR hkz) (aW (D ++ ap) a b z false false) hchk
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aC (aC hkR hkz) hkb;rwa [List.append_assoc] at h) (aW (D ++ ap) a b z false true) h3
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aC (aC hkR hkz) hka;rwa [List.append_assoc] at h) (aW (D ++ ap) a b z true false) h2
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aC (aC hkR hkz) (aC hka hkb);rwa [List.append_assoc] at h) (aW (D ++ ap) a b z true true) h1
theorem eI {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ah:List (List Nat)} {ct:Index bK} {nx:Index (List Nat)} {s:List Nat} {a ua va cH b ub vb dA af o:Nat} {ja jb:Bool}
    {D ap hs hs_out:List Nat}
    (ht:bC u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah) (hn : ∀ sx ∈ ah,ac u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aA u o)
    (hperm:(a :: b :: (D ++ ap)).Perm s) (hfit:(D ++ ap).length + (bl ja + bl jb) ≤ k)
    (ha:cO u t.mts t.xts (a,ua,va,cH)) (hb:cO u t.mts t.xts (b,ub,vb,dA))
    (hkR:ae u t.mts t.xts af (D ++ ap))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ c7)
    (hpk:bx u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
      s a ua va cH b ub vb dA af D ap hs = some hs_out) :
    ac u (W T) k (bv (D ++ ap) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    d6 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bf ha) (bf hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bx at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bo || mem1 (Nat.land a b) s then some hs
        else aF false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
          a b (Nat.land a b) cH dA af (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D ap hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=ba hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bo || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dJ (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [an,an,bt,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [an,an];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=ba hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bo || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dJ (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [an,bt,an,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bt,bt];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bo || mem1 (Nat.land a b) s then some hs
        else aF true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
          a b (Nat.land a b) cH dA af (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D ap hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bo || mem1 (Nat.lor a b) s then some hs1
          else aF true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
            a b (Nat.lor a b) cH dA af (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D ap hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bo || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aF true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cH dA af (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D ap hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=ba hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bo || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=ed (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [an,an];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=ba hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bo || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=ed (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bt,bt];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=ba hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bo || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=ed (u:=true) (z:=nb 2 a b) (@bS ua ub _ ha.1) (@bS va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bA,bA,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cq,an,cq,an]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=ba hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bo || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=ed (u:=true) (z:=nb 3 a b) (@bS ub ua _ hb.1) (@bS vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bA,bA,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cq,an,cq,an]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fm {u:Bool} {ao k rlen n0 n1 nl:Nat} {cuts:Index bK} {aD:Index fO}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cH:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aG:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cO u P Q x) → ae u P Q aG D →
    eT u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH D ws wsWs (aE ws) aG hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (af:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ae u P Q af (pW ++ bW) ∧
      bx u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH w.1 w.2.1 w.2.2.1 w.2.2.2 af pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aG hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cO u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cO u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=d1 u P Q tl htl
      unfold eT at hgo
      cases hst:aE tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aE l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aE;cases aE tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aE (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aE;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ae u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aC hkP hsf_cov
        cases hpk_eq:bx u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aG sf) D tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨D,tlWs,Nat.lor aG sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ae u P Q (Nat.lor aG hd.2.2.2) (hd.1 :: D):=by
              have hc:=aC (bf hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aG = Nat.lor aG hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : eT u ao k rlen n0 n1 nl cuts aD perms nx s a ua va cH (hd.1 :: D) tl tlWs (aE tl) (Nat.lor aG hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aG hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,af,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gk {u:Bool} {ao k rlen n0 n1 nl:Nat} {cuts:Index bK} {aD:Index fO}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aG:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cO u P Q x) → ae u P Q aG D →
    fC u ao k rlen n0 n1 nl cuts aD perms nx s D ws wsWs (aE ws) aG hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (af:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ae u P Q af (pW ++ bW) ∧
        bx u ao k rlen n0 n1 nl cuts aD perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 af pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (af:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ae u P Q af (pW ++ bW) ∧
        bx u ao k rlen n0 n1 nl cuts aD perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 af pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aG hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cO u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cO u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fC at hgo
      cases hst:aE tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aE l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aE;cases aE tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aE (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aE;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:eT u ao k rlen n0 n1 nl cuts aD perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aG hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:eT u ao k rlen n0 n1 nl cuts aD perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aE tl) aG hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩:=fm tl tlWs D aG hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,af,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩:=fm tl tlWs D aG hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,af,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ae u P Q (Nat.lor aG hd.2.2.2) (hd.1 :: D):=by
              have hc:=aC (bf hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aG = Nat.lor aG hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fC u ao k rlen n0 n1 nl cuts aD perms nx s (hd.1 :: D) tl tlWs (aE tl) (Nat.lor aG hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aG hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,af,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,af,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem hL {u R T E t k ah s hs hs_out} {ct:Index bK} {nx:Index (List Nat)} (hB:bd T R E = true) (ht:bC u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah)
    (hn : ∀ sx ∈ ah,ac u (W T) k (sx.map W).toFinset)
    (h:gR u T k t.cuts.length (t.cuts.length + t.kws.length) ah.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aL t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bj (t.kws.map bw)) t.perms nx s hs = some hs_out) :
    ac u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bI hB
  unfold gR at h
  dsimp only at h
  cases hpre:g0 s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fw ha
    have lt:=(fQ ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=gW (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cK:=s.map (hX u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aL t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cK.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cK,cO u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact gU u t.mts t.xts (lt w hw)
    apply fy ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dw
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cK,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cK,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : fC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
        s [] cK s (aE cK) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gk cK s [] 0 hs hs_out hfst.symm hwinfo (dI u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW af hs' hs_r o ja jb},
        cO u t.mts t.xts (p1,u1,v1,k1) → cO u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ae u t.mts t.xts af (pW ++ bW) →
        bx u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bj (t.kws.map bw)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 af pW bW hs' = some hs_r →
        aA u o → W (nb o p1 p2) = bn d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ac u (W T) k (bv (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW af hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact eI ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,af,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,af,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dw;unfold aQ at h
        cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (fP d a c) fits
      have e:(aQ (s.map W) (W a) (W c) d ka kb).toFinset = (bv (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aQ bv;rw [fP];ext v;cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dw;unfold aQ at h
        cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fA hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [fP];exact (ex hd _ _).symm) fits
      have e:(aQ (s.map W) (W a) (W c) d ka kb).toFinset = (bv (pW ++ bW) c a (nb (dc d) c a) kb ka).toFinset:=by
        unfold aQ bv;rw [fP,ex hd];ext v;cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cV {u R T E t k ah} {ct:Index bK} {nx:Index (List Nat)} (hB:bd T R E = true) (ht:bC u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah)
    (hn : ∀ sx ∈ ah,ac u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cc u T k t.cuts.length (t.cuts.length + t.kws.length) ah.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aL t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bj (t.kws.map bw)) t.perms nx Ws hs = true →
    c9 u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cc at hl
    cases h1:gR u T k t.cuts.length (t.cuts.length + t.kws.length) ah.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aL t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bj (t.kws.map bw)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact hL hB ht hct hnx hn h1
      · exact cV hB ht hct hnx hn ss hs' hl st hst
def fT (t:Tabs) (n0 n1 bP M N aS cj ao:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aS (Nat.pow 2 t.xts.length) &&
  Nat.beq bP (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cj (aL t.xts.length t.mts.length) &&
  Nat.beq ao (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def d4 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bP M N aS cj ao:Nat) (PM QM:List Nat) (cuts:Index bK) (aD:Index fO):Prop :=
  bd T R E = true ∧ bC u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aS = Nat.pow 2 t.xts.length ∧
  bP = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cj = aL t.xts.length t.mts.length ∧
  ao = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aD = bj (t.kws.map bw)
theorem aY {u R T E t n0 n1 bP M N aS cj ao PM QM cuts} (hB:bd T R E = true) (ht:bC u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:fT t n0 n1 bP M N aS cj ao PM QM = true) :
    d4 u R T E t n0 n1 bP M N aS cj ao PM QM cuts (bj (t.kws.map bw)):=by
  simp only [fT,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dx {u R T E t k ah Wpart n0 n1 nl bP M N aS cj ao PM QM cuts aD} {nx:Index (List Nat)}
    (hs:List Nat) (hC:d4 u R T E t n0 n1 bP M N aS cj ao PM QM cuts aD)
    (hI:c9 u T k ah) (hnl:nl = ah.length) (hnx:(Index.flatten nx) = ah)
    (h:cc u T k n0 n1 nl bP aS cj ao PM QM cuts aD t.perms nx Wpart hs = true) :
    c9 u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cV hB ht ecuts hnx hI Wpart hs h
def gX (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def gM (T:Nat):Nat:=if T.testBit 0 then T ^^^ bo else T
def ag:List az:=aV [0,1,2,3,4,5]
def bX (r:aI) (i:Fin 6):Bool:=bit r (ag.getD i.val zero)
theorem gT:List.ofFn (fun i:Fin 6=>ag.getD i.val zero) = ag:=rfl
theorem gP (r:aI):List.ofFn (bX r) = ag.map (bit r):=by rw [← gT,List.map_ofFn];rfl
theorem gh : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem d0 (r:aI) (i:Fin 6):bX r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aj r (xN 0)).trans (d3 0 r)
  | ⟨1,_⟩=>exact (aj r (xN 1)).trans (d3 1 r)
  | ⟨2,_⟩=>exact (aj r (xN 2)).trans (d3 2 r)
  | ⟨3,_⟩=>exact (aj r (xN 3)).trans (d3 3 r)
  | ⟨4,_⟩=>exact (aj r (xN 4)).trans (d3 4 r)
  | ⟨5,_⟩=>exact (aj r (xN 5)).trans (d3 5 r)
theorem fM (r:aI):PEqualNP.MetaComplexity.tableIndex (bX r) = r.val:=by
  have he:bX r = fun i:Fin 6=>r.val.testBit i.val:=funext (d0 r)
  rw [he];exact gh r
theorem eN (T:Nat) : ∀ r:aI,bit r (W T) = gX T (bX r):=by
  intro r;rw [aj];simp only [gX,fM]
theorem fu (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aI) :
    bit r ((bG C.gates ag).getD i zero) = (C.wires (List.ofFn (bX r))).getD i false:=by
  rw [← fR,ea _ _ _ (fun g hg=>(h g hg).1),gP];rfl
def fs (b0 b1 b2 b3 b4 b5:Bool):aI :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eo (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    bX (fs b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [d0]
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
theorem eJ (x:Fin 6 → Bool) :
    bX (fs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eo]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem eO {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bG C.gates ag).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = gX T x:=by
  have heq' : (bG C.gates ag).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eJ x]
  change (C.wires (List.ofFn (bX (fs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fu C h C.output (fs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',eN]
theorem ge {T_raw:Nat} {E} (hB:bd (if T_raw.testBit 0 then T_raw ^^^ bo else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aK g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = gX T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aK g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bo else T_raw)) k ag.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bo else T_raw
  have b:=bI hB
  have goalEq:(bG C.gates ag).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aI:=⟨j,hj⟩
    exact (fu C legal C.output r).trans ((computes (bX r)).trans (eN T_raw r).symm)
  have hnorm:cl u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aj 0 T_raw).trans hb0
      rw [ht,e9 hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bo:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aj 0 T_raw).trans hb0
      rw [ht];unfold cl;simp only [hbw,Bool.true_and,ite_true]
      apply aN;intro r;rw [cg,aj,aj]
      have hfr:bo.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cT (u:=u) (bG C.gates ag) C.output
  unfold cD at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=gj (u:=u) C.gates ag legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ag at sub
  rw [fp b.2.2.2.1] at sub
  have eq:S = ag.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact cZ run ag a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem fV {u:Bool} {T L:Nat} {E} (hB:bd T [0,1,2,3,4,5] E = true) (low:fv u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ag.toFinset:=by
  intro k small run
  have nd:ag.Nodup:=(bI hB).2.2.1
  have steps:=eC run ag nd rfl
  obtain ⟨q,H,built,hit,_⟩:=dk (bM (bI hB).2.2.2.2.2) steps (ag.map O) Reach.start (fun _ h=>Or.inl h)
  have cP:=low q H built hit
  omega
theorem fB (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bu (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dw:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dw]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dw ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dw,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact fB g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ce (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aK g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aK,h,Bool.true_eq_false] at this
private lemma dv (gs:List Gate) (h:gs.countP aK = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aK g = true ∧
      (∀ x ∈ pre,aK x = false) ∧ (∀ x ∈ post,aK x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aK g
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
      have hz0:gs.countP aK = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aK x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma cA (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil];omega
private lemma cw (p q:Nat) (hle:p &&& q = p) :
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
private lemma dK {wa wb:List Bool} {va vb:Bool} (dw:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dw ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dw,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma bV (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma d7 (gs:List Gate) :
    gs.countP aK + gs.countP (fun q => !aK q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aK g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def gY (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dj {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (gM T) Tp = true)
    (hnm:gY T p0 p1 p2 p3 = true)
    (hB:bd Tp [0,1,2,3,4,5] E = true)
    (hf:fv true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (gX T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bo else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bd (if T.testBit 0 then T ^^^ bo else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [gY,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aK:=by
    by_contra hlt2
    have hle1:C.gates.countP aK ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold gX;have:=gh ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aK) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aK g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bu C.gates (ce C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cw p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aK = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dv C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aK,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p;unfold Circuit.wires;rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        bu pre (ce pre lgpre hpre) (x p0) (x p1) rfl (cw p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bu pre (ce pre lgpre hpre) (x p1) (x p2) rfl (cw p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bu pre (ce pre lgpre hpre) (x p2) (x p3) rfl (cw p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cA,cA];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cA,cA];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=bV g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=bV g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dK l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bu post (ce post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=bV g hgop hpre01 hv1
        have hstep01:=dK l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bu post (ce post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=d7 C.gates
  have lt:C.gates.countP (fun q => !aK q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=ge hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact fV hB hf k (by omega) (hTpEq ▸ run)
def dF (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dF base n (Nat.div w base)
def fD (base iP:Nat) (iQ:List Nat):List Nat :=
  iQ.flatMap (dF base iP)
def ee (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cm (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ep (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ep c 0
def ef (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cm (ee m i) r then Nat.pow 2 i else 0)) 0) 64

def dn (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=ee m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ep (xN i) (ef m r) == cm c r)) &&
  (List.range 64).all (fun r=>let q:=ef m r;ep d q && ((ep T q ^^ fl) == ep G r))
theorem dp {R T R' E' G d k vs m fl} (b:bd G R' E' = true) (lo:fv true R' G k)
    (h:dn R T R' G d vs m fl = true):cr true R T (d,k,vs,fl):=by
  have bp:=bI b
  simp only [dn,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fh] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aI → aI:=fun r=>⟨ef m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aI):bit (f r) (W d) = true:=(aj _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ aV R,A true ((aV R').map O) (I f (O a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=ee m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cm c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aj]
      exact (he r.val r.isLt).trans (by simp only [cm,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:A true ((aV R').map O) (O (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:I f (O (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ep c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ep c 0)
        rw [aj,aj]
        exact (he r.val r.isLt).trans (by simp only [cm,hc,Bool.cond_false,j,fh])
      rw [e]
      cases hp:ep c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bk rfl av
  have e:I f (O (W T)) = if fl then ew (O (W G)) else O (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aj]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aj _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (ef m r.val) = !(bit r (W G))
      rw [aj,← hr,Bool.not_not]
  refine ⟨⟨f,aV R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bM bp.2.2.2.2.2
    · intro hc
      apply bM bp.2.2.2.2.2
      rw [← bZ (O (W G))]
      exact bH hc
  · rw [e]
    cases fl
    · exact lo
    · intro p H hp ha
      change A true H (ew (O (W G))) at ha
      have hh:=bk rfl ha
      rw [bZ] at hh
      exact lo p H hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fD b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bj ((U b n ws).take len)
def eS (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ab:=Nat.div w base
    let gates:=(dF 256 count ab).map eS
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ab (Nat.pow 256 count))
def dP (dict:Index Nat) (cP:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cP then dP dict cP xs ((cS dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dP dict cP xs ((row.take (Nat.sub x cP)).reverse)
def F (dict:Index Nat) (cP:Nat) (ws:List Nat):List (List Nat) :=
  dP dict cP ws []
abbrev L:=c9 true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=eQ true
theorem S {T R E t n0 n1 bP M N aS cj ao PM QM cuts aD k hK nl} {nx:Index (List Nat)}
    (hc:d4 true R T E t n0 n1 bP M N aS cj ao PM QM cuts aD)
    (hp:L T k hK) (hn:nl = hK.length) (hx:Index.flatten nx = hK)
    (d:List (List Nat)) (hs:List Nat)
    (h:cc true T k n0 n1 nl bP aS cj ao PM QM cuts aD t.perms nx d hs = true) :
    L T (k + 1) d :=
  dx hs hc hp hn hx h
abbrev cC:=BinaryTree (Option Nat)
abbrev V (value:Nat):cC := .node (some value) .nil .nil
abbrev J (left right:cC):cC := .node none left right
def da:Nat → Nat → List Nat → List cC → cC
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let ab:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>da fuel ab more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>da fuel ab xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):cC :=
  da len shape (U b n ws) []
def dM:cC → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dM l (Nat.div w 2) else dM r (Nat.div w 2)
def dh (et:cC) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ab):=dM et w
      if Nat.beq v escape then Nat.mod ab b :: dh et escape b fuel (Nat.div ab b)
      else v :: dh et escape b fuel ab
def Y (et:cC) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dh et escape b 512)
abbrev aq R T (ss:List aX) := ∀ s ∈ ss,cr true R T s
theorem fi {R T}:aq R T []:=fun _ h=>by cases h
theorem du {R T s ss} (h:cr true R T s) (hs:aq R T ss) :
    aq R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=bd T R E = true
abbrev Lo R T k:=fv true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  d4 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aL n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aR (z:List aX):Index (Nat × List (Nat × Nat × Nat)) → Index bK
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (ck true z))
  | .node (.inr k) l r=>Index.branch k (aR z l) (aR z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem aJ (z b):Index.flatten (aR z b) = (Index.flatten b).map (ck true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aR,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 54 18446744073709551616 32 [0xaaaaaaaaaaaaaaaaaa88aa88aa88aa88a2a2a2a2a2a2a2a2a0eca0eca0eca0eca0a0a0a0a0a0a0a0a080a080a080a0808a8a8a8a8a8a8a8a8a0a8a0a8a0a8a0a88f888f888f888f888aa88aa88aa88aa888888888888888880cc80cc80cc80cc80a080a080a080a0808080808080808070707070707070705fa05fa05fa05fa05f4c5f4c5f4c5f4c5f005f005f005f004c4c4c4c4c4c4c4c3300330033003300303030303030303022f222f222f222f222aa22aa22aa22aa222222222222222220a020a020a020a00aaa0aaa0aaa0aaa0a8a0a8a0a8a0a8a0a2a0a2a0a2a0a2a0a0a0a0a0a0a0a0a00cc00cc00cc00cc00aa00aa00aa00aa00a000a000a000a0,0xffffffff00000000ffff0000ffff0000ffccffccffccffccff4cff4cff4cff4cff20ff20ff20ff20ff00ff00ff00ff00f2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0f000f000f000f000eeeeeeeeeeeeeeeeecececececececececa0eca0eca0eca0eac0eac0eac0eac0dfccdfccdfccdfccdf4cdf4cdf4cdf4cdf00df00df00df00cccccccccccccccccc4ccc4ccc4ccc4ccc00cc00cc00cc00c0f0c0f0c0f0c0f0c0c0c0c0c0c0c0c0]
def eg:=0x7e7e7e7e7e7e7e7e
def fY:List Nat:=[0,1,2]
def h6:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem gn:Bp eg fY h6:=by decide +kernel
def g1:List aX:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem go:aq fY eg g1 :=
  fi
def hY:=(BC [])
def iT:=aR g1 hY
def h8:Tabs:=((Index.flatten hY).map (ck true g1),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h9:bC true fY eg h8 :=
  ci (bL go (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem eY:Cf fY eg h6 h8 0 6 2 iT:=aY gn h9 (aJ _ _) (by decide +kernel)
def jl:cC:=K 19 0x764c4 128 585 [0xfc65e641ab2ad9724]
def gp:=F Wd 54 (Y jl 70 64 [0xace6266d5])
def iU:=(B gp)
def gq:=F Wd 54 (Y jl 70 64 [0x1b4e63a98e3])
def iV:=(B gq)
def ia:=F Wd 54 ((U 64 85 [0x2e91f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem h7:Lo fY eg 5:=by
  have f2:=S eY (nx:=B []) (nl:=0) (Z eg 1) rfl rfl
  have q2:L eg 2 gp:=(f2 gp (U 2 512 []) (by decide +kernel))
  have e2:3 = gp.length:=by decide +kernel
  have f3:=S eY (nx:=iU) q2 e2 rfl
  have q3:L eg 3 gq:=(f3 gq (U 16 128 [0xa5]) (by decide +kernel))
  have e3:3 = gq.length:=by decide +kernel
  have f4:=S eY (nx:=iV) q3 e3 rfl
  have q4:L eg 4 ia:=(f4 ia (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact bq gn q4 (by decide +kernel)
def eZ:=0xe8e8e8e8e8e8e8e8
def fZ:List Nat:=[0,1,2]
def ic:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem gr:Bp eZ fZ ic:=by decide +kernel
def g2:List aX:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gt:aq fZ eZ g2 :=
  fi
def ib:=(BC [])
def iW:=aR g2 ib
def ig:Tabs:=((Index.flatten ib).map (ck true g2),[],[],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ii:bC true fZ eZ ig :=
  ci (bL gt (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g3:Cf fZ eZ ic ig 0 4 4 iW:=aY gr ii (aJ _ _) (by decide +kernel)
def ij:=F Wd 54 ((U 64 85 [0x2e91f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ie:Lo fZ eZ 4:=by
  have f3:=S g3 (nx:=B []) (nl:=0) (Z eZ 2) rfl rfl
  have q3:L eZ 3 ij:=(f3 ij (U 2 512 []) (by decide +kernel))
  exact bq gr q3 (by decide +kernel)
def eh:=0x6e6e6e6e6e6e6e6e
def f0:List Nat:=[0,1,2]
def il:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem g4:Bp eh f0 il:=by decide +kernel
def g5:List aX:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gu:aq f0 eh g5 :=
  fi
def ik:=(BC [])
def iY:=aR g5 ik
def im:Tabs:=((Index.flatten ik).map (ck true g5),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem io:bC true f0 eh im :=
  ci (bL gu (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem e7:Cf f0 eh il im 0 5 3 iY:=aY g4 io (aJ _ _) (by decide +kernel)
def jn:cC:=K 15 0x7914 128 585 [0x5c74d83487e336]
def gw:=F Wd 54 ((U 64 85 [0x91d]).take 2)
def iZ:=(B gw)
def gx:=F Wd 54 (Y jn 70 64 [0xb5863])
def i0:=(B gx)
def ip:=F Wd 54 ((U 64 85 [0x2e91f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:Lo f0 eh 4:=by
  have f1:=S e7 (nx:=B []) (nl:=0) (Z eh 0) rfl rfl
  have q1:L eh 1 gw:=(f1 gw (U 2 512 []) (by decide +kernel))
  have e1:1 = gw.length:=by decide +kernel
  have f2:=S e7 (nx:=iZ) q1 e1 rfl
  have q2:L eh 2 gx:=(f2 gx (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gx.length:=by decide +kernel
  have f3:=S e7 (nx:=i0) q2 e2 rfl
  have q3:L eh 3 ip:=(f3 ip (U 4 256 [0xb1]) (by decide +kernel))
  exact bq g4 q3 (by decide +kernel)
def ei:=0x7a7a7a7a7a7a7a7a
def ga:List Nat:=[0,1,2]
def ir:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,0,4)]
theorem g6:Bp ei ga ir:=by decide +kernel
def g7:List aX:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gy:aq ga ei g7 :=
  fi
def iq:=(BC [])
def i4:=aR g7 iq
def it:Tabs:=((Index.flatten iq).map (ck true g7),[],[[],[1,0,1]],[1,3,4,5,6],[0,2,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:bC true ga ei it :=
  ci (bL gy (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem e8:Cf ga ei ir it 0 5 3 i4:=aY g6 iu (aJ _ _) (by decide +kernel)
def jo:cC:=K 15 0x7914 128 585 [0x4864a885c7e336]
def gz:=F Wd 54 ((U 64 85 [0xb99]).take 2)
def i5:=(B gz)
def gA:=F Wd 54 (Y jo 70 64 [0xb5863])
def i6:=(B gA)
def iv:=F Wd 54 ((U 64 85 [0x2e91f]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i3:Lo ga ei 4:=by
  have f1:=S e8 (nx:=B []) (nl:=0) (Z ei 0) rfl rfl
  have q1:L ei 1 gz:=(f1 gz (U 2 512 []) (by decide +kernel))
  have e1:1 = gz.length:=by decide +kernel
  have f2:=S e8 (nx:=i5) q1 e1 rfl
  have q2:L ei 2 gA:=(f2 gA (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gA.length:=by decide +kernel
  have f3:=S e8 (nx:=i6) q2 e2 rfl
  have q3:L ei 3 iv:=(f3 iv (U 4 256 [0xb1]) (by decide +kernel))
  exact bq g6 q3 (by decide +kernel)
def df:=0x7ae87ae87ae87ae8
def fH:List Nat:=[0,1,2,3]
def ix:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem g8:Bp df fH ix:=by decide +kernel
def iB:List aX:=[(0xaaaa,5,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,5,[0,1,3],false),(0xff,4,[0,1,2],false),(0xff00,4,[0,1,2],false)]
def g9:List aX:=iB
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:aq fH df g9 :=
  (show aq fH df iB from du (dp (m:=0x6421) gn h7 (by decide +kernel)) (du (dp (m:=0x6402) gr ie (by decide +kernel)) (du (dp (m:=0x6412) g4 iX (by decide +kernel)) (du (dp (m:=0x6142) gn h7 (by decide +kernel)) (du (dp (m:=0x642) gr ie (by decide +kernel)) (du (dp (m:=0x1642) g6 i3 (by decide +kernel)) (fi)))))))
def iw:=(IC 16 (BC (JC 32 16 0x20cc118470a305102861420a08500246122090848020)) (IC 16 (BC (JC 64 16 0x624609a48c2406484802226519169220912920a50914165111a109962476a0)) (BC (JC 32 14 0x11b2cc84245ca222e9151348994041133218985184ca8426147120a009a88c4c48e2))))
def i8:=aR g9 iw
def iy:Tabs:=((Index.flatten iw).map (ck true g9),[],[[],[2,1,2],[1,0,1],[1,0,2,1]],[3,5,6,7,9,11,12,13,14],[0,1,2,4,8,10,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:bC true fH df iy :=
  ci (bL gB (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem dg:Cf fH df ix iy 46 9 7 i8:=aY g8 iz (aJ _ _) (by decide +kernel)
def iS:cC:=K 105 0x1cf472919f9327264f264c9e468 128 585 [0x2e3edd619660808074e51156091b3262b54a84e992a34280e1a2e58a13203860b141422a3c609111e3449b0c1e338]
def jm:cC:=K 93 0x1dd322f91664a72f93271390 64 682 [0xd16dae88923ce0299d944758a0ac9a590620940c4e385e75c6da61756a81f50b0c112e]
def gC:=F Wd 54 ((U 64 85 [0x2e99fdb3446]).take 7)
def i9:=(B gC)
def gD:=F Wd 54 (Y iS 70 64 [0xb7b88be6e8bcadc2e38ec26f741378be9de305d71d5])
def jc:=(B gD)
def gE:=F Wd 54 (Y iS 70 64 [0x16f95fa7e48847e7988fce223f34c47de01beeb151ed0188fcfd11f918447e6e11f9aa26f6611f9d04df9fa7e17047e7288fcc511ecef55f363f4fc75aaf9da55,0x9e7803f73347e658bf255f3e01fd80])
def jd:=(B gE)
def gF:=F Wd 54 (Y iS 70 64 [0x5be568fcd2269e2a7e4c03f4ad08fccea3f38c4d3c07ddcc547e68088fcd1611f99847e7823f34755eee01fab1fbf334f4fcf51aa3f3455])
def je:=(B gF)
def gG:=F Wd 54 (Y iS 70 64 [0xb4fde9fa568fcd08fcc547e7d51f9b5])
def jf:=(B gG)
def iA:=F Wd 54 ((U 64 85 [0xc2e91f]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:Lo fH df 8:=by
  have f2:=S dg (nx:=B []) (nl:=0) (Z df 1) rfl rfl
  have q2:L df 2 gC:=(f2 gC (U 2 512 []) (by decide +kernel))
  have e2:2 = gC.length:=by decide +kernel
  have f3:=S dg (nx:=i9) q2 e2 rfl
  have q3:L df 3 gD:=(f3 gD (U 64 85 [0xbefbeebaf]) (by decide +kernel))
  have e3:8 = gD.length:=by decide +kernel
  have f4:=S dg (nx:=jc) q3 e3 rfl
  have q4:L df 4 gE:=(f4 gE (U 128 73 [0x910196c34f1f744d1331cc468c18d400061206a04c94e3c666519a3201116445a2b14e358a13ec06b05e4561622b9d34]) (by decide +kernel))
  have e4:28 = gE.length:=by decide +kernel
  have f5:=S dg (nx:=jd) q4 e4 rfl
  have q5:L df 5 gF:=(f5 gF (Y jm 46 256 [0x7bfc6a03c0cb04d006d6206dc9e67c1e67a8fab9d1cf93d4d36b33498b8b881e19751ff4ee730298d36c295fc3d4f74d3497960c63e74a81e497140a20c21c81,0x9b41dc70f1cc270c36f70e331d9630d84fb267c748f4b631387bffe24f1e7a73342f5440ddd90e45ce80964151251d6046127f373bf7ddfeed85e066363bb59,0xf566acd5fcab431e4dcef3fd4906ec5462841c6b31ad433209618d89b3d086542227219a095c7d2688ce8433beae7cd849398865e0410b30baab82b48aa48542,0x7e4fe4cff6f3a9297]) (by decide +kernel))
  have e5:19 = gF.length:=by decide +kernel
  have f6:=S dg (nx:=je) q5 e5 rfl
  have q6:L df 6 gG:=(f6 gG (Y jm 46 128 [0xff6dbedbab7ddffffe93dbb7fb34cf336d966330cecfe7ff33b5b6b7fffe69eb359fe5d54b647303aaab9792e5b12db6f5b6db6db6f429a5b4baaf47475eaf5,0xebede1dfefdeda9ef7fb33346198f87833335b6dad6db6db7a494b8aa074a2dbdb070437a76e56a2eb82dc1ff727face2c5ff6db6db6fb6deffd7ff69d85b0b,0x1ffb1b3363794337546f91c66667fc03bf33366ef9ec4cec5f871aa8cc3a26e2f8899c5c9f5f6befff8077ff5ebe7fdb3b6b6d7ffffbeefbb]) (by decide +kernel))
  have e6:6 = gG.length:=by decide +kernel
  have f7:=S dg (nx:=jf) q6 e6 rfl
  have q7:L df 7 iA:=(f7 iA (U 128 73 [0x18e86426abd9b2803063c00b8036003003100d0030]) (by decide +kernel))
  exact bq g8 q7 (by decide +kernel)
def eF:=0x77aa7ea877aa7ea8
def fI:List Nat:=[0,1,2,3,4]
def iD:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
theorem hA:Bp eF fI iD:=by decide +kernel
def iH:List aX:=[(0xf0f0f0f,8,[0,1,3,4],false)]
def hD:List aX:=iH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gH:aq fI eF hD :=
  (show aq fI eF iH from du (dp (m:=0x86042) g8 i7 (by decide +kernel)) (fi))
def iC:=(IC 16 (BC (JC 16 16 0x4416316216116014314214114012312212112016616510)) (BC (JC 16 9 0x6b16a1691681671641471461451)))
def jh:=aR hD iC
def iE:Tabs:=((Index.flatten iC).map (ck true hD),[],[],[3,5,7,9,10,11,12,13,14,17,19,21,23,24,26,30],[0,1,2,4,6,8,15,16,18,20,22,27,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iF:bC true fI eF iE :=
  ci (bL gH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hF:Cf fI eF iD iE 25 16 13 jh:=aY hA iF (aJ _ _) (by decide +kernel)
def jp:cC:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def iG:=F Wd 54 ((U 64 85 [0x34c2e91f]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jg:Lo fI eF 9:=by
  have f8:=S hF (nx:=B []) (nl:=0) (Z eF 7) rfl rfl
  have q8:L eF 8 iG:=(f8 iG (Y jp 25 32 [0x394c42000fdadad5fbcfdd709c7edbacbcd308c3f5d]) (by decide +kernel))
  exact bq hA q8 (by decide +kernel)
def ej:=0x4e4e88884efa88a0
def fJ:List Nat:=[0,1,2,3,4,5]
def iJ:List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11),(4,1,17),(5,3,35)]
theorem hG:Bp ej fJ iJ:=by decide +kernel
def iN:List aX:=[(0xcccccccccccccccc,9,[0,2,3,4,5],false)]
def hH:List aX:=iN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gI:aq fJ ej hH :=
  (show aq fJ ej iN from du (dp (m:=0xa86412) hA jg (by decide +kernel)) (fi))
def iI:=(IC 16 (BC (JC 16 16 0x6014314214114012312212112018b18a18718618510891)) (IC 16 (BC (JC 16 16 0x841671661651641471461451441831821811801631621611)) (BC (JC 16 9 0x8f18e18d18c18816b16a1691681))))
def jj:=aR hH iI
def iK:Tabs:=((Index.flatten iI).map (ck true hH),[],[],[5,11,15,17,20,25,26,30,35,39,47,49,50,54,57,62],[1,3,4,6,9,10,13,14,16,18,24,28,29,31,55,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:bC true fJ ej iK :=
  ci (bL gI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hJ:Cf fJ ej iJ iK 41 16 16 jj:=aY hG iL (aJ _ _) (by decide +kernel)
def jq:cC:=K 83 0x6f1939327c99393279318 64 682 [0x43a42a279a59238a181f79d71b69961759551349140f38d30b289207185100]
def iM:=F Wd 54 ((U 64 85 [0xd74c2e91f]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:Lo fJ ej 10:=by
  have f9:=S hJ (nx:=B []) (nl:=0) (Z ej 8) rfl rfl
  have q9:L ej 9 iM:=(f9 iM (Y jq 41 64 [0x3aab28a426300001cb34938a11efad6b51841f9eb8ed96ffffffffffff986e9aa8ac92882f1cb0cd14ff]) (by decide +kernel))
  exact bq hG q9 (by decide +kernel)

def raw:Nat:=5642597502163781792
def wit:Circuit:=⟨[⟨.or,[5,3]⟩,⟨.and,[4,0]⟩,⟨.or,[4,0]⟩,⟨.and,[6,2]⟩,⟨.not,[7]⟩,⟨.and,[6,1]⟩,⟨.or,[7,2]⟩,⟨.and,[11,10]⟩,⟨.not,[9]⟩,⟨.and,[14,12]⟩,⟨.or,[15,13]⟩,⟨.and,[16,8]⟩],17⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (gX raw) 12 :=
  ⟨wit,legal,by decide,eO legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (gX raw) t):12 ≤ t:=by
  by_contra! hlt
  exact dj (T:=raw) (Tp:=ej) (V:=12) (p0:=5) (p1:=13) (p2:=15) (p3:=31)
    (by decide +kernel) (by decide +kernel) hG ji h hlt
end PEqualNP.Outside.V_meta_129016__k12

theorem PEqualNP.Outside.V_meta_129016__k12 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642597502163781792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5642597502163781792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129016__k12.upper, PEqualNP.Outside.V_meta_129016__k12.lower⟩
