import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128947__k11
open PEqualNP.CircuitLowerBounds
abbrev az:=BitVec 64
abbrev aJ:=Fin 64
def zero:az:=0
def c7:az:=BitVec.allOnes 64
def eQ (a:az):az := ~~~a
def bo (d:Nat) (a b:az):az :=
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
theorem ex {u d} (h:aA u d) (a b:az):bo d a b = bo (dc d) b a:=by
  rcases aB h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bo,dc,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem fA {u d} (h:aA u d):aA u (dc d) ∧ dc (dc d) = d:=by
  rcases aB h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (an:az):Nat → Finset az → Prop
  | 0,S=>S = {an} ∧ ay an
  | k + 1,S => ∃ (U:Finset az) (a b:az) (d:Nat),aA u d ∧ S = insert a (insert b U) ∧
      ay a ∧ ay b ∧ a ≠ b ∧
      bo d a b ∉ insert a (insert b U) ∧ Live u an k (insert (bo d a b) U)
theorem Live.stop {u} {an:az} (hp:ay an):Live u an 0 {an}:=⟨rfl,hp⟩
theorem Live.binary {u} {an:az} {k:Nat} {U:Finset az} {a b:az} {d:Nat} (hd:aA u d)
    (ha:ay a) (hb:ay b) (hab:a ≠ b)
    (hfresh:bo d a b ∉ insert a (insert b U)) (tail:Live u an k (insert (bo d a b) U)) :
    Live u an (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {an:az} {aW : ∀ (k:Nat) (S:Finset az),Live u an k S → Prop}
    (stop : ∀ (hp:ay an),aW 0 {an} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset az} {a b:az} {d:Nat} (hd:aA u d)
      (ha:ay a) (hb:ay b) (hab:a ≠ b)
      (hfresh:bo d a b ∉ insert a (insert b U)) (tail:Live u an k (insert (bo d a b) U)),
      aW k (insert (bo d a b) U) tail →
      aW (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset az} (h:Live u an k S):aW k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dk {u an k S} (h:Live u an k S) : ∀ a ∈ S,ay a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma fF {u an k S} (h:Live u an k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bo d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aJ) (a:az):Bool:=a.getLsbD i.val
private lemma aQ (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bf (i):bit i c7 = true:=by simp only [bit,c7,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma ci (i) (a:az):bit i (eQ a) = !(bit i a):=by simp only [bit,eQ,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bQ (i d) (a b:az):bit i (bo d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bo
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aO {a b:az} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cl (u:Bool) (a:az):az:=if u && bit 0 a then eQ a else a
theorem fK (a:az):cl false a = a:=rfl
theorem gH (a:az):bit 0 (cl true a) = false:=by
  cases h:bit 0 a <;> simp only [cl,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,ci,Bool.not_true]
theorem fa {u} {a:az} (h:bit 0 a = false):cl u a = a:=by simp only [cl,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem gc (a:az):eQ (eQ a) = a:=by simp only [eQ,BitVec.not_not]
theorem fq (a:az):cl true (eQ a) = cl true a:=by
  cases h:bit 0 a <;> simp only [cl,ci,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,gc]
theorem fc {a:az} (h:ay (eQ a)):ay a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem fd {u} {a:az} (h:ay (cl u a)):ay a:=by
  unfold cl at h
  split at h
  · exact fc h
  · exact h
def bN (d:Bool) (a b:az):=if d then a ||| b else a &&& b
theorem bK (i) (d:Bool) (a b:az):bit i (bN d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bN,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bN,bit,ite_true,BitVec.getLsbD_or]]
theorem fL (d:Bool) (a b:az) :
    ∃ e,e < 4 ∧ cl true (bN d a b) = bo e (cl true a) (cl true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aO
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cl,bK,ha,hb,bQ,ci,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List az) (g:Gate):az :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bN false) c7
  | .or=>xs.foldr (bN true) zero
  | .not=>eQ (xs.headD zero)
  | _=>zero
def bH:List Gate → List az → List az
  | [],w=>w
  | g :: gs,w=>bH gs (w ++ [gv w g])
def aI (w:List az) (v:az):Prop:=v ∈ w ∨ ¬ay v
def cD (u:Bool) (w:List az) (v:az):Prop:=aI w (cl u v)
private lemma ey (a:az) :
    bo 0 a c7 = a ∧ bo 1 a zero = a ∧
    bo 0 a zero = zero ∧ bo 1 a c7 = c7 ∧
    bo 0 a a = a ∧ bo 1 a a = a ∧ bo 2 a a = zero ∧ bo 3 a a = zero ∧ bo 2 a zero = a ∧
    bo 3 zero a = a ∧ bo 2 zero a = zero ∧ bo 3 a zero = zero ∧ bo 0 zero a = zero ∧ bo 1 zero a = a ∧
    bo 0 c7 a = a ∧ bo 1 c7 a = c7:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aO <;> intro i <;>
    simp only [bQ,aQ,bf,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma gb:eQ zero = c7 ∧ eQ c7 = zero:=by decide
private lemma cI {w:List az} {a:az} (h:aI w a) :
    a = zero ∨ a = c7 ∨ a ∈ w ∧ ay a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = c7
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cB (u:Bool) (w:List az) (z:az):Prop :=
  ∃ d a b,aA u d ∧ a ∈ w ∧ b ∈ w ∧ ay a ∧ ay b ∧ a ≠ b ∧ z = bo d a b
private lemma fj {u w a b} (d:Nat) (hd:aA u d) (ha:aI w a) (hb:aI w b)
    (no:u = true → a ≠ c7 ∧ b ≠ c7) :
    aI w (bo d a b) ∨ cB u w (bo d a b):=by
  have rz:aI w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aI w c7:=Or.inr (fun h=>h.2 rfl)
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
theorem dm (a:az):cl true a ≠ c7:=by
  intro h
  have:=gH a
  rw [h,bf] at this
  exact Bool.noConfusion this
theorem dX {u w a b} (d:Bool) (ha:cD u w a) (hb:cD u w b) :
    cD u w (bN d a b) ∨ cB u w (cl u (bN d a b)):=by
  cases u
  · have e:bN d a b = bo (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=fj (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cD
    simp only [fK] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=fL d a b
    unfold cD
    rw [eq]
    exact fj e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dm a,dm b⟩)
theorem bO {u w} {v:az} (h:v = zero ∨ v = c7):cD u w v:=by
  refine Or.inr fun hp => ?_
  have:=fd hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cT {u} (w:List az) (i:Nat):cD u (w.map (cl u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bO (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem gf {w a} (h:cD true w a):cD true w (eQ a):=by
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
      apply aO
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bK,bf,Bool.and_true];simp only [ite_true,bK,aQ,Bool.or_false]]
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
          exact dX d (cT w i) (cT w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bO (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,gb]))
    | cons i l=>exact gf (cT w i)
private lemma dY {u an} {w:List az} {z:az} {k S c} (h:Live u an k S)
    (hz:aI w z ∨ (c = 1 ∧ cB u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u an k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dk h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bo d a b)
        have ht:Live u an k (insert (bo d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bo d a b ∉ insert a (insert b U):=by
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
private lemma gj {u an} (gs:List Gate) (w:List az)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aK g = false)
    (hp:ay an) (hout:an ∈ (bH gs w).map (cl u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aK g) ∧ Live u an k S ∧ ∀ a ∈ S,a ∈ w.map (cl u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{an},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=fW u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aI (w.map (cl u)) (cl u (gv w g)) ∨
        ((if aK g then 0 else 1) = 1 ∧ cB u (w.map (cl u)) (cl u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=dY ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aK g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma fR (i) (w:List az) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (aQ _).symm
  | some a=>rfl
private lemma gL (i) (g:Gate) (w:List az)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,fR]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bf _
    | cons a l ih =>
      change bit i (bN false _ _) = (_ && _)
      rw [bK];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact aQ _
    | cons a l ih =>
      change bit i (bN true _ _) = (_ || _)
      rw [bK];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (eQ zero) = !false
      rw [ci,aQ]
    | cons a l=>exact ci _ _
private lemma d9 (gs:List Gate) (i) (w:List az)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bH gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bH gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,gL i g w (hg g (List.mem_cons_self ..))]
abbrev ai (R:Type):=R → Bool
def ew {R} (a:ai R):ai R:=fun r => !(a r)
def au {R} (isOr:Bool) (a b:ai R):ai R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def db {R} (d:Nat) (a b:ai R):ai R :=
  if d = 0 then au false a b else if d = 1 then au true a b else
    if d = 2 then au false a (ew b) else au false (ew a) b
def ad {R} (a:ai R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bG {R} (a:ai R):Nat:=by
  classical exact if ad a then 1 else 0
noncomputable def du {R} (xs:List (ai R)):Nat:=(xs.map bG).sum
def A {R} (u:Bool) (gK:List (ai R)) (v:ai R):Prop :=
  v ∈ gK ∨ ad v ∨ (u = true ∧ ew v ∈ gK)
def dL {R} (u:Bool) (gK xs:List (ai R)) := ∀ a ∈ xs,A u gK a
def Reach {R} (u:Bool) (X:List (ai R)):Nat → List (ai R) → Prop
  | 0,b=>b = X
  | p + 1,c => ∃ (op:Bool) (H:List (ai R)) (a b:ai R),Reach u X p H ∧ A u H a ∧
      A u H b ∧ c = au op a b :: H
theorem Reach.start {R u} {X:List (ai R)}:Reach u X 0 X:=rfl
theorem Reach.two {R u} {X:List (ai R)} {p H a b} (op:Bool) (h:Reach u X p H)
    (ha:A u H a) (hb:A u H b):Reach u X (p + 1) (au op a b :: H) :=
  ⟨op,H,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {X:List (ai R)} {aW : ∀ p H,Reach u X p H → Prop}
    (start:aW 0 X Reach.start)
    (two : ∀ {p H a b} (op:Bool) (h:Reach u X p H) (ha:A u H a)
      (hb:A u H b),aW p H h →
      aW (p + 1) (au op a b :: H) (Reach.two op h ha hb))
    {p H} (h:Reach u X p H):aW p H h:=by
  induction p generalizing H with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,H,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aw {α:Type} (jr:Bool) (x:α) (xs:List α):=if jr then x :: xs else xs
def Run {R} (u:Bool) (bj:ai R):Nat → List (ai R) → Prop
  | 0,zs=>List.Perm [bj] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:ai R) (ab:List (ai R)),aA u op ∧ (a :: b :: ab).Perm zs ∧
      Run u bj s (db op a b :: aw ka a (aw kb b ab))
theorem Run.stop {R u} {bj:ai R}:Run u bj 0 [bj]:=List.Perm.refl _
theorem Run.perm {R u} {bj:ai R} {s:Nat} {xs zs:List (ai R)} (p:xs.Perm zs)
    (h:Run u bj s xs):Run u bj s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,ab,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,ab,hd,q.trans p,h⟩
theorem Run.two {R u} {bj:ai R} {s:Nat} {a b:ai R} {ab:List (ai R)} (op:Nat) (hd:aA u op) (ka kb:Bool)
    (h:Run u bj s (db op a b :: aw ka a (aw kb b ab))):Run u bj (s + 1) (a :: b :: ab) :=
  ⟨op,ka,kb,a,b,ab,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bj:ai R} {aW : ∀ s ws,Run u bj s ws → Prop}
    (stop:aW 0 [bj] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bj s xs),aW s xs h → aW s zs (Run.perm p h))
    (two : ∀ {s a b ab} (op:Nat) (hd:aA u op) (ka kb:Bool) (h:Run u bj s (db op a b :: aw ka a (aw kb b ab))),
      aW s _ h → aW (s + 1) (a :: b :: ab) (Run.two op hd ka kb h))
    {s ws} (h:Run u bj s ws):aW s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,ab,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem ce {R} (a:ai R) (xs):du (a :: xs) = bG a + du xs:=by simp only [du,List.map_cons,List.sum_cons]
theorem dV {R} (a:ai R) (xs) (k:Bool):du xs ≤ du (aw k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bI {R} {a:ai R} (h:ad a):ad (ew a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem cc {R} (a:ai R):ew (ew a) = a:=by funext r;simp only [ew,Bool.not_not]
theorem ez {R} (a:ai R):bG (ew a) = bG a:=by
  have:ad (ew a) ↔ ad a:=⟨fun h=>cc a ▸ bI h,bI⟩
  by_cases h:ad a
  · simp only [bG,h,this.mpr h,ite_true]
  · simp only [bG,h,show ¬ad (ew a) from fun x=>h (this.mp x),ite_false]
theorem bn {R u} {H:List (ai R)} {a} (hu:u = true) (h:A u H a):A u H (ew a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(cc a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bI h))
  · exact Or.inl h
theorem dP {R} {a b:ai R} (op) (h:ad a) (g:ad b):ad (au op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem dQ {R u} (op) {a b:ai R} {H}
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
theorem bd {R u} {H v} (w:ai R) (h:A u H v):A u (w :: H) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem eS {R u} (X:List (ai R)) {p H a b} (op) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q ah,Reach u X q ah ∧ A u ah (au op a b) ∧
      (∀ v,A u H v → A u ah v) ∧ q + bG a + bG b ≤ p + 1 + bG (au op a b):=by
  classical
  by_cases c:ad a ∨ ad b
  · refine ⟨p,H,hp,dQ op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ad a <;> by_cases cb:ad b
    · simp only [bG,ca,cb,dP op ca cb,ite_true];omega
    · simp only [bG,ca,cb,ite_true,ite_false];omega
    · simp only [bG,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ad a:=fun h=>c (Or.inl h)
    have cb : ¬ad b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bd _ h,?_⟩
    simp only [bG,ca,cb,ite_false];omega
theorem dA {R u} {H:List (ai R)} {d a b} (hd:aA u d) (ha:A u H a) (hb:A u H b) :
    ∃ op x y,db d a b = au op x y ∧ A u H x ∧ A u H y ∧ bG x = bG a ∧ bG y = bG b:=by
  rcases aB hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,ew b,rfl,ha,bn hu hb,rfl,ez b⟩
  · exact ⟨false,ew a,b,rfl,bn hu ha,hb,ez a,rfl⟩
theorem eA {R u} (X:List (ai R)) {p H a b} (d) (hd:aA u d) (hp:Reach u X p H)
    (ha:A u H a) (hb:A u H b) :
    ∃ q ah,Reach u X q ah ∧ A u ah (db d a b) ∧
      (∀ v,A u H v → A u ah v) ∧ q + bG a + bG b ≤ p + 1 + bG (db d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=dA hd ha hb
  rw [e,← cx,← cy]
  exact eS X op hp hx hy
theorem cW {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aw k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem di {R u} {bj:ai R} (nc : ¬ad bj) {s ws}
    (h:Run u bj s ws) (X:List (ai R)) {p H}
    (hp:Reach u X p H) (hs:dL u H ws) :
    ∃ q ah,Reach u X q ah ∧ A u ah bj ∧ q + du ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p H with
  | stop=>exact ⟨p,H,hp,hs _ (List.mem_cons_self ..),by simp only [du,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bG,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have fX:dL u H _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp fX
    exact ⟨q,W,hW,hv,by simpa only [du,← (eq.map bG).sum_eq] using hl⟩
  | @two s a b ab op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=eA X op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:dL u T (db op a b :: aw ka a (aw kb b ab)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases cW hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (cW hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have ds:=dV a (aw kb b ab) ka
    have hlen' := dV b ab kb
    rw [ce] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [ce,ce]
    omega
def O (a:az):ai aJ:=fun r=>bit r a
def bF (f:ai aJ):az:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem aZ (f:ai aJ) (r:aJ):bit r (bF f) = f r:=by
  simp only [bit,bF,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem bZ (v:az):bF (O v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact aZ (O v) ⟨j,hj⟩
theorem dR (f:ai aJ):O (bF f) = f:=by funext r;exact aZ f r
theorem gI (a:az):O (eQ a) = ew (O a):=by funext r;exact ci _ _
theorem fr (d:Nat) (a b:az):O (bo d a b) = db d (O a) (O b):=by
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
    have hf:bo d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bo d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bo d a b :: aw ka a (aw kb b ab)).map O) at progress
    rw [List.map_cons,eE,eE,fr] at progress
    have perm:(a :: b :: ab).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem fN (f:ai aJ):bF (ew f) = eQ (bF f):=by
  rw [← bZ (eQ (bF f)),gI,dR]
theorem eM (d:Bool) (f g:ai aJ):bF (au d f g) = bN d (bF f) (bF g):=by
  apply aO;intro r;rw [aZ,bK,aZ,aZ];cases d <;> rfl
theorem bV {u} {H:List (ai aJ)} {a} (h:A u H a) :
    cD u ((H.map bF).map (cl u)) (bF a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bO
    cases b
    · exact Or.inl (aO fun i=>(aZ _ i).trans (aQ i).symm)
    · exact Or.inr (aO fun i=>(aZ _ i).trans (bf i).symm)
  · have:=fN a
    refine Or.inl ?_
    rw [← fq,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem dJ {u} {X:List (ai aJ)} {p H}
    (h:Reach u X p H) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (H.map bF).map (cl u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (X.map bF).map (cl u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p H a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,eM] at sub
    have rep:=dX d (bV ha) (bV hb)
    obtain ⟨k',S',hk,run',sub'⟩:=dY (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aM (a:az):Bool := !(bit 0 a)
theorem fp {u} {w:List az} (h:w.all aM = true):w.map (cl u) = w:=by
  have e:w.map (cl u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact fa (by have hw:=List.all_eq_true.mp h a ha;simp only [aM,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem fe {u} {X:List az} {p H T} (hp:ay T) (nT:aM T = true) (nR:X.all aM = true)
    (h:Reach u (X.map O) p H) (hit:A u H (O T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ X:=by
  have hm:=bV hit
  rw [bZ] at hm
  unfold cD at hm
  rw [fa (by simp only [aM,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=dJ h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(X.map O).map bF = X:=by simp only [List.map_map,Function.comp_def,bZ,List.map_id']
  rw [e,fp nR] at hs
  exact hs
theorem bE {u T k S} (h:Live u T k S) {r s:aJ}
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
    (sub : ∀ v ∈ S,v ∈ X) (r s:aJ) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ X,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=bE h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem cF {u T k S} (h:Live u T k S) (none:u = false) {r s:aJ}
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
def gS (u:Bool) (X:List az) (T:az) (L:Nat):Prop :=
  ∀ p H,Reach u (X.map O) p H → A u H (O T) → L ≤ p
def ac (u:Bool) (T:az) (cap:Nat) (S:Finset az):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def c8 (T:az) (X:List az) (a:az):Prop :=
  ∃ r s:aJ,bit r T ≠ bit s T ∧ ∀ v ∈ X,v ≠ a → bit r v = bit s v
theorem dd {u X T L} (hp:ay T) (nT:aM T = true) (nR:X.all aM = true)
    (essential : ∀ a ∈ X,c8 T X a)
    (noRun:ac u T L X.toFinset):gS u X T (L + 1):=by
  intro p H h ha
  obtain ⟨k,S,hk,run,hs⟩:=fe hp nT nR h ha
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
    · exact Or.inl (aO fun i=>(congrFun h i).trans (aQ i).symm)
    · exact Or.inr (aO fun i=>(congrFun h i).trans (bf i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):az:=BitVec.ofNat 64 a
def bq:Nat:=18446744073709551615
def ep (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem fi (w p:Nat):ep w p = w.testBit p:=by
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
theorem aj (r:aJ) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W;rw [BitVec.getLsbD_ofNat];simp only [r.isLt,decide_true,Bool.true_and]
theorem ao (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem bt (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cq (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem gG {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem bU (w p:Nat):es w (Nat.pow 2 p) = w.testBit p:=by
  unfold es
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [ao,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi;rw [hw];rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz];rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [ao,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [gG hnz];rfl
theorem fP (o a b:Nat):W (nb o a b) = bo o (W a) (W b):=by
  apply aO;intro r;rw [bQ,aj,aj,aj]
  by_cases h0:o = 0
  · subst h0;exact ao a b _
  by_cases h1:o = 1
  · subst h1;exact bt a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cq,ao];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [gG h0,gG h1,gG h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cq,ao];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem fS (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aA u e ∧ ∀ a b,bo o a b = bo e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bo,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem gW:W bq = c7:=by
  apply aO;intro r;rw [aj,bf];revert r;decide +kernel
theorem gT {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def aX (R:List Nat):List az:=R.map fun i=>W (xN i)
def fv (u:Bool) (R:List Nat) (T L:Nat):Prop:=gS u (aX R) (W T) L
def be (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (aX R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev hS (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aM (W T) = true ∧ (aX R).Nodup ∧ (aX R).all aM = true ∧
  (∀ a ∈ aX R,c8 (W T) (aX R) a) ∧ ay (W T)
theorem bJ {T R E} (h:be T R E = true):hS T R:=by
  simp only [be,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ aX R,c8 (W T) (aX R) a:=by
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
      · intro hh;rw [hh,aQ,aQ] at hd;exact hd rfl
      · intro hh;rw [hh,bf,bf] at hd;exact hd rfl
theorem hY {u T R E K} (hB:be T R E = true) (h:ac u (W T) K (aX R).toFinset) :
    fv u R T (K + 1):=by
  have b:=bJ hB
  exact dd b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem d2 : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def aR (ws:List az) (a b:az) (d:Nat) (ka kb:Bool):List az :=
  bo d a b :: aw ka a (aw kb b ((ws.erase a).erase b))
theorem dT {l:List az} (h:l.Nodup) (a:az):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem fy {u} {T:az} {cap:Nat} {ws:List az} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aA u d → ∀ ka kb,a ≠ b → bo d a b ∉ ws →
      ay (bo d a b) → (aR ws a b d ka kb).length ≤ cap →
      ac u T (cap - 1) (aR ws a b d ka kb).toFinset) :
    ac u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bo d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dk tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let ab:=(ws.erase a).erase b
    have er:ab.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show ab = (ws.erase a).erase b by rfl,dT (hn.erase _) b,dT hn a]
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
    have nd:(aR ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cv ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(aR ws a b d ka kb).toFinset = insert (bo d a b) U:=by
      change (bo d a b :: aw ka a (aw kb b ab)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=fF tail
    have len:(aR ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def el (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bx (ab:List Nat) (a b z:Nat) (ka kb:Bool):List az:=W z :: aw ka (W a) (aw kb (W b) (ab.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def aV (ab:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: ab else ab) else bif kb then b :: ab else ab)
theorem dC (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((aV ab a b z ka kb).map W).toFinset = (bx ab a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [aV,bx,aw,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem eW (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    (aV ab a b z ka kb).length = (bx ab a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [aV,bx,aw,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem eX {ab:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ aV ab a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ ab:=by
  cases ka <;> cases kb <;> simp only [aV,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem fE {ab:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bx ab a b z ka kb).Nodup) :
    ((aV ab a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((aV ab a b z ka kb).map W).toFinset.card = (bx ab a b z ka kb).length:=by
    rw [dC,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,eW]
def iT:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>iT xs n
theorem ek : ∀ {l:List α} {n:Nat} {x:α},iT l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (ek h)
def gX:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && gX (y :: l)
theorem fQ {l:List Nat} (h:gX l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [gX,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [gX,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem fw {l:List Nat} (h:gX l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=fQ h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>gT (h2 x hx) (h2 y hy) e⟩
def c9 (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,ac u (W T) k (s.map W).toFinset
theorem eR (u T k):c9 u T k []:=fun _ h=>by cases h
private lemma bc {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ c7) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bq || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bq || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact gW))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ba {u R T E K W'} (hB:be T R E = true) (hI:c9 u T K W')
    (h:W'.contains (R.map xN) = true):fv u R T (K + 1):=by
  apply hY hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [aX,List.map_map,Function.comp_def] using this
def I {R S:Type} (rows:S → R) (a:ai R):ai S:=fun r=>a (rows r)
theorem dS {R S:Type} (rows:S → R) (k:Bool) (a:ai R) (ws) :
    (aw k a ws).map (I rows) = aw k (I rows a) (ws.map (I rows)):=by cases k <;> rfl
theorem cJ {R S:Type} (rows:S → R) (d) (a b:ai R) :
    I rows (db d a b) = db d (I rows a) (I rows b):=by unfold db;split_ifs <;> rfl
theorem em {R S:Type} {u} (rows:S → R) {bj s ws} (h:Run u bj s ws) :
    Run u (I rows bj) s (ws.map (I rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,dS,cJ] at ih ⊢;exact Run.two op hd ka kb ih
theorem dv {R S:Type} {u} (rows:S → R) {bj s ws} (h:Run u bj s ws)
    (nc : ¬ad (I rows bj)) {X:List (ai S)} {p H L}
    (hp:Reach u X p H) (hs:dL u H (ws.map (I rows)))
    (hl : ∀ q bs,Reach u X q bs → A u bs (I rows bj) → L ≤ q) :
    L + du (ws.map (I rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=di nc (em rows h) X hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev aU:=Nat × Nat × List Nat × Bool
def cr (u:Bool) (R:List Nat) (T:Nat) (s:aU):Prop :=
  (∃ (f:aJ → aJ) (X:List az),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ aX R,A u (X.map O) (I f (O a))) ∧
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
def eY (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>eY u (bif el u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def eB (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aJ → aJ) (v:Nat):ai aJ:=I f (O (W v))
def PS (u:Bool) (f:aJ → aJ) (H:List (ai aJ)) (P:List Nat):Prop := ∀ v ∈ P,A u H (RF f v)
theorem cp (f:aJ → aJ) (v:Nat) (r:aJ):RF f v r = v.testBit (f r).val:=aj _ _
theorem dx {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aj] at h;rw [cp,cp]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem en {f:aJ → aJ}:RF f 0 = fun _=>false:=by funext r;rw [cp];exact Nat.zero_testBit _
theorem gg {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem fh {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = ew (RF f m):=by
  funext r;have h:=dom r;rw [aj] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cp,cp]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem fU {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bG (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ad (RF f v):=by
      rw [← dx dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,en];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,gg dom];exact ⟨true,rfl⟩
    simp only [bG,c,↓reduceIte];exact Nat.le_refl 1
theorem hU {u} {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P v} (hP:PS u f H P)
    (h:av u d P v = true):A u H (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← dx dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,en];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,gg dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,fh dom] at e
    have e' := bn hu e;rwa [cc] at e'
theorem gd {u} {f:aJ → aJ} {X H p P} (o a b:Nat) (ho:el u o = true) (hr:Reach u X p H) (hP:PS u f H P)
    (ha:A u H (RF f a)) (hb:A u H (RF f b)) :
    ∃ ah,Reach u X (p + 1) ah ∧ PS u f ah P ∧ A u ah (RF f (nb o a b)) ∧ ∀ v,A u H v → A u ah v:=by
  obtain ⟨e,he,heq⟩:=fS u o ho
  have hn:RF f (nb o a b) = db e (RF f a) (RF f b):=by unfold RF;rw [fP,heq,fr,cJ]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=dA (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bd _ (hP v hv),?_,fun v hv=>bd _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem fk {u} {f:aJ → aJ} {H P} (hP:PS u f H P) (i:Nat):A u H (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,en⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem fG {u} {f:aJ → aJ} {X} (cs:List (Nat × Nat × Nat)) {H p P} (hr:Reach u X p H)
    (hP:PS u f H P) : ∃ ah,Reach u X (p + cs.length) ah ∧ PS u f ah (eY u P cs):=by
  induction cs generalizing H p P with
  | nil=>exact ⟨H,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ ah,Reach u X (p + 1) ah ∧ PS u f ah (bif el u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:el u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bd _ (hP v hv)⟩
      · obtain ⟨ah,h1,h2,h3,_⟩:=gd c.1 _ _ ho hr hP (fk hP c.2.1) (fk hP c.2.2)
        refine ⟨ah,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨ah,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bL:=Nat × Nat × Nat × List Nat
def cu (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cu u d m)
def cj (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cj u d P vs (Nat.add acc 1)
    else if avD u d P m then cj u d P vs acc
    else none
def dj (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def d7 (u:Bool) (k:Nat) (ab:List Nat) (a b z:Nat) (ka kb:Bool) (c:bL):Bool :=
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
theorem cL {u} {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    A u H (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact hU dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cu u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← dx dom v]
    unfold cu at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [fh dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bn hn.1 got
      rwa [cc] at out
    · exact got
theorem cM {u} {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {H P} (hP:PS u f H P) :
    ∀ (l:List Nat) (acc s0:Nat),cj u d P l acc = some s0 →
      (∀ v ∈ l,A u H (RF f v)) ∧ acc + eK d l = s0
  | [],acc,s0,h=>by
    simp only [cj,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [eK,Nat.add_zero];exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cj at h;dsimp only at h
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
theorem gP {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    eK d l ≤ du (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,ce];exact Nat.add_le_add (fU dom v) ih
theorem dU {f:aJ → aJ} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (ai aJ)) :
    dj d ka a + du l ≤ du (aw ka (RF f a) l):=by
  cases ka
  · simp only [dj,aw,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (fU dom a) _
theorem fn (f:aJ → aJ) (ab:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bx ab a b z ka kb).map O).map (I f) =
      RF f z :: aw ka (RF f a) (aw kb (RF f b) (ab.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bx,aw,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def gi (u:Bool) (_R:List Nat) (T:Nat) (c:bL):Prop :=
  ∃ (f:aJ → aJ) (X:List az) (H:List (ai aJ)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ad (I f (O (W T))) ∧ Reach u (X.map O) c.2.2.1 H ∧ PS u f H c.2.2.2 ∧
    ∀ p H,Reach u (X.map O) p H → A u H (I f (O (W T))) → c.2.1 ≤ p
theorem fx {u R T c k ab a b o ka kb} (hc:gi u R T c) (ho:el u o = true)
    (nd:(bx ab a b (nb o a b) ka kb).Nodup)
    (h:d7 u k ab a b (nb o a b) ka kb c = true) :
    ac u (W T) k (bx ab a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,X,H,dom,nc,hr,hP,lo⟩:=hc
  unfold d7 at h
  cases hr0:cj u c.1 c.2.2.2 ab 0 with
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
        (eK c.1 ab + cn c.1 (nb o a b)) + (dj c.1 ka a + dj c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dj c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dj c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (X.map O) q bank' ∧ PS u f bank' c.2.2.2 ∧ A u bank' (RF f (nb o a b)) ∧
        (∀ v,A u H v → A u bank' v) ∧
        k + q < c.2.1 + ((eK c.1 ab + cn c.1 (nb o a b)) + (dj c.1 ka a + dj c.1 kb b)):=by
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
    have supp:dL u bank' (((bx ab a b (nb o a b) ka kb).map O).map (I f)):=by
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
    have cP:=dv f (eC run _ nd rfl) nc r1 supp lo
    rw [fn,ce] at cP
    have m1:=dU dom ka a (aw kb (RF f b) (ab.map (RF f)))
    have m2:=dU dom kb b (ab.map (RF f))
    have m3:=gP dom ab
    have m4:=fU dom (nb o a b)
    omega
def cf (u:Bool) (Z:List aU) (c:Nat × List (Nat × Nat × Nat)):bL :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(eY u (eB s.1 s.2.2.1) c.2).map (cu u s.1))
theorem d8 {u d} {f:aJ → aJ} {H P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f H P):PS u f H (P.map (cu u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cu
  dsimp only
  split
  · rename_i hn
    rw [fh dom]
    simp only [Bool.and_eq_true] at hn
    exact bn hn.1 (hP x hx)
  · exact hP x hx
theorem bw {u R T} {Z:List aU} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cr u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (cf u Z),gi u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,X,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (X.map O) (eB (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [dx dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨H,b1,b2⟩:=fG q.2 (Reach.start (u:=u) (X:=X.map O)) ps
  exact ⟨f,X,H,dom,nc,by simpa only [cf,Nat.zero_add] using b1,
    by simpa only [cf] using d8 dom b2,lo⟩
def bi (f:aJ → aJ) (a:az):=bF fun r=>bit (f r) a
theorem aP (f:aJ → aJ) (a:az) (r:aJ):bit r (bi f a) = bit (f r) a:=aZ _ _
theorem ff (f:aJ → aJ) (d:Nat) (a b:az):bi f (bo d a b) = bo d (bi f a) (bi f b):=by
  apply aO;intro r;simp only [aP,bQ]
theorem fg (f:aJ → aJ) (onto:Function.Surjective f):Function.Injective (bi f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aP,aP,hr] at he
  exact he
theorem dg (f:aJ → aJ):bi f zero = zero ∧ bi f c7 = c7:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aP f zero ⟨j,hj⟩).trans ((aQ _).trans (aQ ⟨j,hj⟩).symm)
  · exact (aP f c7 ⟨j,hj⟩).trans ((bf _).trans (bf ⟨j,hj⟩).symm)
theorem eD {u T k S} (h:Live u T k S) (f:aJ → aJ) (onto:Function.Surjective f) :
    Live u (bi f T) k (S.image (bi f)):=by
  have inj:=fg f onto
  obtain ⟨fz,fo⟩:=dg f
  have pp (v) (p:ay v):ay (bi f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bi f (bo d a b) ∉ (insert a (insert b U)).image (bi f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,ff] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def gl:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def gm:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def hV:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def c6:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def ch (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (hV i)) (Nat.land v (gl i) <<< c6 i)) (Nat.land v (gm i) >>> c6 i)
def ft (i:Nat) (r:aJ):aJ :=
  if (gl i).testBit r.val then Fin.ofNat 64 (r.val + c6 i) else
    if (gm i).testBit r.val then Fin.ofNat 64 (r.val - c6 i) else r
def d1 (i:Nat) (r:aJ):Prop :=
  ((hV i).testBit r.val = true ∧ (ft i r).val = r.val ∧ (decide (c6 i ≤ r.val) && (gl i).testBit (r.val - c6 i)) = false ∧ (gm i).testBit (c6 i + r.val) = false) ∨
  ((hV i).testBit r.val = false ∧ c6 i ≤ r.val ∧ (ft i r).val = r.val - c6 i ∧ (gl i).testBit (r.val - c6 i) = true ∧ (gm i).testBit (c6 i + r.val) = false) ∨
  ((hV i).testBit r.val = false ∧ (ft i r).val = c6 i + r.val ∧ (decide (c6 i ≤ r.val) && (gl i).testBit (r.val - c6 i)) = false ∧ (gm i).testBit (c6 i + r.val) = true)
theorem cN : ∀ (i:Fin 5) (r:aJ),d1 i.val r ∧ ft i.val (ft i.val r) = r:=by
  unfold d1;decide +kernel
theorem dy (i:Nat) (hi:i < 5) (v:Nat):W (ch i v) = bi (ft i) (W v):=by
  apply aO;intro r;rw [aj,aP,aj]
  have e:(ch i v).testBit r.val = (((v.testBit r.val && (hV i).testBit r.val) ||
      (decide (c6 i ≤ r.val) && (v.testBit (r.val - c6 i) && (gl i).testBit (r.val - c6 i)))) ||
      (v.testBit (c6 i + r.val) && (gm i).testBit (c6 i + r.val))):=by
    have s1:((Nat.land v (gl i) <<< c6 i).testBit r.val) =
        (decide (c6 i ≤ r.val) && (Nat.land v (gl i)).testBit (r.val - c6 i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (gl i))
    have s2:((Nat.land v (gm i) >>> c6 i).testBit r.val) =
        (Nat.land v (gm i)).testBit (c6 i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (gm i))
    unfold ch;rw [bt,bt,s1,s2,ao,ao,ao]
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
def bB (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>ch i v) v
theorem dW : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bB l a) = W (bB l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (ch i a) = W (ch i b):=dW l hl' h
    rw [dy i hi a,dy i hi b] at e
    apply aO;intro r
    have e' := congrArg (bit (ft i r)) e
    rw [aP,aP,(cN ⟨i,hi⟩ r).2] at e'
    exact e'
def eL (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bB l T) T
theorem fb {u T k} (l:List Nat) (hT:eL T l = true) (s:List Nat)
    (h:ac u (W T) k ((s.map (bB l)).map W).toFinset):ac u (W T) k (s.map W).toFinset:=by
  simp only [eL,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:ac u (W (bB l T)) k ((s.map (bB l)).map W).toFinset),
      ac u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bB [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : ac u (W (ch i T)) k ((s.map (ch i)).map W).toFinset:=by
        apply ih hl' (ch i T) (s.map (ch i))
        have e1:(s.map (ch i)).map (bB l) = s.map (bB (i :: l)):=by rw [List.map_map];rfl
        have e2:bB l (ch i T) = bB (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (ft i):=fun r=>⟨ft i r,(cN ⟨i,hi⟩ r).2⟩
      have r2:=eD run (ft i) onto
      rw [← dy i hi T] at r2
      apply hs' k' hk
      have e:((s.map (ch i)).map W).toFinset = (s.map W).toFinset.image (bi (ft i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,dy i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev iW:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev fO:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bz (q:iW):fO :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def hX (T:Nat) (q:iW):Bool :=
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
theorem dz (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
theorem bT {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem bC (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=dz b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dp {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem d4 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [ao,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dq {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← d4 hv]
  rw [bC,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem bD {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
def bh (bP aT:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif es w m then bP else 0) (Nat.mul (bh bP aT w ms) aT)
theorem eG (N w:Nat) : ∀ P:List Nat,
    bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bh,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=eG N w ps
    simp only [List.map_cons,bh,List.length_cons,Nat.succ_mul,bU]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem eH (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,bh,bt,bU]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have fX:i' * N + N + j - N = i' * N + j:=by omega
      rw [fX]
      exact eH N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def al (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif es w m then 1 else 0) (Nat.mul (al w ms) 2)
theorem co (w:Nat) : ∀ Q:List Nat,al w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,al,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=co w qs
    simp only [List.map_cons,al,List.length_cons,Nat.pow_succ,bU]
    change ((bif w.testBit q then 1 else 0) ||| (al w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dn (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (al w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,al,bt,bU]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (al w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (al w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show al w (qs.map (Nat.pow 2)) * 2 = al w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (al w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show al w (qs.map (Nat.pow 2)) * 2 = al w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact dn w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem dD {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ac uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=bD hlt hne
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
  · obtain ⟨v,hv,hne'⟩:=bE run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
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
def bk (l:List α):Index α:=de 16 l.length l
def cS:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>iT xs i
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
abbrev Tabs:=List bL × List iW × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bL:=t.1
def Tabs.kws (t:Tabs):List iW:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def ea (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bL) (_kwms:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (ab:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cS cuts i with
    | some c=>d7 u k ab a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match iT perms (Nat.div d nl),cS nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=aV ab a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bB l w) s))
    | _,_=>false
def aF:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aF ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cQ (u:Bool) (ap k rlen n0 n1 nl:Nat) (cuts:Index bL) (aE:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (D aq:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m ap) then some hs
  else match hs with
    | h :: hs' => if ea u k n0 n1 nl cuts aE perms nx (D ++ aq) a b z ka kb h then some hs' else none
    | []=>none
def aG (u:Bool) (ap k rlen n0 n1 nl:Nat) (cuts:Index bL) (aE:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cH dw af kz:Nat) (D aq hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor af kz
  match cQ u ap k rlen n0 n1 nl cuts aE perms nx D aq a b z true true (Nat.lor m0 (Nat.lor cH dw)) hs with
  | none=>none
  | some hs1 =>
  match cQ u ap k rlen n0 n1 nl cuts aE perms nx D aq a b z true false (Nat.lor m0 cH) hs1 with
  | none=>none
  | some hs2 =>
  match cQ u ap k rlen n0 n1 nl cuts aE perms nx D aq a b z false true (Nat.lor m0 dw) hs2 with
  | none=>none
  | some hs3 =>
  cQ u ap k rlen n0 n1 nl cuts aE perms nx D aq a b z false false m0 hs3
def bA (u:Bool) (ap k rlen n0 n1 nl:Nat) (cuts:Index bL) (aE:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cH b ub vb dw af:Nat) (D aq hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bq || mem1 z0 s then some hs
      else aG true ap k rlen n0 n1 nl cuts aE perms nx a b z0 cH dw af (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aq hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bq || mem1 z1 s then some hs1
      else aG true ap k rlen n0 n1 nl cuts aE perms nx a b z1 cH dw af (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aq hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bq || mem1 z2 s then some hs2
      else aG true ap k rlen n0 n1 nl cuts aE perms nx a b z2 cH dw af (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aq hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bq || mem1 z3 s then some hs3
    else aG true ap k rlen n0 n1 nl cuts aE perms nx a b z3 cH dw af (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) D aq hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bq || mem1 z0 s then some hs
      else aG false ap k rlen n0 n1 nl cuts aE perms nx a b z0 cH dw af (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aq hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bq || mem1 z1 s then some hs1
    else aG false ap k rlen n0 n1 nl cuts aE perms nx a b z1 cH dw af (Nat.land (Nat.lor ua ub) (Nat.land va vb)) D aq hs1
def eU (u:Bool) (ap k rlen n0 n1 nl:Nat) (cuts:Index bL) (aE:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cH:Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,dw) :: bs,_ :: aq,_ :: sfs,aH,hs =>
    let gN:=match sfs with | x :: _=>x | []=>0
    let af:=Nat.lor aH gN
    match bA u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH b ub vb dw af D aq hs with
    | none=>none
    | some hs' => eU u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH (b :: D) bs aq sfs (Nat.lor aH dw) hs'
  | _,_,_,_,hs=>some hs
def fC (u:Bool) (ap k rlen n0 n1 nl:Nat) (cuts:Index bL) (aE:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (D:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cH) :: as,_ :: asWs,_ :: sfs,aH,hs =>
    match eU u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH D as asWs sfs aH hs with
    | none=>none
    | some hs' => fC u ap k rlen n0 n1 nl cuts aE perms nx s (a :: D) as asWs sfs (Nat.lor aH cH) hs'
  | _,_,_,_,hs=>some hs
def h6 (u:Bool) (bP aT ck ap:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bh bP aT w PM
  let vw:=Nat.mul (al w QM) ck
  let vw' := bif u then vw else Nat.sub ap vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def gO (u:Bool) (T:Nat) (k n0 n1 nl bP aT ck ap:Nat) (PM QM:List Nat)
    (cuts:Index bL) (aE:Index fO)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(gX s && !(mem1 T s)) then none
  else
    let cK:=s.map (h6 u bP aT ck ap PM QM)
    fC u ap k (s.length - 2) n0 n1 nl cuts aE perms nx s [] cK s (aF cK) 0 hs
def cd (u:Bool) (T k n0 n1 nl bP aT ck ap:Nat) (PM QM:List Nat)
    (cuts:Index bL) (aE:Index fO) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match gO u T k n0 n1 nl bP aT ck ap PM QM cuts aE perms nx s hs with
    | none=>false
    | some hs' => cd u T k n0 n1 nl bP aT ck ap PM QM cuts aE perms nx ss hs'
abbrev bv (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,gi u R T c) ∧ t.kws.all (hX T) = true ∧ t.perms.all (eL T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def dM (T:Nat) (t:Tabs):Bool :=
  t.kws.all (hX T) && t.perms.all (eL T) &&
  t.mts.all (fun p=>Nat.blt p 64 && ep T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(ep T n))
theorem bS {u R T t} (hc : ∀ c ∈ t.cuts,gi u R T c) (h:dM T t = true):bv u R T t:=by
  simp only [dM,fi,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem eV {u R T t k ah o ab a b ja jb i} {ct:Index bL} {nx:Index (List Nat)} (ht:bv u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah)
    (hn : ∀ s ∈ ah,ac u (W T) k (s.map W).toFinset)
    (ho4:el u o = true) (nk:(bx ab a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ aV ab a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:ea u k t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx ab a b (nb o a b) ja jb i = true) :
    ac u (W T) k (bx ab a b (nb o a b) ja jb).toFinset:=by
  unfold ea at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:iT t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) ah.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cS nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) ah.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨ds,hall0⟩:=hi
        have hall : ∀ x ∈ aV ab a b (nb o a b) ja jb,mem1 (bB l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (ek hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [eL,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← dC]
        apply fb l hsym
        have fX:(((aV ab a b (nb o a b) ja jb).map (bB l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((aV ab a b (nb o a b) ja jb).map (bB l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bB l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,dW l hlt5 he⟩
          exact hgen _ (fE nk)
        have hcard:(s.map W).toFinset.card ≤ (((aV ab a b (nb o a b) ja jb).map (bB l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true ds]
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
theorem dE (u:Bool) (P Q:List Nat):ae u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aD {u P Q m1 m2 l1 l2} (h1:ae u P Q m1 l1) (h2:ae u P Q m2 l2) :
    ae u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bt,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bg {u P Q x} (hx:cO u P Q x):ae u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem gR (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (al w (Q.map (Nat.pow 2))) (aL Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cO u P Q (w,bh (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bh (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bh (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bh (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (al w (Q.map (Nat.pow 2))) (aL N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=eG N w P
  have hvw:vw < 2 ^ (M * N):=cX N M (al w (Q.map (Nat.pow 2))) (co w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dp
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=eH N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [cY N M (al w (Q.map (Nat.pow 2))) (co w Q) i j hi hj,dn w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dq hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,ao,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cq,etu,etv']
    simp only [↓reduceIte]
theorem d0 (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cO u P Q x) →
    ae u P Q ((aF ws).headD 0) (ws.map Prod.fst)
  | [],_=>dE u P Q
  | x :: xs,hxs=>by
    have ih:=d0 u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=bg (hxs x (List.mem_cons_self ..))
    unfold aF
    cases hs:aF xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [bt,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact aD hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using aD hx ih
theorem dF {u:Bool} {P Q:List Nat} {z kz:Nat}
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
theorem ec {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ae u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dp
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [ao,dq hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cq,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem aY (ab:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((ab ++ z :: aw ja a (aw jb b [])).map W).toFinset = (bx ab a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bx,aw,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cR {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ah:List (List Nat)} {ct:Index bL} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {D aq hs hs' : List Nat} {extra:List Nat}
    (ht:bv u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah) (hn : ∀ sx ∈ ah,ac u (W T0) k (sx.map W).toFinset)
    (ho4:el u o = true) (nk:(bx (D ++ aq) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ aV (D ++ aq) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (D ++ aq).length) (hfit:(D ++ aq).length + (bl ja + bl jb) ≤ k)
    (hmc:ae u t.mts t.xts m ((D ++ aq) ++ extra))
    (hefin:(((D ++ aq) ++ extra).map W).toFinset = (bx (D ++ aq) a b (nb o a b) ja jb).toFinset)
    (hbr:cQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
      D aq a b (nb o a b) ja jb m hs = some hs') :
    ac u (W T0) k (bx (D ++ aq) a b (nb o a b) ja jb).toFinset:=by
  unfold cQ at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:ea u k t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx (D ++ aq) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact eV ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact dD ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem d5 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {ah:List (List Nat)} {ct:Index bL} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cH dw af kz:Nat} {D aq hs hs' : List Nat}
    (ht:bv u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah) (hn : ∀ sx ∈ ah,ac u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aA u o)
    (hperm:(a :: b :: (D ++ aq)).Perm s)
    (hfit:(D ++ aq).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:ae u t.mts t.xts af (D ++ aq))
    (hka:ae u t.mts t.xts cH [a]) (hkb:ae u t.mts t.xts dw [b])
    (hkz:ae u t.mts t.xts kz [nb o a b])
    (hchk:aG u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
      a b (nb o a b) cH dw af kz D aq hs = some hs') :
    ac u (W T0) k (bx (D ++ aq) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:el u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [el,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (D ++ aq)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bx (D ++ aq) a b z ja jb).Nodup:=by
    have n1:=cv jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aw jb (W b) ((D ++ aq).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aw,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cv ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (D ++ aq)).map W:=by
      rcases cW hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases cW h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ aV (D ++ aq) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases eX hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold aG at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (D ++ aq).length:=by
    have hp:=hperm.length_eq;simp only [List.length_cons] at hp;omega
  set ap:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=ah.length
  set cuts:=ct
  set aE:=bk (t.kws.map bz)
  set m0:=Nat.lor af kz
  cases h1:cQ u ap k (s.length - 2) n0 n1 nl cuts aE t.perms nx D aq a b z true true (Nat.lor m0 (Nat.lor cH dw)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cQ u ap k (s.length - 2) n0 n1 nl cuts aE t.perms nx D aq a b z true false (Nat.lor m0 cH) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cQ u ap k (s.length - 2) n0 n1 nl cuts aE t.perms nx D aq a b z false true (Nat.lor m0 dw) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (aD hkR hkz) (aY (D ++ aq) a b z false false) hchk
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aD (aD hkR hkz) hkb;rwa [List.append_assoc] at h) (aY (D ++ aq) a b z false true) h3
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aD (aD hkR hkz) hka;rwa [List.append_assoc] at h) (aY (D ++ aq) a b z true false) h2
        · exact cR ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aD (aD hkR hkz) (aD hka hkb);rwa [List.append_assoc] at h) (aY (D ++ aq) a b z true true) h1
theorem eI {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {ah:List (List Nat)} {ct:Index bL} {nx:Index (List Nat)} {s:List Nat} {a ua va cH b ub vb dw af o:Nat} {ja jb:Bool}
    {D aq hs hs_out:List Nat}
    (ht:bv u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah) (hn : ∀ sx ∈ ah,ac u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aA u o)
    (hperm:(a :: b :: (D ++ aq)).Perm s) (hfit:(D ++ aq).length + (bl ja + bl jb) ≤ k)
    (ha:cO u t.mts t.xts (a,ua,va,cH)) (hb:cO u t.mts t.xts (b,ub,vb,dw))
    (hkR:ae u t.mts t.xts af (D ++ aq))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ c7)
    (hpk:bA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
      s a ua va cH b ub vb dw af D aq hs = some hs_out) :
    ac u (W T) k (bx (D ++ aq) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    d5 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bg ha) (bg hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold bA at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bq || mem1 (Nat.land a b) s then some hs
        else aG false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
          a b (Nat.land a b) cH dw af (Nat.land (Nat.land ua ub) (Nat.lor va vb)) D aq hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bc hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bq || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=dF (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [ao,ao,bt,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ao,ao];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bc hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bq || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=dF (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [ao,bt,ao,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bt,bt];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bq || mem1 (Nat.land a b) s then some hs
        else aG true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
          a b (Nat.land a b) cH dw af (Nat.xor (Nat.land ua ub) (Nat.land va vb)) D aq hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bq || mem1 (Nat.lor a b) s then some hs1
          else aG true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
            a b (Nat.lor a b) cH dw af (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) D aq hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bq || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aG true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cH dw af (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) D aq hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bc hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bq || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=ec (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ao,ao];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bc hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bq || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=ec (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bt,bt];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bc hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bq || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=ec (u:=true) (z:=nb 2 a b) (@bT ua ub _ ha.1) (@bT va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bC,bC,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cq,ao,cq,ao]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bc hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bq || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=ec (u:=true) (z:=nb 3 a b) (@bT ub ua _ hb.1) (@bT vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bC,bC,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cq,ao,cq,ao]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem fm {u:Bool} {ap k rlen n0 n1 nl:Nat} {cuts:Index bL} {aE:Index fO}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cH:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aH:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cO u P Q x) → ae u P Q aH D →
    eU u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH D ws wsWs (aF ws) aH hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (af:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
      ae u P Q af (pW ++ bW) ∧
      bA u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH w.1 w.2.1 w.2.2.1 w.2.2.2 af pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs D aH hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cO u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cO u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=d0 u P Q tl htl
      unfold eU at hgo
      cases hst:aF tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aF l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aF;cases aF tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aF (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aF;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:ae u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aD hkP hsf_cov
        cases hpk_eq:bA u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aH sf) D tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨D,tlWs,Nat.lor aH sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : ae u P Q (Nat.lor aH hd.2.2.2) (hd.1 :: D):=by
              have hc:=aD (bg hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aH = Nat.lor aH hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : eU u ap k rlen n0 n1 nl cuts aE perms nx s a ua va cH (hd.1 :: D) tl tlWs (aF tl) (Nat.lor aH hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: D) (Nat.lor aH hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,af,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem gk {u:Bool} {ap k rlen n0 n1 nl:Nat} {cuts:Index bL} {aE:Index fO}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs D:List Nat) (aH:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cO u P Q x) → ae u P Q aH D →
    fC u ap k rlen n0 n1 nl cuts aE perms nx s D ws wsWs (aF ws) aH hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (af:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ae u P Q af (pW ++ bW) ∧
        bA u ap k rlen n0 n1 nl cuts aE perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 af pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (af:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (D ++ ws.map Prod.fst) ∧
        ae u P Q af (pW ++ bW) ∧
        bA u ap k rlen n0 n1 nl cuts aE perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 af pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs D aH hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cO u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cO u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold fC at hgo
      cases hst:aF tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),aF l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold aF;cases aF tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:aF (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold aF;rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:eU u ap k rlen n0 n1 nl cuts aE perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (sf :: sfs) aH hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:eU u ap k rlen n0 n1 nl cuts aE perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 D tl tlWs (aF tl) aH hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩:=fm tl tlWs D aH hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,af,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩:=fm tl tlWs D aH hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,af,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : ae u P Q (Nat.lor aH hd.2.2.2) (hd.1 :: D):=by
              have hc:=aD (bg hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aH = Nat.lor aH hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : fC u ap k rlen n0 n1 nl cuts aE perms nx s (hd.1 :: D) tl tlWs (aF tl) (Nat.lor aH hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: D) (Nat.lor aH hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: D) ++ tl.map Prod.fst).Perm (D ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,af,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,af,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,af,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem hR {u R T E t k ah s hs hs_out} {ct:Index bL} {nx:Index (List Nat)} (hB:be T R E = true) (ht:bv u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah)
    (hn : ∀ sx ∈ ah,ac u (W T) k (sx.map W).toFinset)
    (h:gO u T k t.cuts.length (t.cuts.length + t.kws.length) ah.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aL t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bk (t.kws.map bz)) t.perms nx s hs = some hs_out) :
    ac u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bJ hB
  unfold gO at h
  dsimp only at h
  cases hpre:gX s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=fw ha
    have lt:=(fQ ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=gT (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cK:=s.map (h6 u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aL t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cK.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cK,cO u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact gR u t.mts t.xts (lt w hw)
    apply fy ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop ds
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
        t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
        s [] cK s (aF cK) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=gk cK s [] 0 hs hs_out hfst.symm hwinfo (dE u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW af hs' hs_r o ja jb},
        cO u t.mts t.xts (p1,u1,v1,k1) → cO u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ae u t.mts t.xts af (pW ++ bW) →
        bA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) ah.length ct (bk (t.kws.map bz)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 af pW bW hs' = some hs_r →
        aA u o → W (nb o p1 p2) = bo d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ac u (W T) k (bx (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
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
        have h:=ds;unfold aR at h
        cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (fP d a c) fits
      have e:(aR (s.map W) (W a) (W c) d ka kb).toFinset = (bx (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold aR bx;rw [fP];ext v;cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=ds;unfold aR at h
        cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=fA hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [fP];exact (ex hd _ _).symm) fits
      have e:(aR (s.map W) (W a) (W c) d ka kb).toFinset = (bx (pW ++ bW) c a (nb (dc d) c a) kb ka).toFinset:=by
        unfold aR bx;rw [fP,ex hd];ext v;cases ka <;> cases kb <;> simp only [aw,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem cV {u R T E t k ah} {ct:Index bL} {nx:Index (List Nat)} (hB:be T R E = true) (ht:bv u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = ah)
    (hn : ∀ sx ∈ ah,ac u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    cd u T k t.cuts.length (t.cuts.length + t.kws.length) ah.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aL t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bk (t.kws.map bz)) t.perms nx Ws hs = true →
    c9 u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold cd at hl
    cases h1:gO u T k t.cuts.length (t.cuts.length + t.kws.length) ah.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aL t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bk (t.kws.map bz)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact hR hB ht hct hnx hn h1
      · exact cV hB ht hct hnx hn ss hs' hl st hst
def fT (t:Tabs) (n0 n1 bP M N aT ck ap:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq aT (Nat.pow 2 t.xts.length) &&
  Nat.beq bP (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq ck (aL t.xts.length t.mts.length) &&
  Nat.beq ap (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def d3 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bP M N aT ck ap:Nat) (PM QM:List Nat) (cuts:Index bL) (aE:Index fO):Prop :=
  be T R E = true ∧ bv u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  aT = Nat.pow 2 t.xts.length ∧
  bP = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  ck = aL t.xts.length t.mts.length ∧
  ap = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aE = bk (t.kws.map bz)
theorem aS {u R T E t n0 n1 bP M N aT ck ap PM QM cuts} (hB:be T R E = true) (ht:bv u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:fT t n0 n1 bP M N aT ck ap PM QM = true) :
    d3 u R T E t n0 n1 bP M N aT ck ap PM QM cuts (bk (t.kws.map bz)):=by
  simp only [fT,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dt {u R T E t k ah Wpart n0 n1 nl bP M N aT ck ap PM QM cuts aE} {nx:Index (List Nat)}
    (hs:List Nat) (hC:d3 u R T E t n0 n1 bP M N aT ck ap PM QM cuts aE)
    (hI:c9 u T k ah) (hnl:nl = ah.length) (hnx:(Index.flatten nx) = ah)
    (h:cd u T k n0 n1 nl bP aT ck ap PM QM cuts aE t.perms nx Wpart hs = true) :
    c9 u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact cV hB ht ecuts hnx hI Wpart hs h
def gU (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def gJ (T:Nat):Nat:=if T.testBit 0 then T ^^^ bq else T
def ag:List az:=aX [0,1,2,3,4,5]
def bY (r:aJ) (i:Fin 6):Bool:=bit r (ag.getD i.val zero)
theorem gQ:List.ofFn (fun i:Fin 6=>ag.getD i.val zero) = ag:=rfl
theorem gM (r:aJ):List.ofFn (bY r) = ag.map (bit r):=by rw [← gQ,List.map_ofFn];rfl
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
theorem dZ (r:aJ) (i:Fin 6):bY r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aj r (xN 0)).trans (d2 0 r)
  | ⟨1,_⟩=>exact (aj r (xN 1)).trans (d2 1 r)
  | ⟨2,_⟩=>exact (aj r (xN 2)).trans (d2 2 r)
  | ⟨3,_⟩=>exact (aj r (xN 3)).trans (d2 3 r)
  | ⟨4,_⟩=>exact (aj r (xN 4)).trans (d2 4 r)
  | ⟨5,_⟩=>exact (aj r (xN 5)).trans (d2 5 r)
theorem fM (r:aJ):PEqualNP.MetaComplexity.tableIndex (bY r) = r.val:=by
  have he:bY r = fun i:Fin 6=>r.val.testBit i.val:=funext (dZ r)
  rw [he];exact gh r
theorem eN (T:Nat) : ∀ r:aJ,bit r (W T) = gU T (bY r):=by
  intro r;rw [aj];simp only [gU,fM]
theorem fu (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aJ) :
    bit r ((bH C.gates ag).getD i zero) = (C.wires (List.ofFn (bY r))).getD i false:=by
  rw [← fR,d9 _ _ _ (fun g hg=>(h g hg).1),gM];rfl
def fs (b0 b1 b2 b3 b4 b5:Bool):aJ :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem eo (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    bY (fs b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [dZ]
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
    bY (fs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [eo]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem eO {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bH C.gates ag).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = gU T x:=by
  have heq' : (bH C.gates ag).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← eJ x]
  change (C.wires (List.ofFn (bY (fs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← fu C h C.output (fs (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',eN]
theorem ge {T_raw:Nat} {E} (hB:be (if T_raw.testBit 0 then T_raw ^^^ bq else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aK g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = gU T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aK g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bq else T_raw)) k ag.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bq else T_raw
  have b:=bJ hB
  have goalEq:(bH C.gates ag).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aJ:=⟨j,hj⟩
    exact (fu C legal C.output r).trans ((computes (bY r)).trans (eN T_raw r).symm)
  have hnorm:cl u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aj 0 T_raw).trans hb0
      rw [ht,fa hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bq:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aj 0 T_raw).trans hb0
      rw [ht];unfold cl;simp only [hbw,Bool.true_and,ite_true]
      apply aO;intro r;rw [ci,aj,aj]
      have hfr:bq.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cT (u:=u) (bH C.gates ag) C.output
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
theorem fV {u:Bool} {T L:Nat} {E} (hB:be T [0,1,2,3,4,5] E = true) (low:fv u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ag.toFinset:=by
  intro k small run
  have nd:ag.Nodup:=(bJ hB).2.2.1
  have steps:=eC run ag nd rfl
  obtain ⟨q,H,built,hit,_⟩:=di (bM (bJ hB).2.2.2.2.2) steps (ag.map O) Reach.start (fun _ h=>Or.inl h)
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
    (a b:List Bool) (ds:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,ds]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=ds ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [ds,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact fB g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma cg (gs:List Gate)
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
private lemma dr (gs:List Gate) (h:gs.countP aK = 1) :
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
private lemma dG {wa wb:List Bool} {va vb:Bool} (ds:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=ds ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [ds,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hi
      exact Bool.noConfusion hi
private lemma bX (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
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
private lemma d6 (gs:List Gate) :
    gs.countP aK + gs.countP (fun q => !aK q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aK g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def gV (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dh {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (gJ T) Tp = true)
    (hnm:gV T p0 p1 p2 p3 = true)
    (hB:be Tp [0,1,2,3,4,5] E = true)
    (hf:fv true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (gU T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bq else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : be (if T.testBit 0 then T ^^^ bq else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [gV,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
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
      rw [correct];unfold gU;have:=gh ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aK) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aK g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bu C.gates (cg C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cw p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aK = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dr C.gates h1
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
        bu pre (cg pre lgpre hpre) (x p0) (x p1) rfl (cw p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        bu pre (cg pre lgpre hpre) (x p1) (x p2) rfl (cw p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        bu pre (cg pre lgpre hpre) (x p2) (x p3) rfl (cw p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW];rw [cA,cA];simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW];rw [cA,cA];simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2;exact absurd (by simp only [hq]) hv2t;rfl
          have:=bX g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this;exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3;exact absurd (by simp only [hq]) hv3t;rfl
          have:=bX g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this;exact Bool.noConfusion this
        have hstep23:=dG l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bu post (cg post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=bX g hgop hpre01 hv1
        have hstep01:=dG l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bu post (cg post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=d6 C.gates
  have lt:C.gates.countP (fun q => !aK q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=ge hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact fV hB hf k (by omega) (hTpEq ▸ run)
def dB (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: dB base n (Nat.div w base)
def fD (base iU:Nat) (iV:List Nat):List Nat :=
  iV.flatMap (dB base iU)
def ed (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cm (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else ep (xN (Nat.sub (Nat.div c 2) 1)) r ^^ ep c 0
def ee (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cm (ed m i) r then Nat.pow 2 i else 0)) 0) 64

def dl (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=ed m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>ep (xN i) (ee m r) == cm c r)) &&
  (List.range 64).all (fun r=>let q:=ee m r;ep d q && ((ep T q ^^ fl) == ep G r))
theorem dH {R T R' E' G d k vs m fl} (b:be G R' E' = true) (lo:fv true R' G k)
    (h:dl R T R' G d vs m fl = true):cr true R T (d,k,vs,fl):=by
  have bp:=bJ b
  simp only [dl,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,fi] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aJ → aJ:=fun r=>⟨ee m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aJ):bit (f r) (W d) = true:=(aj _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ aX R,A true ((aX R').map O) (I f (O a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=ed m i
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
      have av:A true ((aX R').map O) (O (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:I f (O (W (xN i))) = fun r=>bit r (W (xN j)) ^^ ep c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ ep c 0)
        rw [aj,aj]
        exact (he r.val r.isLt).trans (by simp only [cm,hc,Bool.cond_false,j,fi])
      rw [e]
      cases hp:ep c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bn rfl av
  have e:I f (O (W T)) = if fl then ew (O (W G)) else O (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aj]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aj _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (ee m r.val) = !(bit r (W G))
      rw [aj,← hr,Bool.not_not]
  refine ⟨⟨f,aX R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bM bp.2.2.2.2.2
    · intro hc
      apply bM bp.2.2.2.2.2
      rw [← cc (O (W G))]
      exact bI hc
  · rw [e]
    cases fl
    · exact lo
    · intro p H hp ha
      change A true H (ew (O (W G))) at ha
      have hh:=bn rfl ha
      rw [cc] at hh
      exact lo p H hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=fD b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bk ((U b n ws).take len)
def eT (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let ab:=Nat.div w base
    let gates:=(dB 256 count ab).map eT
    (Nat.div head 8,gates) :: JC base fuel (Nat.div ab (Nat.pow 256 count))
def dN (dict:Index Nat) (cP:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cP then dN dict cP xs ((cS dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: dN dict cP xs ((row.take (Nat.sub x cP)).reverse)
def F (dict:Index Nat) (cP:Nat) (ws:List Nat):List (List Nat) :=
  dN dict cP ws []
abbrev L:=c9 true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=eR true
theorem S {T R E t n0 n1 bP M N aT ck ap PM QM cuts aE k hO nl} {nx:Index (List Nat)}
    (hc:d3 true R T E t n0 n1 bP M N aT ck ap PM QM cuts aE)
    (hp:L T k hO) (hn:nl = hO.length) (hx:Index.flatten nx = hO)
    (d:List (List Nat)) (hs:List Nat)
    (h:cd true T k n0 n1 nl bP aT ck ap PM QM cuts aE t.perms nx d hs = true) :
    L T (k + 1) d :=
  dt hs hc hp hn hx h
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
def dK:cC → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then dK l (Nat.div w 2) else dK r (Nat.div w 2)
def df (et:cC) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,ab):=dK et w
      if Nat.beq v escape then Nat.mod ab b :: df et escape b fuel (Nat.div ab b)
      else v :: df et escape b fuel ab
def Y (et:cC) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (df et escape b 512)
abbrev ak R T (ss:List aU) := ∀ s ∈ ss,cr true R T s
theorem eP {R T}:ak R T []:=fun _ h=>by cases h
theorem dO {R T s ss} (h:cr true R T s) (hs:ak R T ss) :
    ak R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
abbrev Bp T R E:=be T R E = true
abbrev Lo R T k:=fv true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  d3 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aL n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def aN (z:List aU):Index (Nat × List (Nat × Nat × Nat)) → Index bL
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (cf true z))
  | .node (.inr k) l r=>Index.branch k (aN z l) (aN z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem aC (z b):Index.flatten (aN z b) = (Index.flatten b).map (cf true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [aN,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 42 18446744073709551616 32 [0xf4f4f4f4f4f4f4f4f0f0f0f0f0f0f0f0f000f000f000f000eeeeeeeeeeeeeeeeeecceecceecceeccee00ee00ee00ee00ececececececececdd00dd00dd00dd00d0d0d0d0d0d0d0d0cfcccfcccfcccfcccf00cf00cf00cf00cececececececececcccccccccccccccc4c4c4c4c4c4c4c4c0f0c0f0c0f0c0f0aaaaaaaaaaaaaaaaaa00aa00aa00aa00a0a0a0a0a0a0a0a088888888888888885f005f005f005f00550055005500550050f050f050f050f044cc44cc44cc44cc444444444444444433003300330033003030303030303030300030003000300022222222222222220f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0a0a0a0a0a0a0a0a,0xffffffff00000000ffff0000ffff0000ff00ff00ff00ff00fcfcfcfcfcfcfcfcfcccfcccfcccfcccfc00fc00fc00fc00fafafafafafafafafaf0faf0faf0faf0f8f8f8f8f8f8f8f8f500f500f500f500]
def eZ:=0xe4e4e4e4e4e4e4e4
def fY:List Nat:=[0,1,2]
def h8:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,1,5)]
theorem gY:Bp eZ fY h8:=by decide +kernel
def gZ:List aU:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gn:ak fY eZ gZ :=
  eP
def h7:=(BC [])
def iY:=aN gZ h7
def h9:Tabs:=((Index.flatten h7).map (cf true gZ),[],[],[2,5,6,7],[0,1,3,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ia:bv true fY eZ h9 :=
  bS (bw gn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g0:Cf fY eZ h8 h9 0 4 4 iY:=aS gY ia (aC _ _) (by decide +kernel)
def ib:=F Wd 42 ((U 32 102 [0x7a70]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:Lo fY eZ 3:=by
  have f2:=S g0 (nx:=B []) (nl:=0) (Z eZ 1) rfl rfl
  have q2:L eZ 2 ib:=(f2 ib (U 2 512 []) (by decide +kernel))
  exact ba gY q2 (by decide +kernel)
def ef:=0x3434343434343434
def fZ:List Nat:=[0,1,2]
def ie:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4)]
theorem g1:Bp ef fZ ie:=by decide +kernel
def g2:List aU:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem go:ak fZ ef g2 :=
  eP
def ic:=(BC [])
def i0:=aN g2 ic
def ig:Tabs:=((Index.flatten ic).map (cf true g2),[],[[]],[2,4,5],[0,1,3,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ii:bv true fZ ef ig :=
  bS (bw go (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem e6:Cf fZ ef ie ig 0 3 5 i0:=aS g1 ii (aC _ _) (by decide +kernel)
def js:cC:=K 21 0x1f2164 64 682 [0x1034802a793ea3852]
def gp:=F Wd 42 ((U 64 85 [0x214ea792]).take 5)
def i3:=(B gp)
def gq:=F Wd 42 (Y js 58 64 [0x1466cf6d76c7])
def i4:=(B gq)
def ij:=F Wd 42 ((U 32 102 [0x7a70]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:Lo fZ ef 4:=by
  have f1:=S e6 (nx:=B []) (nl:=0) (Z ef 0) rfl rfl
  have q1:L ef 1 gp:=(f1 gp (U 2 512 []) (by decide +kernel))
  have e1:2 = gp.length:=by decide +kernel
  have f2:=S e6 (nx:=i3) q1 e1 rfl
  have q2:L ef 2 gq:=(f2 gq (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = gq.length:=by decide +kernel
  have f3:=S e6 (nx:=i4) q2 e2 rfl
  have q3:L ef 3 ij:=(f3 ij (U 4 256 [0x36]) (by decide +kernel))
  exact ba g1 q3 (by decide +kernel)
def eg:=0x6c6c6c6c6c6c6c6c
def f0:List Nat:=[0,1,2]
def il:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem g3:Bp eg f0 il:=by decide +kernel
def g4:List aU:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gr:ak f0 eg g4 :=
  eP
def ik:=(BC [])
def i6:=aN g4 ik
def im:Tabs:=((Index.flatten ik).map (cf true g4),[],[[],[1,0,1]],[2,3,5,6],[0,1,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem io:bv true f0 eg im :=
  bS (bw gr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem e7:Cf f0 eg il im 0 4 4 i6:=aS g3 io (aC _ _) (by decide +kernel)
def jt:cC:=K 15 0x6c98 64 682 [0x4eba9e00ee90]
def gt:=F Wd 42 ((U 32 102 [0x26e]).take 2)
def i7:=(B gt)
def gu:=F Wd 42 (Y jt 58 64 [0x3ee65c1])
def i8:=(B gu)
def ip:=F Wd 42 ((U 32 102 [0x7a70]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i5:Lo f0 eg 4:=by
  have f1:=S e7 (nx:=B []) (nl:=0) (Z eg 0) rfl rfl
  have q1:L eg 1 gt:=(f1 gt (U 2 512 []) (by decide +kernel))
  have e1:1 = gt.length:=by decide +kernel
  have f2:=S e7 (nx:=i7) q1 e1 rfl
  have q2:L eg 2 gu:=(f2 gu (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = gu.length:=by decide +kernel
  have f3:=S e7 (nx:=i8) q2 e2 rfl
  have q3:L eg 3 ip:=(f3 ip (U 8 170 [0x30a1]) (by decide +kernel))
  exact ba g3 q3 (by decide +kernel)
def e8:=0xacacacacacacacac
def f9:List Nat:=[0,1,2]
def ir:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem g5:Bp e8 f9 ir:=by decide +kernel
def g6:List aU:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gw:ak f9 e8 g6 :=
  eP
def iq:=(BC [])
def jc:=aN g6 iq
def it:Tabs:=((Index.flatten iq).map (cf true g6),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iu:bv true f9 e8 it :=
  bS (bw gw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:Cf f9 e8 ir it 0 4 4 jc:=aS g5 iu (aC _ _) (by decide +kernel)
def iv:=F Wd 42 ((U 32 102 [0x7a70]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:Lo f9 e8 3:=by
  have f2:=S g7 (nx:=B []) (nl:=0) (Z e8 1) rfl rfl
  have q2:L e8 2 iv:=(f2 iv (U 2 512 []) (by decide +kernel))
  exact ba g5 q2 (by decide +kernel)
def eh:=0x5e5e5e5e5e5e5e5e
def ga:List Nat:=[0,1,2]
def ix:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem g8:Bp eh ga ix:=by decide +kernel
def g9:List aU:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gx:ak ga eh g9 :=
  eP
def iw:=(BC [])
def je:=aN g9 iw
def iy:Tabs:=((Index.flatten iw).map (cf true g9),[],[[],[1,0,1]],[1,2,3,4,6],[0,5,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iz:bv true ga eh iy :=
  bS (bw gx (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem e9:Cf ga eh ix iy 0 5 3 je:=aS g8 iz (aC _ _) (by decide +kernel)
def ju:cC:=K 15 0x7914 64 682 [0x7dc4c141eeaa]
def gy:=F Wd 42 ((U 32 102 [0x3f0]).take 2)
def jf:=(B gy)
def gz:=F Wd 42 (Y ju 58 64 [0xce893])
def jg:=(B gz)
def iA:=F Wd 42 ((U 32 102 [0x7a70]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:Lo ga eh 4:=by
  have f1:=S e9 (nx:=B []) (nl:=0) (Z eh 0) rfl rfl
  have q1:L eh 1 gy:=(f1 gy (U 2 512 []) (by decide +kernel))
  have e1:1 = gy.length:=by decide +kernel
  have f2:=S e9 (nx:=jf) q1 e1 rfl
  have q2:L eh 2 gz:=(f2 gz (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = gz.length:=by decide +kernel
  have f3:=S e9 (nx:=jg) q2 e2 rfl
  have q3:L eh 3 iA:=(f3 iA (U 4 256 [0x39]) (by decide +kernel))
  exact ba g8 q3 (by decide +kernel)
def dI:=0x5e305e305e305e30
def fH:List Nat:=[0,1,2,3]
def iC:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,0,4),(3,1,9)]
theorem hA:Bp dI fH iC:=by decide +kernel
def iG:List aU:=[(0x5555,3,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f0,3,[0,1,3],true),(0xff00,4,[0,1,2],false)]
def hD:List aU:=iG
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gA:ak fH dI hD :=
  (show ak fH dI iG from dO (dH (m:=0x6420) gY iX (by decide +kernel)) (dO (dH (m:=0x6421) g1 iZ (by decide +kernel)) (dO (dH (m:=0x6402) g3 i5 (by decide +kernel)) (dO (dH (m:=0x6142) g5 i9 (by decide +kernel)) (dO (dH (m:=0x1642) g8 jd (by decide +kernel)) (eP))))))
def iB:=(BC (JC 64 12 0x45850d14224861404504923258010808))
def ji:=aN hD iB
def iD:Tabs:=((Index.flatten iB).map (cf true hD),[],[[]],[4,5,9,10,11,12,14],[0,1,2,3,6,7,8,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iE:bv true fH dI iD :=
  bS (bw gA (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ei:Cf fH dI iC iD 12 7 9 ji:=aS hA iE (aC _ _) (by decide +kernel)
def jj:cC:=K 73 0x1da379327263c986e48 64 682 [0x1eb2676a43a8a06996175913091440a45542870c01ab4ed94e2db3e7]
def jv:cC:=K 25 0x1ca6e48 16 1024 [0xc137425a986b0]
def gB:=F Wd 42 (Y jj 58 64 [0x7c8d442fdff38467959])
def jk:=(B gB)
def gC:=F Wd 42 (Y jj 58 64 [0x5576795d9c5767f3b3b9c27dcba679095f43afd9e584657b6a33ed6532bf8a33ed13e159338a94c2f689f084db509f1427d32499f69299b49d2672f514cda4a9,0x46b88d72c4f213b911ae80bd16bf6565ecf2d9f5767])
def jl:=(B gC)
def gD:=F Wd 42 (Y jj 58 64 [0x4afece5ed33e13ed119f6d467c519f69933ed24cfb714cfb7499f6a9])
def jm:=(B gD)
def iF:=F Wd 42 ((U 64 85 [0x9de4d0]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jh:Lo fH dI 7:=by
  have f3:=S ei (nx:=B []) (nl:=0) (Z dI 2) rfl rfl
  have q3:L dI 3 gB:=(f3 gB (U 16 128 [0x9]) (by decide +kernel))
  have e3:4 = gB.length:=by decide +kernel
  have f4:=S ei (nx:=jk) q3 e3 rfl
  have q4:L dI 4 gC:=(f4 gC (U 16 128 [0xbb2766863685353be302077630d7f66c3771e7370777301c9979778727d1501bb2]) (by decide +kernel))
  have e4:35 = gC.length:=by decide +kernel
  have f5:=S ei (nx:=jl) q4 e4 rfl
  have q5:L dI 5 gD:=(f5 gD (Y jv 12 64 [0xb691ed31da600001b3c87cdecff113fe7429dd4e87db0e47a7cce97eba87b67fdb0d0a5281a4edd8fd1a066d89dc5b62de18bea14ce2502d1dba1b5b5f83dc5,0x11c3b663bbca516b8b6d8b6a79f9ff1bf5dedf57cd94adb6e65cca7e5df202deb9eabe6bddbf332030294a482fe8ddadb3cdee1a5dae528519edd0d65f8adb6da,0x45ba78cff6c2]) (by decide +kernel))
  have e5:11 = gD.length:=by decide +kernel
  have f6:=S ei (nx:=jm) q5 e5 rfl
  have q6:L dI 6 iF:=(f6 iF (U 32 102 [0x1a10d602089e2b0a20082930301203802]) (by decide +kernel))
  exact ba hA q6 (by decide +kernel)
def eF:=0x5e4e30005e4e3000
def fI:List Nat:=[0,1,2,3,4]
def iI:List (Nat × Nat × Nat):=[(0,16,17),(1,12,14),(2,8,12),(3,4,12),(4,1,17)]
theorem hF:Bp eF fI iI:=by decide +kernel
def iM:List aU:=[(0xff00ff00,7,[0,1,2,4],false)]
def hG:List aU:=iM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:ak fI eF hG :=
  (show ak fI eF iM from dO (dH (m:=0x81642) hA jh (by decide +kernel)) (eP))
def iH:=(IC 16 (BC (JC 16 16 0x4614514416216114314214114012212010631601231211)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def jo:=aN hG iH
def iJ:Tabs:=((Index.flatten iH).map (cf true hG),[],[],[12,13,17,18,19,22,25,26,27,28,30],[1,2,3,4,5,6,8,9,10,14,16,20,23,24,29,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iK:bv true fI eF iJ :=
  bS (bw gE (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:Cf fI eF iI iJ 25 11 16 jo:=aS hF iK (aC _ _) (by decide +kernel)
def jw:cC:=K 51 0x7e4c9c993c4c8 32 819 [0x2d5a4e5183dcd62d4941cc518820ce2e4]
def iL:=F Wd 42 ((U 64 85 [0x289de4d0]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:Lo fI eF 8:=by
  have f7:=S hH (nx:=B []) (nl:=0) (Z eF 6) rfl rfl
  have q7:L eF 7 iL:=(f7 iL (Y jw 25 32 [0x4221fdf02f3f75c09c7edb6b6b2eb50cd38c3297dce5d]) (by decide +kernel))
  exact ba hF q7 (by decide +kernel)
def ej:=0x55ee44ee73c040c0
def fJ:List Nat:=[0,1,2,3,4,5]
def iO:List (Nat × Nat × Nat):=[(0,14,15),(1,4,6),(2,2,6),(3,7,15),(4,8,24),(5,1,33)]
theorem hJ:Bp ej fJ iO:=by decide +kernel
def iS:List aU:=[(0xf0f0f0f0f0f0f0f,8,[0,1,3,4,5],false)]
def hK:List aU:=iS
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gF:ak fJ ej hK :=
  (show ak fJ ej iS from dO (dH (m:=0xa86042) hF jn (by decide +kernel)) (eP))
def iN:=(IC 16 (BC (JC 16 16 0x4012312212112018e18d16a16818618516716510631611)) (IC 16 (BC (JC 16 16 0x841661641471461451441831821811801621601431421411)) (BC (JC 16 9 0x8f18c18b18a18918816b1691871))))
def jq:=aN hK iN
def iP:Tabs:=((Index.flatten iN).map (cf true hK),[],[],[6,7,14,22,23,24,25,28,29,33,37,42,49,53,56,60],[1,2,3,4,5,8,10,12,15,21,26,31,48,52,57,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iQ:bv true fJ ej iP :=
  bS (bw gF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hL:Cf fJ ej iO iP 41 16 16 jq:=aS hJ iQ (aC _ _) (by decide +kernel)
def jx:cC:=K 83 0x6f264e4c9f264e4c9e264 64 682 [0x83040a689e69648e28607de75c6da6585d65544d24503ce34c2ca2481c6144]
def iR:=F Wd 42 ((U 64 85 [0xa689de4d0]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jp:Lo fJ ej 9:=by
  have f8:=S hL (nx:=B []) (nl:=0) (Z ej 7) rfl rfl
  have q8:L ej 8 iR:=(f8 iR (Y jx 41 64 [0x75632945651796692109c63ffffffff142210440087df41f9eb8efffd9698675deadb5aa8ac92ff882f1c]) (by decide +kernel))
  exact ba hJ q8 (by decide +kernel)

def raw:Nat:=6191962328615895232
def wit:Circuit:=⟨[⟨.and,[3,0]⟩,⟨.or,[5,2]⟩,⟨.not,[6]⟩,⟨.and,[8,7]⟩,⟨.and,[5,0]⟩,⟨.or,[10,1]⟩,⟨.and,[11,9]⟩,⟨.and,[4,3]⟩,⟨.not,[11]⟩,⟨.and,[14,13]⟩,⟨.or,[15,12]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (gU raw) 11 :=
  ⟨wit,legal,by decide,eO legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (gU raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dh (T:=raw) (Tp:=ej) (V:=11) (p0:=24) (p1:=26) (p2:=30) (p3:=31)
    (by decide +kernel) (by decide +kernel) hJ jp h hlt
end PEqualNP.Outside.V_meta_128947__k11

theorem PEqualNP.Outside.V_meta_128947__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6191962328615895232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6191962328615895232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128947__k11.upper, PEqualNP.Outside.V_meta_128947__k11.lower⟩
