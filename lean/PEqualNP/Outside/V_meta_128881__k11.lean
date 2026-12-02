import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128881__k11
open PEqualNP.CircuitLowerBounds
abbrev aK:=BitVec 64
abbrev aT:=Fin 64
def zero:aK:=0
def dj:aK:=BitVec.allOnes 64
def gm (a:aK):aK := ~~~a
def bz (d:Nat) (a b:aK):aK :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def aJ (a:aK):Prop:=a ≠ zero ∧ a ≠ dj
def aL (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def dp (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem aM {u d} (h:aL u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem fF {u d} (h:aL u d) (a b:aK):bz d a b = bz (dp d) b a:=by
  rcases aM h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bz,dp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem h8 {u d} (h:aL u d):aL u (dp d) ∧ dp (dp d) = d:=by
  rcases aM h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (aD:aK):Nat → Finset aK → Prop
  | 0,S=>S = {aD} ∧ aJ aD
  | k + 1,S => ∃ (U:Finset aK) (a b:aK) (d:Nat),aL u d ∧ S = insert a (insert b U) ∧
      aJ a ∧ aJ b ∧ a ≠ b ∧
      bz d a b ∉ insert a (insert b U) ∧ Live u aD k (insert (bz d a b) U)
theorem Live.stop {u} {aD:aK} (hp:aJ aD):Live u aD 0 {aD}:=⟨rfl,hp⟩
theorem Live.binary {u} {aD:aK} {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
    (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
    (hfresh:bz d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bz d a b) U)) :
    Live u aD (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {aD:aK} {bf : ∀ (k:Nat) (S:Finset aK),Live u aD k S → Prop}
    (stop : ∀ (hp:aJ aD),bf 0 {aD} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset aK} {a b:aK} {d:Nat} (hd:aL u d)
      (ha:aJ a) (hb:aJ b) (hab:a ≠ b)
      (hfresh:bz d a b ∉ insert a (insert b U)) (tail:Live u aD k (insert (bz d a b) U)),
      bf k (insert (bz d a b) U) tail →
      bf (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset aK} (h:Live u aD k S):bf k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma dy {u aD k S} (h:Live u aD k S) : ∀ a ∈ S,aJ a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma ie {u aD k S} (h:Live u aD k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bz d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:aT) (a:aK):Bool:=a.getLsbD i.val
private lemma ba (i):bit i zero = false:=by simp only [bit,zero];exact Nat.zero_testBit _
private lemma bo (i):bit i dj = true:=by simp only [bit,dj,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma cm (i) (a:aK):bit i (gm a) = !(bit i a):=by simp only [bit,gm,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bX (i d) (a b:aK):bit i (bz d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bz
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem aY {a b:aK} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def cr (u:Bool) (a:aK):aK:=if u && bit 0 a then gm a else a
theorem ip (a:aK):cr false a = a:=rfl
theorem lk (a:aK):bit 0 (cr true a) = false:=by
  cases h:bit 0 a <;> simp only [cr,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,cm,Bool.not_true]
theorem gF {u} {a:aK} (h:bit 0 a = false):cr u a = a:=by simp only [cr,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem kk (a:aK):gm (gm a) = a:=by simp only [gm,BitVec.not_not]
theorem hL (a:aK):cr true (gm a) = cr true a:=by
  cases h:bit 0 a <;> simp only [cr,cm,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,kk]
theorem gH {a:aK} (h:aJ (gm a)):aJ a:=by
  refine ⟨?_,?_⟩
  · rintro rfl;exact h.2 (by decide)
  · rintro rfl;exact h.1 (by decide)
theorem gI {u} {a:aK} (h:aJ (cr u a)):aJ a:=by
  unfold cr at h
  split at h
  · exact gH h
  · exact h
def bS (d:Bool) (a b:aK):=if d then a ||| b else a &&& b
theorem bP (i) (d:Bool) (a b:aK):bit i (bS d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [bS,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and];simp only [bS,bit,ite_true,BitVec.getLsbD_or]]
theorem iq (d:Bool) (a b:aK) :
    ∃ e,e < 4 ∧ cr true (bS d a b) = bz e (cr true a) (cr true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply aY
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [cr,bP,ha,hb,bX,cm,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List aK) (g:Gate):aK :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (bS false) dj
  | .or=>xs.foldr (bS true) zero
  | .not=>gm (xs.headD zero)
  | _=>zero
def bM:List Gate → List aK → List aK
  | [],w=>w
  | g :: gs,w=>bM gs (w ++ [gv w g])
def aS (w:List aK) (v:aK):Prop:=v ∈ w ∨ ¬aJ v
def cH (u:Bool) (w:List aK) (v:aK):Prop:=aS w (cr u v)
private lemma fG (a:aK) :
    bz 0 a dj = a ∧ bz 1 a zero = a ∧
    bz 0 a zero = zero ∧ bz 1 a dj = dj ∧
    bz 0 a a = a ∧ bz 1 a a = a ∧ bz 2 a a = zero ∧ bz 3 a a = zero ∧ bz 2 a zero = a ∧
    bz 3 zero a = a ∧ bz 2 zero a = zero ∧ bz 3 a zero = zero ∧ bz 0 zero a = zero ∧ bz 1 zero a = a ∧
    bz 0 dj a = a ∧ bz 1 dj a = dj:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply aY <;> intro i <;>
    simp only [bX,ba,bo,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma kj:gm zero = dj ∧ gm dj = zero:=by decide
private lemma cO {w:List aK} {a:aK} (h:aS w a) :
    a = zero ∨ a = dj ∨ a ∈ w ∧ aJ a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = dj
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def cG (u:Bool) (w:List aK) (z:aK):Prop :=
  ∃ d a b,aL u d ∧ a ∈ w ∧ b ∈ w ∧ aJ a ∧ aJ b ∧ a ≠ b ∧ z = bz d a b
private lemma gO {u w a b} (d:Nat) (hd:aL u d) (ha:aS w a) (hb:aS w b)
    (no:u = true → a ≠ dj ∧ b ≠ dj) :
    aS w (bz d a b) ∨ cG u w (bz d a b):=by
  have rz:aS w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:aS w dj:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=fG a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=fG b
  by_cases he:a = b
  · subst b
    left
    rcases aM hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases cO ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases cO hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem dS (a:aK):cr true a ≠ dj:=by
  intro h
  have:=lk a
  rw [h,bo] at this
  exact Bool.noConfusion this
theorem eV {u w a b} (d:Bool) (ha:cH u w a) (hb:cH u w b) :
    cH u w (bS d a b) ∨ cG u w (cr u (bS d a b)):=by
  cases u
  · have e:bS d a b = bz (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=gO (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold cH
    simp only [ip] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=iq d a b
    unfold cH
    rw [eq]
    exact gO e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨dS a,dS b⟩)
theorem bT {u w} {v:aK} (h:v = zero ∨ v = dj):cH u w v:=by
  refine Or.inr fun hp => ?_
  have:=gI hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma cZ {u} (w:List aK) (i:Nat):cH u (w.map (cr u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact bT (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem kn {w a} (h:cH true w a):cH true w (gm a):=by
  unfold cH
  rwa [hL]
def aV (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma iC (u:Bool) (w:List aK) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → aV g = false) :
    cH u (w.map (cr u)) (gv w g) ∨ (aV g = false ∧ cG u (w.map (cr u)) (cr u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):cH u (w.map (cr u)) ((l.map (fun i=>w.getD i zero)).foldr (bS d) (if d then zero else dj)) ∨
      cG u (w.map (cr u)) (cr u ((l.map (fun i=>w.getD i zero)).foldr (bS d) (if d then zero else dj))):=by
    have unit (v:aK):bS d v (if d then zero else dj) = v:=by
      apply aY
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bP,bo,Bool.and_true];simp only [ite_true,bP,ba,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (bT (by cases d <;> [exact Or.inr rfl;exact Or.inl rfl]))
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
          exact eV d (cZ w i) (cZ w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact bT (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,kj]))
    | cons i l=>exact kn (cZ w i)
private lemma eW {u aD} {w:List aK} {z:aK} {k S c} (h:Live u aD k S)
    (hz:aS w z ∨ (c = 1 ∧ cG u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u aD k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=dy h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bz d a b)
        have ht:Live u aD k (insert (bz d a b) U):=(Finset.insert_erase hm).symm ▸ h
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
private lemma ks {u aD} (gs:List Gate) (w:List aK)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,aV g = false)
    (hp:aJ aD) (hout:aD ∈ (bM gs w).map (cr u)) :
    ∃ k S,k ≤ gs.countP (fun g => !aV g) ∧ Live u aD k S ∧ ∀ a ∈ S,a ∈ w.map (cr u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{aD},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha];exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=iC u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : aS (w.map (cr u)) (cr u (gv w g)) ∨
        ((if aV g then 0 else 1) = 1 ∧ cG u (w.map (cr u)) (cr u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=eW ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:aV g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma ix (i) (w:List aK) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (ba _).symm
  | some a=>rfl
private lemma lp (i) (g:Gate) (w:List aK)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,ix]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bo _
    | cons a l ih =>
      change bit i (bS false _ _) = (_ && _)
      rw [bP];exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact ba _
    | cons a l ih =>
      change bit i (bS true _ _) = (_ || _)
      rw [bP];exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (gm zero) = !false
      rw [cm,ba]
    | cons a l=>exact cm _ _
private lemma fd (gs:List Gate) (i) (w:List aK)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (bM gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (bM gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,lp i g w (hg g (List.mem_cons_self ..))]
abbrev aA (R:Type):=R → Bool
def fE {R} (a:aA R):aA R:=fun r => !(a r)
def aH {R} (isOr:Bool) (a b:aA R):aA R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def dn {R} (d:Nat) (a b:aA R):aA R :=
  if d = 0 then aH false a b else if d = 1 then aH true a b else
    if d = 2 then aH false a (fE b) else aH false (fE a) b
def ao {R} (a:aA R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def bL {R} (a:aA R):Nat:=by
  classical exact if ao a then 1 else 0
noncomputable def dZ {R} (xs:List (aA R)):Nat:=(xs.map bL).sum
def H {R} (u:Bool) (ln:List (aA R)) (v:aA R):Prop :=
  v ∈ ln ∨ ao v ∨ (u = true ∧ fE v ∈ ln)
def el {R} (u:Bool) (ln xs:List (aA R)) := ∀ a ∈ xs,H u ln a
def Reach {R} (u:Bool) (aj:List (aA R)):Nat → List (aA R) → Prop
  | 0,b=>b = aj
  | p + 1,c => ∃ (op:Bool) (ag:List (aA R)) (a b:aA R),Reach u aj p ag ∧ H u ag a ∧
      H u ag b ∧ c = aH op a b :: ag
theorem Reach.start {R u} {aj:List (aA R)}:Reach u aj 0 aj:=rfl
theorem Reach.two {R u} {aj:List (aA R)} {p ag a b} (op:Bool) (h:Reach u aj p ag)
    (ha:H u ag a) (hb:H u ag b):Reach u aj (p + 1) (aH op a b :: ag) :=
  ⟨op,ag,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {aj:List (aA R)} {bf : ∀ p ag,Reach u aj p ag → Prop}
    (start:bf 0 aj Reach.start)
    (two : ∀ {p ag a b} (op:Bool) (h:Reach u aj p ag) (ha:H u ag a)
      (hb:H u ag b),bf p ag h →
      bf (p + 1) (aH op a b :: ag) (Reach.two op h ha hb))
    {p ag} (h:Reach u aj p ag):bf p ag h:=by
  induction p generalizing ag with
  | zero=>obtain rfl:=h;exact start
  | succ p ih=>obtain ⟨op,ag,a,b,h,ha,hb,rfl⟩:=h;exact two op h ha hb (ih h)
def aI {α:Type} (sD:Bool) (x:α) (xs:List α):=if sD then x :: xs else xs
def Run {R} (u:Bool) (bv:aA R):Nat → List (aA R) → Prop
  | 0,zs=>List.Perm [bv] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:aA R) (al:List (aA R)),aL u op ∧ (a :: b :: al).Perm zs ∧
      Run u bv s (dn op a b :: aI ka a (aI kb b al))
theorem Run.stop {R u} {bv:aA R}:Run u bv 0 [bv]:=List.Perm.refl _
theorem Run.perm {R u} {bv:aA R} {s:Nat} {xs zs:List (aA R)} (p:xs.Perm zs)
    (h:Run u bv s xs):Run u bv s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,al,hd,q,h⟩:=h;exact ⟨op,ka,kb,a,b,al,hd,q.trans p,h⟩
theorem Run.two {R u} {bv:aA R} {s:Nat} {a b:aA R} {al:List (aA R)} (op:Nat) (hd:aL u op) (ka kb:Bool)
    (h:Run u bv s (dn op a b :: aI ka a (aI kb b al))):Run u bv (s + 1) (a :: b :: al) :=
  ⟨op,ka,kb,a,b,al,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {bv:aA R} {bf : ∀ s ws,Run u bv s ws → Prop}
    (stop:bf 0 [bv] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u bv s xs),bf s xs h → bf s zs (Run.perm p h))
    (two : ∀ {s a b al} (op:Nat) (hd:aL u op) (ka kb:Bool) (h:Run u bv s (dn op a b :: aI ka a (aI kb b al))),
      bf s _ h → bf (s + 1) (a :: b :: al) (Run.two op hd ka kb h))
    {s ws} (h:Run u bv s ws):bf s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,al,hd,p,h⟩:=h;exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem cj {R} (a:aA R) (xs):dZ (a :: xs) = bL a + dZ xs:=by simp only [dZ,List.map_cons,List.sum_cons]
theorem ez {R} (a:aA R) (xs) (k:Bool):dZ xs ≤ dZ (aI k a xs):=by
  cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
theorem bN {R} {a:aA R} (h:ao a):ao (fE a):=by obtain ⟨v,rfl⟩:=h;exact ⟨!v,rfl⟩
theorem ch {R} (a:aA R):fE (fE a) = a:=by funext r;simp only [fE,Bool.not_not]
theorem fH {R} (a:aA R):bL (fE a) = bL a:=by
  have:ao (fE a) ↔ ao a:=⟨fun h=>ch a ▸ bN h,bN⟩
  by_cases h:ao a
  · simp only [bL,h,this.mpr h,ite_true]
  · simp only [bL,h,show ¬ao (fE a) from fun x=>h (this.mp x),ite_false]
theorem bx {R u} {ag:List (aA R)} {a} (hu:u = true) (h:H u ag a):H u ag (fE a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(ch a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (bN h))
  · exact Or.inl h
theorem eo {R} {a b:aA R} (op) (h:ao a) (g:ao b):ao (aH op a b):=by
  obtain ⟨v,rfl⟩:=h;obtain ⟨w,rfl⟩:=g;cases op <;> exact ⟨_,rfl⟩
theorem ep {R u} (op) {a b:aA R} {ag}
    (h:ao a ∨ ao b) (ha:H u ag a) (hb:H u ag b):H u ag (aH op a b):=by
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
theorem bk {R u} {ag v} (w:aA R) (h:H u ag v):H u (w :: ag) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem go {R u} (aj:List (aA R)) {p ag a b} (op) (hp:Reach u aj p ag)
    (ha:H u ag a) (hb:H u ag b) :
    ∃ q az,Reach u aj q az ∧ H u az (aH op a b) ∧
      (∀ v,H u ag v → H u az v) ∧ q + bL a + bL b ≤ p + 1 + bL (aH op a b):=by
  classical
  by_cases c:ao a ∨ ao b
  · refine ⟨p,ag,hp,ep op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:ao a <;> by_cases cb:ao b
    · simp only [bL,ca,cb,eo op ca cb,ite_true];omega
    · simp only [bL,ca,cb,ite_true,ite_false];omega
    · simp only [bL,ca,cb,ite_true,ite_false];omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ao a:=fun h=>c (Or.inl h)
    have cb : ¬ao b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>bk _ h,?_⟩
    simp only [bL,ca,cb,ite_false];omega
theorem d5 {R u} {ag:List (aA R)} {d a b} (hd:aL u d) (ha:H u ag a) (hb:H u ag b) :
    ∃ op x y,dn d a b = aH op x y ∧ H u ag x ∧ H u ag y ∧ bL x = bL a ∧ bL y = bL b:=by
  rcases aM hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,fE b,rfl,ha,bx hu hb,rfl,fH b⟩
  · exact ⟨false,fE a,b,rfl,bx hu ha,hb,fH a,rfl⟩
theorem fI {R u} (aj:List (aA R)) {p ag a b} (d) (hd:aL u d) (hp:Reach u aj p ag)
    (ha:H u ag a) (hb:H u ag b) :
    ∃ q az,Reach u aj q az ∧ H u az (dn d a b) ∧
      (∀ v,H u ag v → H u az v) ∧ q + bL a + bL b ≤ p + 1 + bL (dn d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=d5 hd ha hb
  rw [e,← cx,← cy]
  exact go aj op hp hx hy
theorem c8 {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ aI k a xs):x = a ∨ x ∈ xs:=by
  cases k;exact Or.inr h;exact List.mem_cons.mp h
theorem dw {R u} {bv:aA R} (nc : ¬ao bv) {s ws}
    (h:Run u bv s ws) (aj:List (aA R)) {p ag}
    (hp:Reach u aj p ag) (hs:el u ag ws) :
    ∃ q az,Reach u aj q az ∧ H u az bv ∧ q + dZ ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p ag with
  | stop=>exact ⟨p,ag,hp,hs _ (List.mem_cons_self ..),by simp only [dZ,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bL,nc,ite_false];omega⟩
  | perm eq _ ih =>
    have iD:el u ag _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp iD
    exact ⟨q,W,hW,hv,by simpa only [dZ,← (eq.map bL).sum_eq] using hl⟩
  | @two s a b al op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=fI aj op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:el u T (dn op a b :: aI ka a (aI kb b al)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v;apply hs
        rcases c8 hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (c8 hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have dX:=ez a (aI kb b al) ka
    have hlen' := ez b al kb
    rw [cj] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [cj,cj]
    omega
def ai (a:aK):aA aT:=fun r=>bit r a
def bK (f:aA aT):aK:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bi (f:aA aT) (r:aT):bit r (bK f) = f r:=by
  simp only [bit,bK,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem cg (v:aK):bK (ai v) = v:=by
  apply BitVec.eq_of_getLsbD_eq;intro j hj;exact bi (ai v) ⟨j,hj⟩
theorem et (f:aA aT):ai (bK f) = f:=by funext r;exact bi f r
theorem ll (a:aK):ai (gm a) = fE (ai a):=by funext r;exact cm _ _
theorem hO (d:Nat) (a b:aK):ai (bz d a b) = dn d (ai a) (ai b):=by
  funext r;simp only [ai,bX,dn];split_ifs <;> rfl
theorem fM {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (aI d a l).map f = aI d (f a) (l.map f):=by cases d <;> rfl
theorem cD {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(aI k a l).Nodup:=by cases k;exact hn;exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem c6 (k:Bool) (a:aK) (l:List aK) :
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
theorem fK {u} {T:aK} {k S} (h:Live u T k S) (v:List aK)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (ai T) k (v.map ai):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv;rw [eqv];ext x;simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let al:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=aI kb b al
    let tail:=aI ka a mid
    have er:al.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ al:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ al:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:al.Nodup:=Finset.nodup_toList _
    have bm:=cD kb b al hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,aI];rw [h];exact ar
      · dsimp only [mid,aI];rw [h];intro hm;exact (List.mem_cons.mp hm).elim hab ar
    have nd:=cD ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (aI ka a (aI kb b al)).toFinset = U
      rw [c6,c6,er]
      exact bY a b U
    have hf:bz d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bz d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bz d a b :: aI ka a (aI kb b al)).map ai) at progress
    rw [List.map_cons,fM,fM,hO] at progress
    have perm:(a :: b :: al).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem it (f:aA aT):bK (fE f) = gm (bK f):=by
  rw [← cg (gm (bK f)),ll,et]
theorem gj (d:Bool) (f g:aA aT):bK (aH d f g) = bS d (bK f) (bK g):=by
  apply aY;intro r;rw [bi,bP,bi,bi];cases d <;> rfl
theorem cd {u} {ag:List (aA aT)} {a} (h:H u ag a) :
    cH u ((ag.map bK).map (cr u)) (bK a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply bT
    cases b
    · exact Or.inl (aY fun i=>(bi _ i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(bi _ i).trans (bo i).symm)
  · have:=it a
    refine Or.inl ?_
    rw [← hL,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem ej {u} {aj:List (aA aT)} {p ag}
    (h:Reach u aj p ag) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (ag.map bK).map (cr u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (aj.map bK).map (cr u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p ag a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,gj] at sub
    have rep:=eV d (cd ha) (cd hb)
    obtain ⟨k',S',hk,run',sub'⟩:=eW (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def aX (a:aK):Bool := !(bit 0 a)
theorem hK {u} {w:List aK} (h:w.all aX = true):w.map (cr u) = w:=by
  have e:w.map (cr u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact gF (by have hw:=List.all_eq_true.mp h a ha;simp only [aX,Bool.not_eq_true'] at hw;exact hw)
  rw [e,List.map_id]
theorem gJ {u} {aj:List aK} {p ag T} (hp:aJ T) (nT:aX T = true) (nR:aj.all aX = true)
    (h:Reach u (aj.map ai) p ag) (hit:H u ag (ai T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ aj:=by
  have hm:=cd hit
  rw [cg] at hm
  unfold cH at hm
  rw [gF (by simp only [aX,Bool.not_eq_true'] at nT;exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=ej h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha];exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(aj.map ai).map bK = aj:=by simp only [List.map_map,Function.comp_def,cg,List.map_id']
  rw [e,hK nR] at hs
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
theorem dh {u T k S} (h:Live u T k S) (aj:List aK) (a:aK)
    (sub : ∀ v ∈ S,v ∈ aj) (r s:aT) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ aj,v ≠ a → bit r v = bit s v):a ∈ S:=by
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
def lx (u:Bool) (aj:List aK) (T:aK) (L:Nat):Prop :=
  ∀ p ag,Reach u (aj.map ai) p ag → H u ag (ai T) → L ≤ p
def an (u:Bool) (T:aK) (cap:Nat) (S:Finset aK):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def dk (T:aK) (aj:List aK) (a:aK):Prop :=
  ∃ r s:aT,bit r T ≠ bit s T ∧ ∀ v ∈ aj,v ≠ a → bit r v = bit s v
theorem dq {u aj T L} (hp:aJ T) (nT:aX T = true) (nR:aj.all aX = true)
    (essential : ∀ a ∈ aj,dk T aj a)
    (noRun:an u T L aj.toFinset):lx u aj T (L + 1):=by
  intro p ag h ha
  obtain ⟨k,S,hk,run,hs⟩:=gJ hp nT nR h ha
  have he:aj.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact dh run aj a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem bR {v:aK} (hv:aJ v) : ¬ao (ai v):=by
  rintro ⟨b,h⟩
  have hr:cH false [] v:=by
    apply bT
    cases b
    · exact Or.inl (aY fun i=>(congrFun h i).trans (ba i).symm)
    · exact Or.inr (aY fun i=>(congrFun h i).trans (bo i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):aK:=BitVec.ofNat 64 a
def bA:Nat:=18446744073709551615
def fB (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem gN (w p:Nat):fB w p = w.testBit p:=by
  unfold fB
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def fC (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bB (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem cA (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem lj {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem cc (w p:Nat):fC w (Nat.pow 2 p) = w.testBit p:=by
  unfold fC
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
    rw [lj hnz];rfl
theorem iv (o a b:Nat):W (nb o a b) = bz o (W a) (W b):=by
  apply aY;intro r;rw [bX,aB,aB,aB]
  by_cases h0:o = 0
  · subst h0;exact aE a b _
  by_cases h1:o = 1
  · subst h1;exact bB a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [cA,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb;rw [lj h0,lj h1,lj h2];simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [cA,aE];cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem iy (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,aL u e ∧ ∀ a b,bz o a b = bz e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩;simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bz,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem oz:W bA = dj:=by
  apply aY;intro r;rw [aB,bo];revert r;decide +kernel
theorem ly {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def bg (R:List Nat):List aK:=R.map fun i=>W (xN i)
def hX (u:Bool) (R:List Nat) (T L:Nat):Prop:=lx u (bg R) (W T) L
def bn (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (bg R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev pA (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ aX (W T) = true ∧ (bg R).Nodup ∧ (bg R).all aX = true ∧
  (∀ a ∈ bg R,dk (W T) (bg R) a) ∧ aJ (W T)
theorem bO {T R E} (h:bn T R E = true):pA T R:=by
  simp only [bn,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ bg R,dk (W T) (bg R) a:=by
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
  · have:bit 0 (W T) = false:=(aB 0 T).trans h0;simp only [aX,this,Bool.not_false]
  · rw [List.all_eq_true];intro a ha;obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(aB 0 _).trans (by have hp:=pr i hi;cases he:(xN i).testBit 0;exact he;rw [he] at hp;exact Bool.noConfusion hp)
    simp only [aX,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh;rw [hh,ba,ba] at hd;exact hd rfl
      · intro hh;rw [hh,bo,bo] at hd;exact hd rfl
theorem pE {u T R E K} (hB:bn T R E = true) (h:an u (W T) K (bg R).toFinset) :
    hX u R T (K + 1):=by
  have b:=bO hB
  exact dq b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem e5 : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i;fin_cases i <;> decide +kernel
def bc (ws:List aK) (a b:aK) (d:Nat) (ka kb:Bool):List aK :=
  bz d a b :: aI ka a (aI kb b ((ws.erase a).erase b))
theorem ex {l:List aK} (h:l.Nodup) (a:aK):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x;simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem h7 {u} {T:aK} {cap:Nat} {ws:List aK} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,aL u d → ∀ ka kb,a ≠ b → bz d a b ∉ ws →
      aJ (bz d a b) → (bc ws a b d ka kb).length ≤ cap →
      an u T (cap - 1) (bc ws a b d ka kb).toFinset) :
    an u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bz d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=dy tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let al:=(ws.erase a).erase b
    have er:al.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show al = (ws.erase a).erase b by rfl,ex (hn.erase _) b,ex hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j;simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(aI ka a (aI kb b al)).toFinset = U:=by
      rw [c6,c6,er,he,her]
      exact bY a b U
    have rn:al.Nodup:=(hn.erase _).erase _
    have ar:a ∉ al:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ al:=(hn.erase a).not_mem_erase
    have nk:=cD kb b al rn br
    have ax:a ∉ aI kb b al:=by cases hkb:kb;exact ar;simp only [aI,ite_true,List.mem_cons,not_or];exact ⟨hab,ar⟩
    have nd:(bc ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,cD ka a _ nk ax⟩
      intro h;exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(bc ws a b d ka kb).toFinset = insert (bz d a b) U:=by
      change (bz d a b :: aI ka a (aI kb b al)).toFinset = _;rw [List.toFinset_cons,ke]
    have sc:=ie tail
    have len:(bc ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq];omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def fw (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def bD (al:List Nat) (a b z:Nat) (ka kb:Bool):List aK:=W z :: aI ka (W a) (aI kb (W b) (al.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def be (al:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: al else al) else bif kb then b :: al else al)
theorem d7 (al:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((be al a b z ka kb).map W).toFinset = (bD al a b z ka kb).toFinset:=by
  ext v;cases ka <;> cases kb <;> simp only [be,bD,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem gt (al:List Nat) (a b z:Nat) (ka kb:Bool) :
    (be al a b z ka kb).length = (bD al a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [be,bD,aI,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem gu {al:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ be al a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ al:=by
  cases ka <;> cases kb <;> simp only [be,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem ic {al:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(bD al a b z ka kb).Nodup) :
    ((be al a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp;apply (List.dedup_sublist _).eq_of_length
  have c1:((be al a b z ka kb).map W).toFinset.card = (bD al a b z ka kb).length:=by
    rw [d7,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1;rw [c1,List.length_map,gt]
def r0:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>r0 xs n
theorem fv : ∀ {l:List α} {n:Nat} {x:α},r0 l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h;exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (fv h)
def oA:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && oA (y :: l)
theorem iw {l:List Nat} (h:oA l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [oA,Nat.blt_eq] at h;exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv];exact h⟩
    | cons y l =>
      simp only [oA,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem hY {l:List Nat} (h:oA l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=iw h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>ly (h2 x hx) (h2 y hy) e⟩
def dl (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,an u (W T) k (s.map W).toFinset
theorem gn (u T k):dl u T k []:=fun _ h=>by cases h
private lemma bj {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ dj) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z bA || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z bA || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0];rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf];exact oz))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e];exact List.mem_map_of_mem hy))
theorem ab {u R T E K W'} (hB:bn T R E = true) (hI:dl u T K W')
    (h:W'.contains (R.map xN) = true):hX u R T (K + 1):=by
  apply pE hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [bg,List.map_map,Function.comp_def] using this
def ah {R S:Type} (rows:S → R) (a:aA R):aA S:=fun r=>a (rows r)
theorem ew {R S:Type} (rows:S → R) (k:Bool) (a:aA R) (ws) :
    (aI k a ws).map (ah rows) = aI k (ah rows a) (ws.map (ah rows)):=by cases k <;> rfl
theorem cP {R S:Type} (rows:S → R) (d) (a b:aA R) :
    ah rows (dn d a b) = dn d (ah rows a) (ah rows b):=by unfold dn;split_ifs <;> rfl
theorem fx {R S:Type} {u} (rows:S → R) {bv s ws} (h:Run u bv s ws) :
    Run u (ah rows bv) s (ws.map (ah rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,ew,cP] at ih ⊢;exact Run.two op hd ka kb ih
theorem d0 {R S:Type} {u} (rows:S → R) {bv s ws} (h:Run u bv s ws)
    (nc : ¬ao (ah rows bv)) {aj:List (aA S)} {p ag L}
    (hp:Reach u aj p ag) (hs:el u ag (ws.map (ah rows)))
    (hl : ∀ q bs,Reach u aj q bs → H u bs (ah rows bv) → L ≤ q) :
    L + dZ (ws.map (ah rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=dw nc (fx rows h) aj hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev X:=Nat × Nat × List Nat × Bool
def cB (u:Bool) (R:List Nat) (T:Nat) (s:X):Prop :=
  (∃ (f:aT → aT) (aj:List aK),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ bg R,H u (aj.map ai) (ah f (ai a))) ∧
    ¬ao (ah f (ai (W T))) ∧
    ∀ p ag,Reach u (aj.map ai) p ag → H u ag (ah f (ai (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def gh (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (gh d l)
def gw (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>gw u (bif fw u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def fJ (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:aT → aT) (v:Nat):aA aT:=ah f (ai (W v))
def PS (u:Bool) (f:aT → aT) (ag:List (aA aT)) (P:List Nat):Prop := ∀ v ∈ P,H u ag (RF f v)
theorem cw (f:aT → aT) (v:Nat) (r:aT):RF f v r = v.testBit (f r).val:=aB _ _
theorem d2 {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r;have h:=dom r;rw [aB] at h;rw [cw,cw]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem fy {f:aT → aT}:RF f 0 = fun _=>false:=by funext r;rw [cw];exact Nat.zero_testBit _
theorem ko {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r;exact dom r
theorem gM {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = fE (RF f m):=by
  funext r;have h:=dom r;rw [aB] at h;change RF f (Nat.xor d m) r = !(RF f m r);rw [cw,cw]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem iA {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ bL (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:ao (RF f v):=by
      rw [← d2 dom v];rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,fy];exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,ko dom];exact ⟨true,rfl⟩
    simp only [bL,c,↓reduceIte];exact Nat.le_refl 1
theorem pB {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ag P v} (hP:PS u f ag P)
    (h:av u d P v = true):H u ag (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← d2 dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,fy];exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,ko dom];exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h];exact hP x hx
  · have e:=hP x hx;rw [Nat.eq_of_beq_eq_true h,gM dom] at e
    have e' := bx hu e;rwa [ch] at e'
theorem kl {u} {f:aT → aT} {aj ag p P} (o a b:Nat) (ho:fw u o = true) (hr:Reach u aj p ag) (hP:PS u f ag P)
    (ha:H u ag (RF f a)) (hb:H u ag (RF f b)) :
    ∃ az,Reach u aj (p + 1) az ∧ PS u f az P ∧ H u az (RF f (nb o a b)) ∧ ∀ v,H u ag v → H u az v:=by
  obtain ⟨e,he,heq⟩:=iy u o ho
  have hn:RF f (nb o a b) = dn e (RF f a) (RF f b):=by unfold RF;rw [iv,heq,hO,cP]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=d5 (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>bk _ (hP v hv),?_,fun v hv=>bk _ hv⟩
  rw [hn,e1];exact Or.inl (List.mem_cons_self ..)
theorem gP {u} {f:aT → aT} {ag P} (hP:PS u f ag P) (i:Nat):H u ag (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,fy⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem ig {u} {f:aT → aT} {aj} (cs:List (Nat × Nat × Nat)) {ag p P} (hr:Reach u aj p ag)
    (hP:PS u f ag P) : ∃ az,Reach u aj (p + cs.length) az ∧ PS u f az (gw u P cs):=by
  induction cs generalizing ag p P with
  | nil=>exact ⟨ag,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ az,Reach u aj (p + 1) az ∧ PS u f az (bif fw u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:fw u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>bk _ (hP v hv)⟩
      · obtain ⟨az,h1,h2,h3,_⟩:=kl c.1 _ _ ho hr hP (gP hP c.2.1) (gP hP c.2.2)
        refine ⟨az,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv];exact h3
    obtain ⟨az,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega];exact o1,o2⟩
abbrev bQ:=Nat × Nat × Nat × List Nat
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
def dx (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def fb (u:Bool) (k:Nat) (al:List Nat) (a b z:Nat) (ka kb:Bool) (c:bQ):Bool :=
  match co u c.1 c.2.2.2 al 0 with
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
theorem cR {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ag P} (hP:PS u f ag P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    H u ag (RF f v):=by
  have hp:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact pB dom hP (by unfold av;dsimp only;rw [hc,Bool.true_or])
  · have hm:cC u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← d2 dom v]
    unfold cC at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [gM dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=bx hn.1 got
      rwa [ch] at out
    · exact got
theorem cS {u} {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {ag P} (hP:PS u f ag P) :
    ∀ (l:List Nat) (acc s0:Nat),co u d P l acc = some s0 →
      (∀ v ∈ l,H u ag (RF f v)) ∧ acc + gh d l = s0
  | [],acc,s0,h=>by
    simp only [co,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [gh,Nat.add_zero];exact h⟩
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
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gh d vs)) = s0
          rw [hc];simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add];exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cS dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact cR dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (gh d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem lu {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    gh d l ≤ dZ (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,cj];exact Nat.add_le_add (iA dom v) ih
theorem ey {f:aT → aT} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (aA aT)) :
    dx d ka a + dZ l ≤ dZ (aI ka (RF f a) l):=by
  cases ka
  · simp only [dx,aI,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (iA dom a) _
theorem gR (f:aT → aT) (al:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((bD al a b z ka kb).map ai).map (ah f) =
      RF f z :: aI ka (RF f a) (aI kb (RF f b) (al.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [bD,aI,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def kq (u:Bool) (_R:List Nat) (T:Nat) (c:bQ):Prop :=
  ∃ (f:aT → aT) (aj:List aK) (ag:List (aA aT)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬ao (ah f (ai (W T))) ∧ Reach u (aj.map ai) c.2.2.1 ag ∧ PS u f ag c.2.2.2 ∧
    ∀ p ag,Reach u (aj.map ai) p ag → H u ag (ah f (ai (W T))) → c.2.1 ≤ p
theorem h6 {u R T c k al a b o ka kb} (hc:kq u R T c) (ho:fw u o = true)
    (nd:(bD al a b (nb o a b) ka kb).Nodup)
    (h:fb u k al a b (nb o a b) ka kb c = true) :
    an u (W T) k (bD al a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,aj,ag,dom,nc,hr,hP,lo⟩:=hc
  unfold fb at h
  cases hr0:co u c.1 c.2.2.2 al 0 with
  | none=>rw [hr0] at h;exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h;dsimp only at h
    obtain ⟨h1,hs0⟩:=cS dom hP al 0 s0 hr0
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
        (gh c.1 al + cn c.1 (nb o a b)) + (dx c.1 ka a + dx c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = dx c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = dx c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3];omega
    have key : ∃ q bank',Reach u (aj.map ai) q bank' ∧ PS u f bank' c.2.2.2 ∧ H u bank' (RF f (nb o a b)) ∧
        (∀ v,H u ag v → H u bank' v) ∧
        k + q < c.2.1 + ((gh c.1 al + cn c.1 (nb o a b)) + (dx c.1 ka a + dx c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨az,n1,n2,n3,n4⟩:=kl o a b ho hr hP (cR dom hP ha') (cR dom hP hb')
        refine ⟨_,az,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,ag,hr,hP,cR dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:el u bank' (((bD al a b (nb o a b) ka kb).map ai).map (ah f)):=by
      rw [gR]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ aI kb (RF f b) (al.map (RF f)),H u bank' v:=by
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
    have cV:=d0 f (fK run _ nd rfl) nc r1 supp lo
    rw [gR,cj] at cV
    have m1:=ey dom ka a (aI kb (RF f b) (al.map (RF f)))
    have m2:=ey dom kb b (al.map (RF f))
    have m3:=lu dom al
    have m4:=iA dom (nb o a b)
    omega
def aw (u:Bool) (Z:List X) (c:Nat × List (Nat × Nat × Nat)):bQ :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(gw u (fJ s.1 s.2.2.1) c.2).map (cC u s.1))
theorem fc {u d} {f:aT → aT} {ag P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP:PS u f ag P):PS u f ag (P.map (cC u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cC
  dsimp only
  split
  · rename_i hn
    rw [gM dom]
    simp only [Bool.and_eq_true] at hn
    exact bx hn.1 (hP x hx)
  · exact hP x hx
theorem ad {u R T} {Z:List X} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,cB u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (aw u Z),kq u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];exact List.getElem_mem hi
  obtain ⟨⟨f,aj,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (aj.map ai) (fJ (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [d2 dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨ag,b1,b2⟩:=ig q.2 (Reach.start (u:=u) (aj:=aj.map ai)) ps
  exact ⟨f,aj,ag,dom,nc,by simpa only [aw,Nat.zero_add] using b1,
    by simpa only [aw] using fc dom b2,lo⟩
def bu (f:aT → aT) (a:aK):=bK fun r=>bit (f r) a
theorem aZ (f:aT → aT) (a:aK) (r:aT):bit r (bu f a) = bit (f r) a:=bi _ _
theorem gK (f:aT → aT) (d:Nat) (a b:aK):bu f (bz d a b) = bz d (bu f a) (bu f b):=by
  apply aY;intro r;simp only [aZ,bX]
theorem gL (f:aT → aT) (onto:Function.Surjective f):Function.Injective (bu f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [aZ,aZ,hr] at he
  exact he
theorem du (f:aT → aT):bu f zero = zero ∧ bu f dj = dj:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (aZ f zero ⟨j,hj⟩).trans ((ba _).trans (ba ⟨j,hj⟩).symm)
  · exact (aZ f dj ⟨j,hj⟩).trans ((bo _).trans (bo ⟨j,hj⟩).symm)
theorem fL {u T k S} (h:Live u T k S) (f:aT → aT) (onto:Function.Surjective f) :
    Live u (bu f T) k (S.image (bu f)):=by
  have inj:=gL f onto
  obtain ⟨fz,fo⟩:=du f
  have pp (v) (p:aJ v):aJ (bu f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton];exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:bu f (bz d a b) ∉ (insert a (insert b U)).image (bu f):=by
      intro hm;obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm;exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,gK] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def ku:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def kv:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def pC:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def di:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def cl (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (pC i)) (Nat.land v (ku i) <<< di i)) (Nat.land v (kv i) >>> di i)
def hS (i:Nat) (r:aT):aT :=
  if (ku i).testBit r.val then Fin.ofNat 64 (r.val + di i) else
    if (kv i).testBit r.val then Fin.ofNat 64 (r.val - di i) else r
def eZ (i:Nat) (r:aT):Prop :=
  ((pC i).testBit r.val = true ∧ (hS i r).val = r.val ∧ (decide (di i ≤ r.val) && (ku i).testBit (r.val - di i)) = false ∧ (kv i).testBit (di i + r.val) = false) ∨
  ((pC i).testBit r.val = false ∧ di i ≤ r.val ∧ (hS i r).val = r.val - di i ∧ (ku i).testBit (r.val - di i) = true ∧ (kv i).testBit (di i + r.val) = false) ∨
  ((pC i).testBit r.val = false ∧ (hS i r).val = di i + r.val ∧ (decide (di i ≤ r.val) && (ku i).testBit (r.val - di i)) = false ∧ (kv i).testBit (di i + r.val) = true)
theorem cT : ∀ (i:Fin 5) (r:aT),eZ i.val r ∧ hS i.val (hS i.val r) = r:=by
  unfold eZ;decide +kernel
theorem d3 (i:Nat) (hi:i < 5) (v:Nat):W (cl i v) = bu (hS i) (W v):=by
  apply aY;intro r;rw [aB,aZ,aB]
  have e:(cl i v).testBit r.val = (((v.testBit r.val && (pC i).testBit r.val) ||
      (decide (di i ≤ r.val) && (v.testBit (r.val - di i) && (ku i).testBit (r.val - di i)))) ||
      (v.testBit (di i + r.val) && (kv i).testBit (di i + r.val))):=by
    have s1:((Nat.land v (ku i) <<< di i).testBit r.val) =
        (decide (di i ≤ r.val) && (Nat.land v (ku i)).testBit (r.val - di i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (ku i))
    have s2:((Nat.land v (kv i) >>> di i).testBit r.val) =
        (Nat.land v (kv i)).testBit (di i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (kv i))
    unfold cl;rw [bB,bB,s1,s2,aE,aE,aE]
  rw [e]
  rcases (cT ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (hS i r).val = r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (di i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3];simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (hS i r).val = r.val - di i at h3;rw [h3];simp only [] at h1 h2 h4 h5;rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (hS i r).val = di i + r.val at h2;rw [h2];simp only [] at h1 h3 h4;rw [h1,h4]
    cases hd:decide (di i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3];simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def bG (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>cl i v) v
theorem eU : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (bG l a) = W (bG l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (cl i a) = W (cl i b):=eU l hl' h
    rw [d3 i hi a,d3 i hi b] at e
    apply aY;intro r
    have e' := congrArg (bit (hS i r)) e
    rw [aZ,aZ,(cT ⟨i,hi⟩ r).2] at e'
    exact e'
def gi (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (bG l T) T
theorem gG {u T k} (l:List Nat) (hT:gi T l = true) (s:List Nat)
    (h:an u (W T) k ((s.map (bG l)).map W).toFinset):an u (W T) k (s.map W).toFinset:=by
  simp only [gi,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:an u (W (bG l T)) k ((s.map (bG l)).map W).toFinset),
      an u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs;rw [show (s.map (bG [])) = s from List.map_id s] at hs;exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs' : an u (W (cl i T)) k ((s.map (cl i)).map W).toFinset:=by
        apply ih hl' (cl i T) (s.map (cl i))
        have e1:(s.map (cl i)).map (bG l) = s.map (bG (i :: l)):=by rw [List.map_map];rfl
        have e2:bG l (cl i T) = bG (i :: l) T:=rfl
        rw [e1,e2];exact h
      intro k' hk run
      have onto:Function.Surjective (hS i):=fun r=>⟨hS i r,(cT ⟨i,hi⟩ r).2⟩
      have r2:=fL run (hS i) onto
      rw [← d3 i hi T] at r2
      apply hs' k' hk
      have e:((s.map (cl i)).map W).toFinset = (s.map W).toFinset.image (bu (hS i)):=by
        ext v;simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,d3 i hi]
      rw [e];exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2];exact h
abbrev r7:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev iu:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def bE (q:r7):iu :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def pD (T:Nat) (q:r7):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  fB T q.1 && fB T q.2.2.2.1 && fB T q.2.2.2.2.2 &&
  !(fB T q.2.1) && !(fB T q.2.2.1) && !(fB T q.2.2.2.2.1)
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
theorem d4 (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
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
  have he:=d4 b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem dU {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem e8 {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq;intro i
  rw [aE,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem dV {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← e8 hv]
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
def aW (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (aW N m) (Nat.pow 2 N))
theorem c9 (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (aW N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [aW,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=c9 N m x hx
    change x * (1 + aW N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (aW N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * aW N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + aW N m * x * 2 ^ N < 2 ^ N + aW N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = aW N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * aW N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (aW N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem da (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (aW N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (aW N (m + 1)) = 2 ^ N * Nat.mul x (aW N m) + x:=by
      change x * (1 + aW N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (aW N m)]
      rw [Nat.mul_comm (aW N m) x,Nat.mul_comm (x * aW N m) (2 ^ N)]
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
def bt (bV bd:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fC w m then bV else 0) (Nat.mul (bt bV bd w ms) bd)
theorem gd (N w:Nat) : ∀ P:List Nat,
    bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,bt,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=gd N w ps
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
theorem ge (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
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
      have iD:i' * N + N + j - N = i' * N + j:=by omega
      rw [iD]
      exact ge N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi;exact hi) hj
def aC (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif fC w m then 1 else 0) (Nat.mul (aC w ms) 2)
theorem cv (w:Nat) : ∀ Q:List Nat,aC w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,aC,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=cv w qs
    simp only [List.map_cons,aC,List.length_cons,Nat.pow_succ,cc]
    change ((bif w.testBit q then 1 else 0) ||| (aC w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ];exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem dT (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (aC w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,aC,bB,cc]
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
      exact dT w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj;exact hj)
theorem d8 {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    an uB (W T) k (l.map W).toFinset:=by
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
      (by rw [aB];exact hpi.2) (by rw [aB];exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [aB] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx;exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=bJ run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [aB,aB,hpi.2,hqj.2];decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne';rw [aB,aB];exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def dr:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (dr fuel mid (xs.take mid)) (dr fuel (Nat.sub n mid) (xs.drop mid))
def bw (l:List α):Index α:=dr 16 l.length l
def cY:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>r0 xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then cY l i else cY r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem cK {fD:Index α} {i:Nat} {x:α} (h:cY fD i = some x) :
    x ∈ Index.flatten fD:=by
  induction fD generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact fv h
    | inr mid =>
      simp only [cY] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
abbrev Tabs:=List bQ × List r7 × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List bQ:=t.1
def Tabs.kws (t:Tabs):List r7:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def fe (u:Bool) (k n0 n1 nl:Nat) (cuts:Index bQ) (_kwms:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (al:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match cY cuts i with
    | some c=>fb u k al a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match r0 perms (Nat.div d nl),cY nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=be al a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (bG l w) s))
    | _,_=>false
def aP:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match aP ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def cW (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bQ) (aO:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (I aG:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m aF) then some hs
  else match hs with
    | h :: hs' => if fe u k n0 n1 nl cuts aO perms nx (I ++ aG) a b z ka kb h then some hs' else none
    | []=>none
def aQ (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bQ) (aO:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z cL d1 au kz:Nat) (I aG hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor au kz
  match cW u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cL d1)) hs with
  | none=>none
  | some hs1 =>
  match cW u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z true false (Nat.lor m0 cL) hs1 with
  | none=>none
  | some hs2 =>
  match cW u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false true (Nat.lor m0 d1) hs2 with
  | none=>none
  | some hs3 =>
  cW u aF k rlen n0 n1 nl cuts aO perms nx I aG a b z false false m0 hs3
def bF (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bQ) (aO:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL b ub vb d1 au:Nat) (I aG hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bA || mem1 z0 s then some hs
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z0 cL d1 au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 bA || mem1 z1 s then some hs1
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z1 cL d1 au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 bA || mem1 z2 s then some hs2
      else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z2 cL d1 au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 bA || mem1 z3 s then some hs3
    else aQ true aF k rlen n0 n1 nl cuts aO perms nx a b z3 cL d1 au (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) I aG hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 bA || mem1 z0 s then some hs
      else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z0 cL d1 au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 bA || mem1 z1 s then some hs1
    else aQ false aF k rlen n0 n1 nl cuts aO perms nx a b z1 cL d1 au (Nat.land (Nat.lor ua ub) (Nat.land va vb)) I aG hs1
def gq (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bQ) (aO:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va cL:Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,d1) :: bs,_ :: aG,_ :: sfs,aR,hs =>
    let lr:=match sfs with | x :: _=>x | []=>0
    let au:=Nat.lor aR lr
    match bF u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL b ub vb d1 au I aG hs with
    | none=>none
    | some hs' => gq u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL (b :: I) bs aG sfs (Nat.lor aR d1) hs'
  | _,_,_,_,hs=>some hs
def ia (u:Bool) (aF k rlen n0 n1 nl:Nat) (cuts:Index bQ) (aO:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (I:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,cL) :: as,_ :: asWs,_ :: sfs,aR,hs =>
    match gq u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL I as asWs sfs aR hs with
    | none=>none
    | some hs' => ia u aF k rlen n0 n1 nl cuts aO perms nx s (a :: I) as asWs sfs (Nat.lor aR cL) hs'
  | _,_,_,_,hs=>some hs
def pF (u:Bool) (bV bd cp aF:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=bt bV bd w PM
  let vw:=Nat.mul (aC w QM) cp
  let vw' := bif u then vw else Nat.sub aF vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def ls (u:Bool) (T:Nat) (k n0 n1 nl bV bd cp aF:Nat) (PM QM:List Nat)
    (cuts:Index bQ) (aO:Index iu)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  if !(oA s && !(mem1 T s)) then none
  else
    let cQ:=s.map (pF u bV bd cp aF PM QM)
    ia u aF k (s.length - 2) n0 n1 nl cuts aO perms nx s [] cQ s (aP cQ) 0 hs
def ci (u:Bool) (T k n0 n1 nl bV bd cp aF:Nat) (PM QM:List Nat)
    (cuts:Index bQ) (aO:Index iu) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match ls u T k n0 n1 nl bV bd cp aF PM QM cuts aO perms nx s hs with
    | none=>false
    | some hs' => ci u T k n0 n1 nl bV bd cp aF PM QM cuts aO perms nx ss hs'
abbrev ap (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,kq u R T c) ∧ t.kws.all (pD T) = true ∧ t.perms.all (gi T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def em (T:Nat) (t:Tabs):Bool :=
  t.kws.all (pD T) && t.perms.all (gi T) &&
  t.mts.all (fun p=>Nat.blt p 64 && fB T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(fB T n))
theorem ak {u R T t} (hc : ∀ c ∈ t.cuts,kq u R T c) (h:em T t = true):ap u R T t:=by
  simp only [em,gN,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem gr {u R T t k az o al a b ja jb i} {ct:Index bQ} {nx:Index (List Nat)} (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ s ∈ az,an u (W T) k (s.map W).toFinset)
    (ho4:fw u o = true) (nk:(bD al a b (nb o a b) ja jb).Nodup)
    (_sub : ∀ x ∈ be al a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:fe u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx al a b (nb o a b) ja jb i = true) :
    an u (W T) k (bD al a b (nb o a b) ja jb).toFinset:=by
  unfold fe at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:r0 t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
    | none=>rw [hp1] at hi;exact Bool.noConfusion hi
    | some l =>
      cases hn1:cY nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) az.length) with
      | none=>rw [hp1,hn1] at hi;exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨dX,hall0⟩:=hi
        have hall : ∀ x ∈ be al a b (nb o a b) ja jb,mem1 (bG l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0;exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0;exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (fv hp1)
        have hlt5 : ∀ j ∈ l,j < 5:=by
          simp only [gi,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym;exact hsym.1
        rw [← d7]
        apply gG l hsym
        have iD:(((be al a b (nb o a b) ja jb).map (bG l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp:(((be al a b (nb o a b) ja jb).map (bG l)).map W).Nodup:=by
          have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (bG l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _;exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,eU l hlt5 he⟩
          exact hgen _ (ic nk)
        have hcard:(s.map W).toFinset.card ≤ (((be al a b (nb o a b) ja jb).map (bG l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true dX]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le iD hcard]
        exact hn s (hnx ▸ cK hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:cY ct i with
    | none=>rw [hg] at hi;exact Bool.noConfusion hi
    | some q=>rw [hg] at hi;exact h6 (ht.1 q (hct ▸ cK hg)) ho4 nk hi
def cU (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def aq (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem d9 (u:Bool) (P Q:List Nat):aq u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem aN {u P Q m1 m2 l1 l2} (h1:aq u P Q m1 l1) (h2:aq u P Q m2 l2) :
    aq u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [bB,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem bq {u P Q x} (hx:cU u P Q x):aq u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb;exact htb))
theorem lw (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aW Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    cU u P Q (w,bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (bt (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length;set N:=Q.length
  set uw:=bt (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (aC w (Q.map (Nat.pow 2))) (aW N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=gd N w P
  have hvw:vw < 2 ^ (M * N):=c9 N M (aC w (Q.map (Nat.pow 2))) (cv w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw' : vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall];exact dU
    · simp only [vw',hu,Bool.cond_true];exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=ge N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [da N M (aC w (Q.map (Nat.pow 2))) (cv w Q) i j hi hj,dT w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,dV hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte];exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,aE,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,cA,etu,etv']
    simp only [↓reduceIte]
theorem eY (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,cU u P Q x) →
    aq u P Q ((aP ws).headD 0) (ws.map Prod.fst)
  | [],_=>d9 u P Q
  | x :: xs,hxs=>by
    have ih:=eY u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem ea {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    aq u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb;exact eb))
theorem ff {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    aq u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ dU
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw;subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [aE,dV hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
  · rw [cA,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm;exact hm))
theorem bh (al:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((al ++ z :: aI ja a (aI jb b [])).map W).toFinset = (bD al a b z ja jb).toFinset:=by
  ext v;cases ja <;> cases jb <;> simp only [bD,aI,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem cX {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bQ} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {I aG hs hs' : List Nat} {extra:List Nat}
    (ht:ap u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,an u (W T0) k (sx.map W).toFinset)
    (ho4:fw u o = true) (nk:(bD (I ++ aG) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ be (I ++ aG) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (I ++ aG).length) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (hmc:aq u t.mts t.xts m ((I ++ aG) ++ extra))
    (hefin:(((I ++ aG) ++ extra).map W).toFinset = (bD (I ++ aG) a b (nb o a b) ja jb).toFinset)
    (hbr:cW u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
      I aG a b (nb o a b) ja jb m hs = some hs') :
    an u (W T0) k (bD (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  unfold cW at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:fe u k t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx (I ++ aG) a b (nb o a b) ja jb h
      · rw [hi] at hbr;cases hbr
      · exact gr ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso;rw [Nat.blt_eq] at hsz;change k < s.length - 2 + (bl ja + bl jb) at hsz;rw [rlen_eq] at hsz;omega
    · rw [← hefin];exact d8 ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem e9 {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bQ} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {cL d1 au kz:Nat} {I aG hs hs' : List Nat}
    (ht:ap u R T0 t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,an u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s)
    (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:aq u t.mts t.xts au (I ++ aG))
    (hka:aq u t.mts t.xts cL [a]) (hkb:aq u t.mts t.xts d1 [b])
    (hkz:aq u t.mts t.xts kz [nb o a b])
    (hchk:aQ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
      a b (nb o a b) cL d1 au kz I aG hs = some hs') :
    an u (W T0) k (bD (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:fw u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [fw,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (I ++ aG)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(bD (I ++ aG) a b z ja jb).Nodup:=by
    have n1:=cD jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ aI jb (W b) ((I ++ aG).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [aI,ite_true,List.mem_cons,not_or];exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,cD ja _ _ n1 n2⟩
    intro hm;apply hfresh
    have sub:W z ∈ (a :: b :: (I ++ aG)).map W:=by
      rcases c8 hm with h | h
      · rw [h];exact List.mem_cons_self ..
      · rcases c8 h with h | h
        · rw [h];exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ be (I ++ aG) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases gu hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
  set aO:=bw (t.kws.map bE)
  set m0:=Nat.lor au kz
  cases h1:cW u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true true (Nat.lor m0 (Nat.lor cL d1)) hs with
  | none=>rw [h1] at hchk;cases hchk
  | some hs1 =>
    rw [h1] at hchk;dsimp only at hchk
    cases h2:cW u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z true false (Nat.lor m0 cL) hs1 with
    | none=>rw [h2] at hchk;cases hchk
    | some hs2 =>
      rw [h2] at hchk;dsimp only at hchk
      cases h3:cW u aF k (s.length - 2) n0 n1 nl cuts aO t.perms nx I aG a b z false true (Nat.lor m0 d1) hs2 with
      | none=>rw [h3] at hchk;cases hchk
      | some hs3 =>
        rw [h3] at hchk;dsimp only at hchk
        cases ja <;> cases jb
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (aN hkR hkz) (bh (I ++ aG) a b z false false) hchk
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hkb;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z false true) h3
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) hka;rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true false) h2
        · exact cX ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=aN (aN hkR hkz) (aN hka hkb);rwa [List.append_assoc] at h) (bh (I ++ aG) a b z true true) h1
theorem gf {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {az:List (List Nat)} {ct:Index bQ} {nx:Index (List Nat)} {s:List Nat} {a ua va cL b ub vb d1 au o:Nat} {ja jb:Bool}
    {I aG hs hs_out:List Nat}
    (ht:ap u R T t) (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az) (hn : ∀ sx ∈ az,an u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:aL u o)
    (hperm:(a :: b :: (I ++ aG)).Perm s) (hfit:(I ++ aG).length + (bl ja + bl jb) ≤ k)
    (ha:cU u t.mts t.xts (a,ua,va,cL)) (hb:cU u t.mts t.xts (b,ub,vb,d1))
    (hkR:aq u t.mts t.xts au (I ++ aG))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ dj)
    (hpk:bF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
      s a ua va cL b ub vb d1 au I aG hs = some hs_out) :
    an u (W T) k (bD (I ++ aG) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    e9 ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (bq ha) (bq hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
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
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
          a b (Nat.land a b) cL d1 au (Nat.land (Nat.land ua ub) (Nat.lor va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=ea (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [aE,aE,bB,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [aE,aE];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=bj hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bA || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=ea (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [aE,bB,aE,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [bB,bB];cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s then some hs
        else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
          a b (Nat.land a b) cL d1 au (Nat.xor (Nat.land ua ub) (Nat.land va vb)) I aG hs) with
    | none=>rw [hr0] at hpk;cases hpk
    | some hs1 =>
      rw [hr0] at hpk;dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bA || mem1 (Nat.lor a b) s then some hs1
          else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
            a b (Nat.lor a b) cL d1 au (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) I aG hs1) with
      | none=>rw [hr1] at hpk;cases hpk
      | some hs2 =>
        rw [hr1] at hpk;dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bA || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else aQ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) cL d1 au (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) I aG hs2) with
        | none=>rw [hr2] at hpk;cases hpk
        | some hs3 =>
          rw [hr2] at hpk;dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) bA || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=ff (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [aE,aE];exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) bA || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=ff (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only;rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [bB,bB];exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) bA || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=ff (u:=true) (z:=nb 2 a b) (@bZ ua ub _ ha.1) (@bZ va vb _ ha.2.1) (fun i j hi hj=>by
              rw [bH,bH,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [cA,aE,cA,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=bj hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) bA || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=ff (u:=true) (z:=nb 3 a b) (@bZ ub ua _ hb.1) (@bZ vb va _ hb.2.1) (fun i j hi hj=>by
              rw [bH,bH,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [cA,aE,cA,aE]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem gQ {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bQ} {aO:Index iu}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va cL:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cU u P Q x) → aq u P Q aR I →
    gq u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
      aq u P Q au (pW ++ bW) ∧
      bF u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL w.1 w.2.1 w.2.2.1 w.2.2.2 au pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw;cases hw
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cU u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,cU u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=eY u P Q tl htl
      unfold gq at hgo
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
        have hsf_cov:aq u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf;exact hsuf
        have hkR:=aN hkP hsf_cov
        cases hpk_eq:bF u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor aR sf) I tlWs hs with
        | none=>rw [hpk_eq] at hgo;cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo;dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨I,tlWs,Nat.lor aR sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons];exact List.perm_middle.symm
            · rw [htlWs];exact hkR
          · have hkP' : aq u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : gq u aF k rlen n0 n1 nl cuts aO perms nx s a ua va cL (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by
              rw [hst];exact hgo
            obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,au,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem kt {u:Bool} {aF k rlen n0 n1 nl:Nat} {cuts:Index bQ} {aO:Index iu}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs I:List Nat) (aR:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,cU u P Q x) → aq u P Q aR I →
    ia u aF k rlen n0 n1 nl cuts aO perms nx s I ws wsWs (aP ws) aR hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        aq u P Q au (pW ++ bW) ∧
        bF u aF k rlen n0 n1 nl cuts aO perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 au pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (au:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (I ++ ws.map Prod.fst) ∧
        aq u P Q au (pW ++ bW) ∧
        bF u aF k rlen n0 n1 nl cuts aO perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 au pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx;cases hx
  | cons hd tl ih =>
    intro wsWs I aR hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:cU u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,cU u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold ia at hgo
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
        cases hbk0:gq u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (sf :: sfs) aR hs with
        | none=>rw [hbk0] at hgo;cases hgo
        | some hs1 =>
          rw [hbk0] at hgo;dsimp only at hgo
          have hbk:gq u aF k rlen n0 n1 nl cuts aO perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 I tl tlWs (aP tl) aR hs = some hs1:=by
            rw [hst];exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gQ tl tlWs I aR hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,au,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · obtain ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩:=gQ tl tlWs I aR hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,au,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons];exact List.perm_middle.symm
          · have hkP' : aq u P Q (Nat.lor aR hd.2.2.2) (hd.1 :: I):=by
              have hc:=aN (bq hhd) hkP
              rwa [show Nat.lor hd.2.2.2 aR = Nat.lor aR hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ia u aF k rlen n0 n1 nl cuts aO perms nx s (hd.1 :: I) tl tlWs (aP tl) (Nat.lor aR hd.2.2.2) hs1 = some hs_out:=by rw [hst];exact hgo
            have res:=ih tlWs (hd.1 :: I) (Nat.lor aR hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: I) ++ tl.map Prod.fst).Perm (I ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons];exact List.perm_middle.symm
            rcases res with ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,au,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,au,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem pz {u R T E t k az s hs hs_out} {ct:Index bQ} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,an u (W T) k (sx.map W).toFinset)
    (h:ls u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bw (t.kws.map bE)) t.perms nx s hs = some hs_out) :
    an u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=bO hB
  unfold ls at h
  dsimp only at h
  cases hpre:oA s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h;cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=hY ha
    have lt:=(iw ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm;obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=ly (lt x hx) b.1 e;subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this;exact Bool.noConfusion this
    let cQ:=s.map (pF u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (aW t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:cQ.map Prod.fst = s:=by
      rw [List.map_map];exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ cQ,cU u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact lw u t.mts t.xts (lt w hw)
    apply h7 ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop dX
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ cQ,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ cQ,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc];exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo' : ia u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
        s [] cQ s (aP cQ) 0 hs = some hs_out:=by rw [← allM_eq];exact h
    have hpairs:=kt cQ s [] 0 hs hs_out hfst.symm hwinfo (d9 u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb},
        cU u t.mts t.xts (p1,u1,v1,k1) → cU u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        aq u t.mts t.xts au (pW ++ bW) →
        bF u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) az.length ct (bw (t.kws.map bE)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 au pW bW hs' = some hs_r →
        aL u o → W (nb o p1 p2) = bz d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        an u (W T) k (bD (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW au hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact gf ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,au,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,au,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=dX;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (iv d a c) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bD (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold bc bD;rw [iv];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e];exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a);simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c);simp only [List.erase_cons_head] at e2;exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=dX;unfold bc at h
        cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=h8 hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [iv];exact (fF hd _ _).symm) fits
      have e:(bc (s.map W) (W a) (W c) d ka kb).toFinset = (bD (pW ++ bW) c a (nb (dp d) c a) kb ka).toFinset:=by
        unfold bc bD;rw [iv,fF hd];ext v;cases ka <;> cases kb <;> simp only [aI,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e];exact r
theorem c7 {u R T E t k az} {ct:Index bQ} {nx:Index (List Nat)} (hB:bn T R E = true) (ht:ap u R T t)
    (hct:(Index.flatten ct) = t.cuts) (hnx:(Index.flatten nx) = az)
    (hn : ∀ sx ∈ az,an u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    ci u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (bw (t.kws.map bE)) t.perms nx Ws hs = true →
    dl u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold ci at hl
    cases h1:ls u T k t.cuts.length (t.cuts.length + t.kws.length) az.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (aW t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (bw (t.kws.map bE)) t.perms nx s hs with
    | none=>rw [h1] at hl;cases hl
    | some hs' =>
      rw [h1] at hl;dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact pz hB ht hct hnx hn h1
      · exact c7 hB ht hct hnx hn ss hs' hl st hst
def iz (t:Tabs) (n0 n1 bV M N bd cp aF:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq bd (Nat.pow 2 t.xts.length) &&
  Nat.beq bV (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq cp (aW t.xts.length t.mts.length) &&
  Nat.beq aF (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def e6 (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 bV M N bd cp aF:Nat) (PM QM:List Nat) (cuts:Index bQ) (aO:Index iu):Prop :=
  bn T R E = true ∧ ap u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  bd = Nat.pow 2 t.xts.length ∧
  bV = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  cp = aW t.xts.length t.mts.length ∧
  aF = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ aO = bw (t.kws.map bE)
theorem O {u R T E t n0 n1 bV M N bd cp aF PM QM cuts} (hB:bn T R E = true) (ht:ap u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:iz t n0 n1 bV M N bd cp aF PM QM = true) :
    e6 u R T E t n0 n1 bV M N bd cp aF PM QM cuts (bw (t.kws.map bE)):=by
  simp only [iz,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem dY {u R T E t k az Wpart n0 n1 nl bV M N bd cp aF PM QM cuts aO} {nx:Index (List Nat)}
    (hs:List Nat) (hC:e6 u R T E t n0 n1 bV M N bd cp aF PM QM cuts aO)
    (hI:dl u T k az) (hnl:nl = az.length) (hnx:(Index.flatten nx) = az)
    (h:ci u T k n0 n1 nl bV bd cp aF PM QM cuts aO t.perms nx Wpart hs = true) :
    dl u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact c7 hB ht ecuts hnx hI Wpart hs h
def lz (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def lm (T:Nat):Nat:=if T.testBit 0 then T ^^^ bA else T
def ay:List aK:=bg [0,1,2,3,4,5]
def cf (r:aT) (i:Fin 6):Bool:=bit r (ay.getD i.val zero)
theorem lv:List.ofFn (fun i:Fin 6=>ay.getD i.val zero) = ay:=rfl
theorem lq (r:aT):List.ofFn (cf r) = ay.map (bit r):=by rw [← lv,List.map_ofFn];rfl
theorem kp : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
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
theorem eX (r:aT) (i:Fin 6):cf r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (aB r (xN 0)).trans (e5 0 r)
  | ⟨1,_⟩=>exact (aB r (xN 1)).trans (e5 1 r)
  | ⟨2,_⟩=>exact (aB r (xN 2)).trans (e5 2 r)
  | ⟨3,_⟩=>exact (aB r (xN 3)).trans (e5 3 r)
  | ⟨4,_⟩=>exact (aB r (xN 4)).trans (e5 4 r)
  | ⟨5,_⟩=>exact (aB r (xN 5)).trans (e5 5 r)
theorem ir (r:aT):PEqualNP.MetaComplexity.tableIndex (cf r) = r.val:=by
  have he:cf r = fun i:Fin 6=>r.val.testBit i.val:=funext (eX r)
  rw [he];exact kp r
theorem gk (T:Nat) : ∀ r:aT,bit r (W T) = lz T (cf r):=by
  intro r;rw [aB];simp only [lz,ir]
theorem hU (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:aT) :
    bit r ((bM C.gates ay).getD i zero) = (C.wires (List.ofFn (cf r))).getD i false:=by
  rw [← ix,fd _ _ _ (fun g hg=>(h g hg).1),lq];rfl
def hR (b0 b1 b2 b3 b4 b5:Bool):aT :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem fA (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    cf (hR b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [eX]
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
theorem gg (x:Fin 6 → Bool) :
    cf (hR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i;rw [fA]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem gl {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((bM C.gates ay).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lz T x:=by
  have heq' : (bM C.gates ay).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← gg x]
  change (C.wires (List.ofFn (cf (hR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← hU C h C.output (hR (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',gk]
theorem km {T_raw:Nat} {E} (hB:bn (if T_raw.testBit 0 then T_raw ^^^ bA else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,aV g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = lz T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !aV g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ bA else T_raw)) k ay.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ bA else T_raw
  have b:=bO hB
  have goalEq:(bM C.gates ay).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq;intro j hj;let r:aT:=⟨j,hj⟩
    exact (hU C legal C.output r).trans ((computes (cf r)).trans (gk T_raw r).symm)
  have hnorm:cr u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(aB 0 T_raw).trans hb0
      rw [ht,gF hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0];exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ bA:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(aB 0 T_raw).trans hb0
      rw [ht];unfold cr;simp only [hbw,Bool.true_and,ite_true]
      apply aY;intro r;rw [cm,aB,aB]
      have hfr:bA.testBit r.val = true:=by have:=r.isLt;revert r;decide +kernel
      rw [Nat.testBit_xor,hfr];cases T_raw.testBit r.val <;> rfl
  have out:=cZ (u:=u) (bM C.gates ay) C.output
  unfold cH at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=ks (u:=u) C.gates ay legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold ay at sub
  rw [hK b.2.2.2.1] at sub
  have eq:S = ay.toFinset:=by
    ext a;constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha;obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha);exact dh run ay a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem iB {u:Bool} {T L:Nat} {E} (hB:bn T [0,1,2,3,4,5] E = true) (low:hX u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k ay.toFinset:=by
  intro k small run
  have nd:ay.Nodup:=(bO hB).2.2.1
  have steps:=fK run ay nd rfl
  obtain ⟨q,ag,built,hit,_⟩:=dw (bR (bO hB).2.2.2.2.2) steps (ay.map ai) Reach.start (fun _ h=>Or.inl h)
  have cV:=low q ag built hit
  omega
theorem h9 (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq];rintro h1 _ ⟨i,hi,rfl⟩;exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq];rintro ⟨_,⟨i,hi,rfl⟩,h1⟩;exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem bC (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (dX:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,dX]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=dX ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne;rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega)] at hj;exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [dX,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact h9 g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ck (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,aV g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [aV,h,Bool.true_eq_false] at this
private lemma dW (gs:List Gate) (h:gs.countP aV = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ aV g = true ∧
      (∀ x ∈ pre,aV x = false) ∧ (∀ x ∈ post,aV x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h;exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:aV g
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
      have hz0:gs.countP aV = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:aV x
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
private lemma ec {wa wb:List Bool} {va vb:Bool} (dX:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=dX ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil];omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [dX,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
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
private lemma fa (gs:List Gate) :
    gs.countP aV + gs.countP (fun q => !aV q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases aV g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def oy (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem dv {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (lm T) Tp = true)
    (hnm:oy T p0 p1 p2 p3 = true)
    (hB:bn Tp [0,1,2,3,4,5] E = true)
    (hf:hX true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lz T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ bA else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB' : bn (if T.testBit 0 then T ^^^ bA else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [oy,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP aV:=by
    by_contra hlt2
    have hle1:C.gates.countP aV ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct];unfold lz;have:=kp ⟨p,hp⟩;simp only at this;rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP aV) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,aV g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        bC C.gates (ck C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (cE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
    · have h1:C.gates.countP aV = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=dW C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [aV,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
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
        have hstep23:=ec l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply bC post (ck post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2];exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=ce g hgop hpre01 hv1
        have hstep01:=ec l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply bC post (ck post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0];exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0;rw [hw] at hq0;exact Bool.noConfusion hq0
  have hsum:=fa C.gates
  have lt:C.gates.countP (fun q => !aV q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=km hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact iB hB hf k (by omega) (hTpEq ▸ run)
def d6 (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: d6 base n (Nat.div w base)
def ib (base r5:Nat) (r6:List Nat):List Nat :=
  r6.flatMap (d6 base r5)
def fg (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def cu (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else fB (xN (Nat.sub (Nat.div c 2) 1)) r ^^ fB c 0
def fh (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if cu (fg m i) r then Nat.pow 2 i else 0)) 0) 64

def dz (R:List Nat) (T:Nat) (R' : List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=fg m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>fB (xN i) (fh m r) == cu c r)) &&
  (List.range 64).all (fun r=>let q:=fh m r;fB d q && ((fB T q ^^ fl) == fB G r))
theorem ae {R T R' E' G d k vs m fl} (b:bn G R' E' = true) (lo:hX true R' G k)
    (h:dz R T R' G d vs m fl = true):cB true R T (d,k,vs,fl):=by
  have bp:=bO b
  simp only [dz,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,gN] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:aT → aT:=fun r=>⟨fh m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:aT):bit (f r) (W d) = true:=(aB _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ bg R,H true ((bg R').map ai) (ah f (ai a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=fg m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = cu c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [aB]
      exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad;cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:H true ((bg R').map ai) (ai (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:ah f (ai (W (xN i))) = fun r=>bit r (W (xN j)) ^^ fB c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ fB c 0)
        rw [aB,aB]
        exact (he r.val r.isLt).trans (by simp only [cu,hc,Bool.cond_false,j,gN])
      rw [e]
      cases hp:fB c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact bx rfl av
  have e:ah f (ai (W T)) = if fl then fE (ai (W G)) else ai (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [aB]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (aB _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (fh m r.val) = !(bit r (W G))
      rw [aB,← hr,Bool.not_not]
  refine ⟨⟨f,bg R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact bR bp.2.2.2.2.2
    · intro hc
      apply bR bp.2.2.2.2.2
      rw [← ch (ai (W G))]
      exact bN hc
  · rw [e]
    cases fl
    · exact lo
    · intro p ag hp ha
      change H true ag (fE (ai (W G))) at ha
      have hh:=bx rfl ha
      rw [ch] at hh
      exact lo p ag hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=ib b n ws
def WX (len b n:Nat) (ws:List Nat):Index Nat :=
  bw ((U b n ws).take len)
def gp (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let al:=Nat.div w base
    let gates:=(d6 256 count al).map gp
    (Nat.div head 8,gates) :: JC base fuel (Nat.div al (Nat.pow 256 count))
def en (dict:Index Nat) (cV:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x cV then en dict cV xs ((cY dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: en dict cV xs ((row.take (Nat.sub x cV)).reverse)
def F (dict:Index Nat) (cV:Nat) (ws:List Nat):List (List Nat) :=
  en dict cV ws []
abbrev L:=dl true
abbrev B := @Index.leaf (List Nat)
abbrev Z:=gn true
theorem S {T R E t n0 n1 bV M N bd cp aF PM QM cuts aO k py nl} {nx:Index (List Nat)}
    (hc:e6 true R T E t n0 n1 bV M N bd cp aF PM QM cuts aO)
    (hp:L T k py) (hn:nl = py.length) (hx:Index.flatten nx = py)
    (d:List (List Nat)) (hs:List Nat)
    (h:ci true T k n0 n1 nl bV bd cp aF PM QM cuts aO t.perms nx d hs = true) :
    L T (k + 1) d :=
  dY hs hc hp hn hx h
abbrev bU:=BinaryTree (Option Nat)
abbrev V (value:Nat):bU := .node (some value) .nil .nil
abbrev J (left right:bU):bU := .node none left right
def dm:Nat → Nat → List Nat → List bU → bU
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let al:=Nat.div w 2
    if Nat.beq (Nat.mod w 2) 0 then
      match xs with
      | x :: more=>dm fuel al more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>dm fuel al xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):bU :=
  dm len shape (U b n ws) []
def ek:bU → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then ek l (Nat.div w 2) else ek r (Nat.div w 2)
def dt (fD:bU) (escape b:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,al):=ek fD w
      if Nat.beq v escape then Nat.mod al b :: dt fD escape b fuel (Nat.div al b)
      else v :: dt fD escape b fuel al
def Y (fD:bU) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (dt fD escape b 512)
abbrev A R T (ss:List X) := ∀ s ∈ ss,cB true R T s
theorem aU {R T}:A R T []:=fun _ h=>by cases h
theorem af {R T s ss} (h:cB true R T s) (hs:A R T ss) :
    A R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem hV {R T a b} (ha:A R T a) (hb:A R T b) :
    A R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=bn T R E = true
abbrev Lo R T k:=hX true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  e6 true R T E t q q (2 ^ n - 1) p n (2 ^ n) (aW n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def ac (z:List X):Index (Nat × List (Nat × Nat × Nat)) → Index bQ
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (aw true z))
  | .node (.inr k) l r=>Index.branch k (ac z l) (ac z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem D (z b):Index.flatten (ac z b) = (Index.flatten b).map (aw true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [ac,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:Index Nat:=WX 45 18446744073709551616 32 [0xf000f000f000f000eeeeeeeeeeeeeeeeeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0dcdcdcdcdcdcdcdccf00cf00cf00cf00ccfcccfcccfcccfccccccccccccccccccccccccc00000000ccc0ccc0ccc0ccc0cc00cc00cc00cc00c0c0c0c0c0c0c0c0b0b0b0b0b0b0b0b0aaaaaaaaaaaaaaaaaaa0aaa0aaa0aaa0a2a2a2a2a2a2a2a2a0a0a0a0a0a0a0a0888888888888888850505050505050504444444444444444330033003300330030f030f030f030f0303030303030303022222222222222220f0c0f0c0f0c0f0c0f000f000f000f000ccc0ccc0ccc0ccc0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a00f000f000f000f000cc00cc00cc00cc,0xffffffff00000000ffff0000ffff0000fff0fff0fff0fff0ffccffccffccffccff30ff30ff30ff30ff00ff00ff00ff00fcfcfcfcfcfcfcfcfcf0fcf0fcf0fcf0fcccfcccfcccfcccfafafafafafafafaf2f2f2f2f2f2f2f2f0f0f0f0f0f0f0f0f0c0f0c0f0c0f0c0]
def gx:=0xacacacacacacacac
def iF:List Nat:=[0,1,2]
def pH:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem iE:Bp gx iF pH:=by decide +kernel
def oC:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kx:A iF gx oC :=
  aU
def pG:=(BC [])
def r8:=ac oC pG
def pI:Tabs:=((Index.flatten pG).map (aw true oC),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pJ:ap true iF gx pI :=
  ak (ad kx (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oD:Cf iF gx pH pI 0 4 4 r8:=O iE pJ (D _ _) (by decide +kernel)
def pK:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oB:Lo iF gx 3:=by
  have f2:=S oD (nx:=B []) (nl:=0) (Z gx 1) rfl rfl
  have q2:L gx 2 pK:=(f2 pK (U 2 512 []) (by decide +kernel))
  exact ab iE q2 (by decide +kernel)
def gy:=0xa8cca8cca8cca8cc
def jc:List Nat:=[0,1,2,3]
def qa:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
theorem oO:Bp gy jc qa:=by decide +kernel
def oP:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kH:A jc gy oP :=
  aU
def p9:=(BC [])
def sd:=ac oP p9
def qb:Tabs:=((Index.flatten p9).map (aw true oP),[],[],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qc:ap true jc gy qb :=
  ak (ad kH (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oQ:Cf jc gy qa qb 0 7 9 sd:=O oO qc (D _ _) (by decide +kernel)
def qd:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sb:Lo jc gy 4:=by
  have f3:=S oQ (nx:=B []) (nl:=0) (Z gy 2) rfl rfl
  have q3:L gy 3 qd:=(f3 qd (U 2 512 []) (by decide +kernel))
  exact ab oO q3 (by decide +kernel)
def fY:=0xaafcaafcaafcaafc
def ii:List Nat:=[0,1,2,3]
def qD:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem o3:Bp fY ii qD:=by decide +kernel
def qH:List X:=[(0x3333,3,[0,2,3],false)]
def o4:List X:=qH
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kO:A ii fY o4 :=
  (show A ii fY qH from af (ae (m:=0x6402) iE oB (by decide +kernel)) (aU))
def qC:=(BC (JC 16 1 0x0))
def sh:=ac o4 qC
def qE:Tabs:=((Index.flatten qC).map (aw true o4),[],[],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qF:ap true ii fY qE :=
  ak (ad kO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o5:Cf ii fY qD qE 1 10 6 sh:=O o3 qF (D _ _) (by decide +kernel)
def qG:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sg:Lo ii fY 4:=by
  have f3:=S o5 (nx:=B []) (nl:=0) (Z fY 2) rfl rfl
  have q3:L fY 3 qG:=(f3 qG (U 2 512 [0x0]) (by decide +kernel))
  exact ab o3 q3 (by decide +kernel)
def fr:=0x606060606060606
def j7:List Nat:=[0,1,2]
def rf:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem ij:Bp fr j7 rf:=by decide +kernel
def pi:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kY:A j7 fr pi :=
  aU
def re:=(BC [])
def sk:=ac pi re
def rg:Tabs:=((Index.flatten re).map (aw true pi),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rh:ap true j7 fr rg :=
  ak (ad kY (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gz:Cf j7 fr rf rg 0 2 6 sk:=O ij rh (D _ _) (by decide +kernel)
def sF:bU:=K 17 0x1d264 64 682 [0x218c4b666120bd]
def kZ:=F Wd 45 ((U 64 85 [0x268ed102]).take 5)
def sl:=(B kZ)
def k0:=F Wd 45 (Y sF 61 64 [0x27abf4])
def sm:=(B k0)
def ri:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kX:Lo j7 fr 4:=by
  have f1:=S gz (nx:=B []) (nl:=0) (Z fr 0) rfl rfl
  have q1:L fr 1 kZ:=(f1 kZ (U 2 512 []) (by decide +kernel))
  have e1:2 = kZ.length:=by decide +kernel
  have f2:=S gz (nx:=sl) q1 e1 rfl
  have q2:L fr 2 k0:=(f2 k0 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = k0.length:=by decide +kernel
  have f3:=S gz (nx:=sm) q2 e2 rfl
  have q3:L fr 3 ri:=(f3 ri (U 4 256 [0x93]) (by decide +kernel))
  exact ab ij q3 (by decide +kernel)
def fs:=0x3e3e3e3e3e3e3e3e
def kf:List Nat:=[0,1,2]
def rr:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem ds:Bp fs kf rr:=by decide +kernel
def pk:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k3:A kf fs pk :=
  aU
def rq:=(BC [])
def sn:=ac pk rq
def rs:Tabs:=((Index.flatten rq).map (aw true pk),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rt:ap true kf fs rs :=
  ak (ad k3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gA:Cf kf fs rr rs 0 5 3 sn:=O ds rt (D _ _) (by decide +kernel)
def sG:bU:=K 15 0x7914 64 682 [0x89e482621f6d]
def k4:=F Wd 45 ((U 64 85 [0x898]).take 2)
def so:=(B k4)
def k5:=F Wd 45 (Y sG 61 64 [0xce893])
def sp:=(B k5)
def ru:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ei:Lo kf fs 4:=by
  have f1:=S gA (nx:=B []) (nl:=0) (Z fs 0) rfl rfl
  have q1:L fs 1 k4:=(f1 k4 (U 2 512 []) (by decide +kernel))
  have e1:1 = k4.length:=by decide +kernel
  have f2:=S gA (nx:=so) q1 e1 rfl
  have q2:L fs 2 k5:=(f2 k5 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = k5.length:=by decide +kernel
  have f3:=S gA (nx:=sp) q2 e2 rfl
  have q3:L fs 3 ru:=(f3 ru (U 4 256 [0x39]) (by decide +kernel))
  exact ab ds q3 (by decide +kernel)
def gb:=0x3e003e003e003e
def il:List Nat:=[0,1,2,3]
def rx:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem ik:Bp gb il rx:=by decide +kernel
def rC:List X:=[(0x5555,4,[1,2,3],false)]
def pl:List X:=rC
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k7:A il gb pl :=
  (show A il gb rC from af (ae (m:=0x6420) ij kX (by decide +kernel)) (aU))
def rv:=(BC (JC 16 5 0x4614514214110))
def sq:=ac pl rv
def ry:Tabs:=((Index.flatten rv).map (aw true pl),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rA:ap true il gb ry :=
  ak (ad k7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pm:Cf il gb rx ry 5 5 11 sq:=O ik rA (D _ _) (by decide +kernel)
def rB:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k6:Lo il gb 5:=by
  have f4:=S pm (nx:=B []) (nl:=0) (Z gb 3) rfl rfl
  have q4:L gb 4 rB:=(f4 rB (U 8 170 [0x23440000]) (by decide +kernel))
  exact ab ik q4 (by decide +kernel)
def ft:=0x1a1a1a1a1a1a1a1a
def kg:List Nat:=[0,1,2]
def rE:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem pn:Bp ft kg rE:=by decide +kernel
def po:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem k8:A kg ft po :=
  aU
def rD:=(BC [])
def su:=ac po rD
def rF:Tabs:=((Index.flatten rD).map (aw true po),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rG:ap true kg ft rF :=
  ak (ad k8 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gB:Cf kg ft rE rF 0 3 5 su:=O pn rG (D _ _) (by decide +kernel)
def sH:bU:=K 23 0x7c9868 64 682 [0x758513309f61b6e792]
def k9:=F Wd 45 ((U 64 85 [0x2176d4d2]).take 5)
def sv:=(B k9)
def lb:=F Wd 45 (Y sH 61 64 [0xa54dcc9bc8b])
def sw:=(B lb)
def rH:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem sr:Lo kg ft 4:=by
  have f1:=S gB (nx:=B []) (nl:=0) (Z ft 0) rfl rfl
  have q1:L ft 1 k9:=(f1 k9 (U 2 512 []) (by decide +kernel))
  have e1:2 = k9.length:=by decide +kernel
  have f2:=S gB (nx:=sv) q1 e1 rfl
  have q2:L ft 2 lb:=(f2 lb (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = lb.length:=by decide +kernel
  have f3:=S gB (nx:=sw) q2 e2 rfl
  have q3:L ft 3 rH:=(f3 rH (U 4 256 [0x27]) (by decide +kernel))
  exact ab pn q3 (by decide +kernel)
def gD:=0x2e2e2e2e2e2e2e2e
def kh:List Nat:=[0,1,2]
def rJ:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem fu:Bp gD kh rJ:=by decide +kernel
def pq:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lc:A kh gD pq :=
  aU
def rI:=(BC [])
def sy:=ac pq rI
def rK:Tabs:=((Index.flatten rI).map (aw true pq),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rL:ap true kh gD rK :=
  ak (ad lc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pt:Cf kh gD rJ rK 0 4 4 sy:=O fu rL (D _ _) (by decide +kernel)
def rM:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gC:Lo kh gD 3:=by
  have f2:=S pt (nx:=B []) (nl:=0) (Z gD 1) rfl rfl
  have q2:L gD 2 rM:=(f2 rM (U 2 512 []) (by decide +kernel))
  exact ab fu q2 (by decide +kernel)
def gc:=0x3ee03ee03ee03ee
def im:List Nat:=[0,1,2,3]
def rO:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem ki:Bp gc im rO:=by decide +kernel
def rS:List X:=[(0x3333,3,[0,3,2],false),(0xf0f,4,[0,1,3],false)]
def pv:List X:=rS
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ld:A im gc pv :=
  (show A im gc rS from af (ae (m:=0x4602) fu gC (by decide +kernel)) (af (ae (m:=0x6042) ds ei (by decide +kernel)) (aU)))
def rN:=(BC (JC 16 4 0x84294190))
def sz:=ac pv rN
def rP:Tabs:=((Index.flatten rN).map (aw true pv),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rQ:ap true im gc rP :=
  ak (ad ld (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pw:Cf im gc rO rP 4 8 8 sz:=O ki rQ (D _ _) (by decide +kernel)
def rR:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pu:Lo im gc 5:=by
  have f4:=S pw (nx:=B []) (nl:=0) (Z gc 3) rfl rfl
  have q4:L gc 4 rR:=(f4 rR (U 4 256 [0xf090]) (by decide +kernel))
  exact ab ki q4 (by decide +kernel)
def es:=0x38c038c038c038c
def io:List Nat:=[0,1,2,3]
def rU:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8)]
theorem lf:Bp es io rU:=by decide +kernel
def rZ:List X:=[(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false)]
def px:List X:=rZ
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lg:A io es px :=
  (show A io es rZ from af (ae (m:=0x4620) ij kX (by decide +kernel)) (af (ae (m:=0x6421) pn sr (by decide +kernel)) (aU)))
def rT:=(BC (JC 16 12 0x4614794516144a4492396a23a42121941180))
def sA:=ac px rT
def rW:Tabs:=((Index.flatten rT).map (aw true px),[],[[]],[2,3,7,8,9],[0,1,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rX:ap true io es rW :=
  ak (ad lg (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem gE:Cf io es rU rW 12 5 11 sA:=O lf rX (D _ _) (by decide +kernel)
def sE:bU:=K 59 0x7e9939323e4c518 64 682 [0xbb1c2aa689a59207da5542a12471851012ef03d612b67]
def sI:bU:=K 25 0x1de4990 16 1024 [0x15432ba9876c0]
def lh:=F Wd 45 (Y sE 61 64 [0x11bbfcef59eea57abce720e0e839ea1e3a9e365])
def sB:=(B lh)
def li:=F Wd 45 (Y sE 61 64 [0xefbebc3e0f751973f8ca7fc663e4338d433bea19d750ceda8672d433a5])
def sC:=(B li)
def rY:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rV:Lo io es 6:=by
  have f3:=S gE (nx:=B []) (nl:=0) (Z es 2) rfl rfl
  have q3:L es 3 lh:=(f3 lh (U 16 128 [0x85]) (by decide +kernel))
  have e3:9 = lh.length:=by decide +kernel
  have f4:=S gE (nx:=sB) q3 e3 rfl
  have q4:L es 4 li:=(f4 li (U 32 102 [0x204ba210040313687005f30042060026848015a8012002103020]) (by decide +kernel))
  have e4:12 = li.length:=by decide +kernel
  have f5:=S gE (nx:=sC) q4 e4 rfl
  have q5:L es 5 rY:=(f5 rY (Y sI 12 32 [0x17ad6ed18ac6ccd82e6ac91ce0e0]) (by decide +kernel))
  exact ab lf q5 (by decide +kernel)
def ed:=0xa8eca8eca8eca8ec
def fO:List Nat:=[0,1,2,3]
def lB:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem fN:Bp ed fO lB:=by decide +kernel
def iH:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iI:A fO ed iH :=
  aU
def lA:=(BC [])
def pL:=ac iH lA
def lC:Tabs:=((Index.flatten lA).map (aw true iH),[],[],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oE:ap true fO ed lC :=
  ak (ad iI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ky:Cf fO ed lB lC 0 8 8 pL:=O fN oE (D _ _) (by decide +kernel)
def lD:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iG:Lo fO ed 4:=by
  have f3:=S ky (nx:=B []) (nl:=0) (Z ed 2) rfl rfl
  have q3:L ed 3 lD:=(f3 lD (U 2 512 []) (by decide +kernel))
  exact ab fN q3 (by decide +kernel)
def ee:=0x8fa08fa08fa08fa
def fP:List Nat:=[0,1,2,3]
def lF:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem iJ:Bp ee fP lF:=by decide +kernel
def iK:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iL:A fP ee iK :=
  aU
def lE:=(BC [])
def pN:=ac iK lE
def lG:Tabs:=((Index.flatten lE).map (aw true iK),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oF:ap true fP ee lG :=
  ak (ad iL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kA:Cf fP ee lF lG 0 7 9 pN:=O iJ oF (D _ _) (by decide +kernel)
def lH:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pM:Lo fP ee 4:=by
  have f3:=S kA (nx:=B []) (nl:=0) (Z ee 2) rfl rfl
  have q3:L ee 3 lH:=(f3 lH (U 2 512 []) (by decide +kernel))
  exact ab iJ q3 (by decide +kernel)
def dA:=0xfa8fc000fa8fc
def eA:List Nat:=[0,1,2,3,4]
def lJ:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,2,10),(4,0,16)]
theorem iM:Bp dA eA lJ:=by decide +kernel
def lM:List X:=[(0x55555555,5,[1,2,4,3],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[4,3,2,0],true),(0xf0f0f0f,4,[1,0,4,3],false),(0x550055,4,[1,2,4],false)]
def iN:List X:=lM
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iO:A eA dA iN :=
  (show A eA dA lM from af (ae (m:=0x68420) ik k6 (by decide +kernel)) (af (ae (m:=0x86421) ki pu (by decide +kernel)) (af (ae (m:=0x86402) lf rV (by decide +kernel)) (af (ae (m:=0x24618) fN iG (by decide +kernel)) (af (ae (m:=0x68024) iJ pM (by decide +kernel)) (af (ae (m:=0x60420) ds ei (by decide +kernel)) (aU)))))))
def lI:=(BC (JC 64 8 0x6745951a10808600))
def pP:=ac iN lI
def lK:Tabs:=((Index.flatten lI).map (aw true iN),[],[],[2,3,4,5,6,7,11,13,15,16,17,18,19],[0,1,8,9,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oG:ap true eA dA lK :=
  ak (ad iO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kB:Cf eA dA lJ lK 8 13 19 pP:=O iM oG (D _ _) (by decide +kernel)
def lL:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pO:Lo eA dA 7:=by
  have f6:=S kB (nx:=B []) (nl:=0) (Z dA 5) rfl rfl
  have q6:L dA 6 lL:=(f6 lL (U 8 170 [0xb6def3aeb32430d34c90b002010000000048]) (by decide +kernel))
  exact ab iM q6 (by decide +kernel)
def db:=0x6a6a6a6a6a6a6a6a
def fQ:List Nat:=[0,1,2]
def lO:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem iP:Bp db fQ lO:=by decide +kernel
def iQ:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iR:A fQ db iQ :=
  aU
def lN:=(BC [])
def pR:=ac iQ lN
def lP:Tabs:=((Index.flatten lN).map (aw true iQ),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oH:ap true fQ db lP :=
  ak (ad iR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fi:Cf fQ db lO lP 0 4 4 pR:=O iP oH (D _ _) (by decide +kernel)
def r9:bU:=K 15 0x7918 64 682 [0xbed844494f58]
def gS:=F Wd 45 ((U 32 102 [0x292]).take 2)
def pS:=(B gS)
def gT:=F Wd 45 (Y r9 61 64 [0x9f9713])
def pT:=(B gT)
def lQ:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pQ:Lo fQ db 4:=by
  have f1:=S fi (nx:=B []) (nl:=0) (Z db 0) rfl rfl
  have q1:L db 1 gS:=(f1 gS (U 2 512 []) (by decide +kernel))
  have e1:1 = gS.length:=by decide +kernel
  have f2:=S fi (nx:=pS) q1 e1 rfl
  have q2:L db 2 gT:=(f2 gT (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = gT.length:=by decide +kernel
  have f3:=S fi (nx:=pT) q2 e2 rfl
  have q3:L db 3 lQ:=(f3 lQ (U 8 170 [0x306a]) (by decide +kernel))
  exact ab iP q3 (by decide +kernel)
def dB:=0x3eee3eee3eee3eee
def eB:List Nat:=[0,1,2,3]
def lS:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem gU:Bp dB eB lS:=by decide +kernel
def lW:List X:=[(0xf0f0,4,[0,1,3],false)]
def iS:List X:=lW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iT:A eB dB iS :=
  (show A eB dB lW from af (ae (m:=0x6142) ds ei (by decide +kernel)) (aU))
def lR:=(BC (JC 16 3 0x2212110))
def pU:=ac iS lR
def lU:Tabs:=((Index.flatten lR).map (aw true iS),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oI:ap true eB dB lU :=
  ak (ad iT (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kC:Cf eB dB lS lU 3 11 5 pU:=O gU oI (D _ _) (by decide +kernel)
def lV:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lT:Lo eB dB 5:=by
  have f4:=S kC (nx:=B []) (nl:=0) (Z dB 3) rfl rfl
  have q4:L dB 4 lV:=(f4 lV (U 4 256 [0x9]) (by decide +kernel))
  exact ab gU q4 (by decide +kernel)
def dC:=0xefe0efe0efe0efe
def eC:List Nat:=[0,1,2,3]
def lY:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem fR:Bp dC eC lY:=by decide +kernel
def l3:List X:=[(0x5555,3,[1,2,3],false)]
def iV:List X:=l3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iW:A eC dC iV :=
  (show A eC dC l3 from af (ae (m:=0x6420) fu gC (by decide +kernel)) (aU))
def lX:=(BC (JC 16 1 0x0))
def pV:=ac iV lX
def lZ:Tabs:=((Index.flatten lX).map (aw true iV),[],[],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oJ:ap true eC dC lZ :=
  ak (ad iW (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kD:Cf eC dC lY lZ 1 10 6 pV:=O fR oJ (D _ _) (by decide +kernel)
def l0:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iU:Lo eC dC 4:=by
  have f3:=S kD (nx:=B []) (nl:=0) (Z dC 2) rfl rfl
  have q3:L dC 3 l0:=(f3 l0 (U 2 512 [0x0]) (by decide +kernel))
  exact ab fR q3 (by decide +kernel)
def ef:=0x8a808a808a808a8
def fT:List Nat:=[0,1,2,3]
def l5:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem fS:Bp ef fT l5:=by decide +kernel
def iY:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iZ:A fT ef iY :=
  aU
def l4:=(BC [])
def pX:=ac iY l4
def l6:Tabs:=((Index.flatten l4).map (aw true iY),[],[],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oK:ap true fT ef l6 :=
  ak (ad iZ (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kE:Cf fT ef l5 l6 0 4 12 pX:=O fS oK (D _ _) (by decide +kernel)
def l7:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem iX:Lo fT ef 4:=by
  have f3:=S kE (nx:=B []) (nl:=0) (Z ef 2) rfl rfl
  have q3:L ef 3 l7:=(f3 l7 (U 2 512 []) (by decide +kernel))
  exact ab fS q3 (by decide +kernel)
def dD:=0xa8aaa800a8aaa8
def eD:List Nat:=[0,1,2,3,4]
def l9:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,9,25)]
theorem i0:Bp dD eD l9:=by decide +kernel
def me:List X:=[(0xaaaaaaaa,4,[1,2,3,4],false)]
def i3:List X:=me
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i4:A eD dD i3 :=
  (show A eD dD me from af (ae (m:=0x86421) fR iU (by decide +kernel)) (aU))
def l8:=(BC (JC 16 1 0x211))
def pZ:=ac i3 l8
def mc:Tabs:=((Index.flatten l8).map (aw true i3),[],[],[3,5,7,9,11,13,15,19,21,23],[0,1,2,4,6,8,10,12,14,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oL:ap true eD dD mc :=
  ak (ad i4 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kF:Cf eD dD l9 mc 1 10 22 pZ:=O i0 oL (D _ _) (by decide +kernel)
def md:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pY:Lo eD dD 5:=by
  have f4:=S kF (nx:=B []) (nl:=0) (Z dD 3) rfl rfl
  have q4:L dD 4 md:=(f4 md (U 2 512 [0x0]) (by decide +kernel))
  exact ab i0 q4 (by decide +kernel)
def dc:=0x1e1e1e1e1e1e1e1e
def fU:List Nat:=[0,1,2]
def mg:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem i5:Bp dc fU mg:=by decide +kernel
def i6:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i7:A fU dc i6 :=
  aU
def mf:=(BC [])
def p5:=ac i6 mf
def mh:Tabs:=((Index.flatten mf).map (aw true i6),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oM:ap true fU dc mh :=
  ak (ad i7 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fj:Cf fU dc mg mh 0 4 4 p5:=O i5 oM (D _ _) (by decide +kernel)
def sa:bU:=K 13 0x1b18 64 682 [0x21f48b5849e]
def gV:=F Wd 45 ((U 64 85 [0x85e]).take 2)
def p6:=(B gV)
def gW:=F Wd 45 (Y sa 61 64 [0x70e23e5])
def p7:=(B gW)
def mi:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem p4:Lo fU dc 4:=by
  have f1:=S fj (nx:=B []) (nl:=0) (Z dc 0) rfl rfl
  have q1:L dc 1 gV:=(f1 gV (U 2 512 []) (by decide +kernel))
  have e1:1 = gV.length:=by decide +kernel
  have f2:=S fj (nx:=p6) q1 e1 rfl
  have q2:L dc 2 gW:=(f2 gW (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = gW.length:=by decide +kernel
  have f3:=S fj (nx:=p7) q2 e2 rfl
  have q3:L dc 3 mi:=(f3 mi (U 8 170 [0x30a1]) (by decide +kernel))
  exact ab i5 q3 (by decide +kernel)
def dE:=0x3fe03fe03fe03fe
def eE:List Nat:=[0,1,2,3]
def mk:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem gX:Bp dE eE mk:=by decide +kernel
def mo:List X:=[(0x3333,4,[0,2,3],false)]
def i8:List X:=mo
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem i9:A eE dE i8 :=
  (show A eE dE mo from af (ae (m:=0x6402) ds ei (by decide +kernel)) (aU))
def mj:=(BC (JC 16 5 0x4214112212110))
def p8:=ac i8 mj
def mm:Tabs:=((Index.flatten mj).map (aw true i8),[],[],[1,2,3,4,5,6,7,8,9],[0,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oN:ap true eE dE mm :=
  ak (ad i9 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kG:Cf eE dE mk mm 5 9 7 p8:=O gX oN (D _ _) (by decide +kernel)
def mn:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ml:Lo eE dE 5:=by
  have f4:=S kG (nx:=B []) (nl:=0) (Z dE 3) rfl rfl
  have q4:L dE 4 mn:=(f4 mn (U 8 170 [0x23440]) (by decide +kernel))
  exact ab gX q4 (by decide +kernel)
def dd:=0x2c2c2c2c2c2c2c2c
def fW:List Nat:=[0,1,2]
def mr:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem fV:Bp dd fW mr:=by decide +kernel
def je:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jf:A fW dd je :=
  aU
def mq:=(BC [])
def qe:=ac je mq
def mt:Tabs:=((Index.flatten mq).map (aw true je),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oR:ap true fW dd mt :=
  ak (ad jf (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fk:Cf fW dd mr mt 0 3 5 qe:=O fV oR (D _ _) (by decide +kernel)
def se:bU:=K 21 0x1f2164 64 682 [0x123cd22d858f5e71b]
def gY:=F Wd 45 ((U 64 85 [0x216ed718]).take 5)
def qf:=(B gY)
def gZ:=F Wd 45 (Y se 61 64 [0x1526cf6d76c7])
def qg:=(B gZ)
def mu:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jd:Lo fW dd 4:=by
  have f1:=S fk (nx:=B []) (nl:=0) (Z dd 0) rfl rfl
  have q1:L dd 1 gY:=(f1 gY (U 2 512 []) (by decide +kernel))
  have e1:2 = gY.length:=by decide +kernel
  have f2:=S fk (nx:=qf) q1 e1 rfl
  have q2:L dd 2 gZ:=(f2 gZ (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = gZ.length:=by decide +kernel
  have f3:=S fk (nx:=qg) q2 e2 rfl
  have q3:L dd 3 mu:=(f3 mu (U 4 256 [0x63]) (by decide +kernel))
  exact ab fV q3 (by decide +kernel)
def cM:=0x3ac03ac03ac03ac
def eF:List Nat:=[0,1,2,3]
def mw:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem jg:Bp cM eF mw:=by decide +kernel
def mA:List X:=[(0x5555,4,[1,3,2],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xff,3,[0,1,2],false)]
def jh:List X:=mA
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ji:A eF cM jh :=
  (show A eF cM mA from af (ae (m:=0x4620) ij kX (by decide +kernel)) (af (ae (m:=0x6421) i5 p4 (by decide +kernel)) (af (ae (m:=0x4602) fV jd (by decide +kernel)) (af (ae (m:=0x642) iE oB (by decide +kernel)) (aU)))))
def mv:=(BC (JC 32 9 0x8a14541110a608420a08700))
def qi:=ac jh mv
def mx:Tabs:=((Index.flatten mv).map (aw true jh),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oS:ap true eF cM mx :=
  ak (ad ji (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fm:Cf eF cM mw mx 9 6 10 qi:=O jg oS (D _ _) (by decide +kernel)
def qj:bU:=K 21 0x1e8a70 64 682 [0x18f59852bada819a7]
def g0:=F Wd 45 (Y qj 61 64 [0x785233d1156])
def qk:=(B g0)
def g1:=F Wd 45 (Y qj 61 64 [0x1139e1fd11fd6])
def ql:=(B g1)
def my:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qh:Lo eF cM 6:=by
  have f3:=S fm (nx:=B []) (nl:=0) (Z cM 2) rfl rfl
  have q3:L cM 3 g0:=(f3 g0 (U 8 170 [0x1be]) (by decide +kernel))
  have e3:3 = g0.length:=by decide +kernel
  have f4:=S fm (nx:=qk) q3 e3 rfl
  have q4:L cM 4 g1:=(f4 g1 (U 16 128 [0x9b53266266222b40895a40]) (by decide +kernel))
  have e4:3 = g1.length:=by decide +kernel
  have f5:=S fm (nx:=ql) q4 e4 rfl
  have q5:L cM 5 my:=(f5 my (U 16 128 [0x19a11551555b551004014000000000]) (by decide +kernel))
  exact ab jg q5 (by decide +kernel)
def dF:=0xafc0afc0afc0afc
def eG:List Nat:=[0,1,2,3]
def mC:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem g2:Bp dF eG mC:=by decide +kernel
def mG:List X:=[(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def jj:List X:=mG
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jk:A eG dF jj :=
  (show A eG dF mG from af (ae (m:=0x6421) ds ei (by decide +kernel)) (af (ae (m:=0x6042) iE oB (by decide +kernel)) (aU)))
def mB:=(BC (JC 16 4 0x42141108))
def qm:=ac jj mB
def mE:Tabs:=((Index.flatten mB).map (aw true jj),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oT:ap true eG dF mE :=
  ak (ad jk (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kI:Cf eG dF mC mE 4 8 8 qm:=O g2 oT (D _ _) (by decide +kernel)
def mF:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mD:Lo eG dF 5:=by
  have f4:=S kI (nx:=B []) (nl:=0) (Z dF 3) rfl rfl
  have q4:L dF 4 mF:=(f4 mF (U 4 256 [0xe050]) (by decide +kernel))
  exact ab g2 q4 (by decide +kernel)
def dG:=0xfaafc000faafc
def eH:List Nat:=[0,1,2,3,4]
def mI:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9),(4,0,16)]
theorem jl:Bp dG eH mI:=by decide +kernel
def mL:List X:=[(0x55555555,5,[1,2,4,3],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0xcccccccc,4,[4,3,2,0],true),(0xf0f0f0f,5,[0,1,4,3],false),(0x550055,4,[1,2,4],false),(0xffff,4,[0,1,2,3],false)]
def jm:List X:=mL
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jn:A eH dG jm :=
  (show A eH dG mL from af (ae (m:=0x68420) ik k6 (by decide +kernel)) (af (ae (m:=0x86421) gX ml (by decide +kernel)) (af (ae (m:=0x86402) jg qh (by decide +kernel)) (af (ae (m:=0x24618) fN iG (by decide +kernel)) (af (ae (m:=0x68042) g2 mD (by decide +kernel)) (af (ae (m:=0x60420) ds ei (by decide +kernel)) (af (ae (m:=0x8642) o3 sg (by decide +kernel)) (aU))))))))
def mH:=(BC (JC 64 7 0x10a20218c00))
def qo:=ac jm mH
def mJ:Tabs:=((Index.flatten mH).map (aw true jm),[],[],[2,3,4,5,6,7,9,11,13,15,16,17,18,19],[0,1,8,10,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oU:ap true eH dG mJ :=
  ak (ad jn (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kJ:Cf eH dG mI mJ 7 14 18 qo:=O jl oU (D _ _) (by decide +kernel)
def mK:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qn:Lo eH dG 7:=by
  have f6:=S kJ (nx:=B []) (nl:=0) (Z dG 5) rfl rfl
  have q6:L dG 6 mK:=(f6 mK (U 8 170 [0x369321925916d9156d554914203058000000090]) (by decide +kernel))
  exact ab jl q6 (by decide +kernel)
def de:=0x2828282828282828
def fX:List Nat:=[0,1,2]
def mN:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem g3:Bp de fX mN:=by decide +kernel
def jo:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jp:A fX de jo :=
  aU
def mM:=(BC [])
def qp:=ac jo mM
def mP:Tabs:=((Index.flatten mM).map (aw true jo),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oV:ap true fX de mP :=
  ak (ad jp (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fn:Cf fX de mN mP 0 2 6 qp:=O g3 oV (D _ _) (by decide +kernel)
def g4:=F Wd 45 ((U 64 85 [0xf3ad202]).take 5)
def qq:=(B g4)
def g5:=F Wd 45 ((U 64 85 [0x2148eb58482]).take 7)
def qr:=(B g5)
def mQ:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mO:Lo fX de 4:=by
  have f1:=S fn (nx:=B []) (nl:=0) (Z de 0) rfl rfl
  have q1:L de 1 g4:=(f1 g4 (U 2 512 []) (by decide +kernel))
  have e1:2 = g4.length:=by decide +kernel
  have f2:=S fn (nx:=qq) q1 e1 rfl
  have q2:L de 2 g5:=(f2 g5 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = g5.length:=by decide +kernel
  have f3:=S fn (nx:=qr) q2 e2 rfl
  have q3:L de 3 mQ:=(f3 mQ (U 4 256 [0x39]) (by decide +kernel))
  exact ab g3 q3 (by decide +kernel)
def df:=0x2eea2eea2eea2eea
def eI:List Nat:=[0,1,2,3]
def mS:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem g6:Bp df eI mS:=by decide +kernel
def mW:List X:=[(0x5555,4,[1,2,3],false),(0xcccc,4,[0,2,3],false),(0xf0f0,3,[0,1,3],false),(0xff00,3,[0,1,2],false)]
def jq:List X:=mW
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jr:A eI df jq :=
  (show A eI df mW from af (ae (m:=0x6420) g3 mO (by decide +kernel)) (af (ae (m:=0x6412) ds ei (by decide +kernel)) (af (ae (m:=0x6142) fu gC (by decide +kernel)) (af (ae (m:=0x1642) fu gC (by decide +kernel)) (aU)))))
def mR:=(BC (JC 32 4 0x6208))
def qt:=ac jq mR
def mU:Tabs:=((Index.flatten mR).map (aw true jq),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oW:ap true eI df mU :=
  ak (ad jr (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem g7:Cf eI df mS mU 4 9 7 qt:=O g6 oW (D _ _) (by decide +kernel)
def g8:=F Wd 45 ((U 64 85 [0x2785f612]).take 5)
def qu:=(B g8)
def mV:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem mT:Lo eI df 6:=by
  have f4:=S g7 (nx:=B []) (nl:=0) (Z df 3) rfl rfl
  have q4:L df 4 g8:=(f4 g8 (U 2 512 [0x1]) (by decide +kernel))
  have e4:1 = g8.length:=by decide +kernel
  have f5:=S g7 (nx:=qu) q4 e4 rfl
  have q5:L df 5 mV:=(f5 mV (U 8 170 [0x28c01200024069364b000]) (by decide +kernel))
  exact ab g6 q5 (by decide +kernel)
def dH:=0x8a008a008a008a0
def eJ:List Nat:=[0,1,2,3]
def mY:List (Nat × Nat × Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem js:Bp dH eJ mY:=by decide +kernel
def m6:List X:=[(0xaaaa,4,[1,2,3],false)]
def jt:List X:=m6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ju:A eJ dH jt :=
  (show A eJ dH m6 from af (ae (m:=0x6421) fV jd (by decide +kernel)) (aU))
def mX:=(BC (JC 16 5 0x4314012212110))
def qw:=ac jt mX
def mZ:Tabs:=((Index.flatten mX).map (aw true jt),[],[],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oX:ap true eJ dH mZ :=
  ak (ad ju (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kK:Cf eJ dH mY mZ 5 3 13 qw:=O js oX (D _ _) (by decide +kernel)
def m5:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qv:Lo eJ dH 5:=by
  have f4:=S kK (nx:=B []) (nl:=0) (Z dH 3) rfl rfl
  have q4:L dH 4 m5:=(f4 m5 (U 8 170 [0x23440000]) (by decide +kernel))
  exact ab js q4 (by decide +kernel)
def dI:=0x6a006a006a006a
def eK:List Nat:=[0,1,2,3]
def m8:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem g9:Bp dI eK m8:=by decide +kernel
def nf:List X:=[(0xcccc,4,[0,2,3],false)]
def jv:List X:=nf
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jw:A eK dI jv :=
  (show A eK dI nf from af (ae (m:=0x6412) ij kX (by decide +kernel)) (aU))
def m7:=(BC (JC 16 5 0x4614514214110))
def qx:=ac jv m7
def na:Tabs:=((Index.flatten m7).map (aw true jv),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oY:ap true eK dI na :=
  ak (ad jw (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kL:Cf eK dI m8 na 5 4 12 qx:=O g9 oY (D _ _) (by decide +kernel)
def ne:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem m9:Lo eK dI 5:=by
  have f4:=S kL (nx:=B []) (nl:=0) (Z dI 3) rfl rfl
  have q4:L dI 4 ne:=(f4 ne (U 8 170 [0x118000011]) (by decide +kernel))
  exact ab g9 q4 (by decide +kernel)
def dJ:=0x3eee00003eee
def eL:List Nat:=[0,1,2,3,4]
def nh:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
theorem jx:Bp dJ eL nh:=by decide +kernel
def nm:List X:=[(0x55555555,5,[1,2,3,4],false)]
def jy:List X:=nm
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jz:A eL dJ jy :=
  (show A eL dJ nm from af (ae (m:=0x86420) g9 m9 (by decide +kernel)) (aU))
def ng:=(BC (JC 16 10 0x6a16916616514714616216110441))
def qz:=ac jy ng
def ni:Tabs:=((Index.flatten ng).map (aw true jy),[],[],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem oZ:ap true eL dJ ni :=
  ak (ad jz (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kM:Cf eL dJ nh ni 10 11 21 qz:=O jx oZ (D _ _) (by decide +kernel)
def nj:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qy:Lo eL dJ 6:=by
  have f5:=S kM (nx:=B []) (nl:=0) (Z dJ 4) rfl rfl
  have q5:L dJ 5 nj:=(f5 nj (U 16 128 [0x987654000321111]) (by decide +kernel))
  exact ab jx q5 (by decide +kernel)
def dK:=0x3eefeee03eefeee
def eM:List Nat:=[0,1,2,3,4]
def np:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,8,24)]
theorem jA:Bp dK eM np:=by decide +kernel
def ns:List X:=[(0x33333333,6,[0,3,2,4],false),(0xf0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff0000,5,[0,1,2,3],false)]
def jB:List X:=ns
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jC:A eM dK jB :=
  (show A eM dK ns from af (ae (m:=0x84602) g6 mT (by decide +kernel)) (af (ae (m:=0x86042) gU lT (by decide +kernel)) (af (ae (m:=0x86142) fR iU (by decide +kernel)) (af (ae (m:=0x81642) gX ml (by decide +kernel)) (af (ae (m:=0x18642) ki pu (by decide +kernel)) (aU))))))
def nn:=(BC (JC 64 5 0x20600210))
def qB:=ac jB nn
def nq:Tabs:=((Index.flatten nn).map (aw true jB),[],[],[1,2,3,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,24,25],[0,4,8,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o0:ap true eM dK nq :=
  ak (ad jC (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kN:Cf eM dK np nq 5 21 11 qB:=O jA o0 (D _ _) (by decide +kernel)
def nr:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qA:Lo eM dK 7:=by
  have f6:=S kN (nx:=B []) (nl:=0) (Z dK 5) rfl rfl
  have q6:L dK 6 nr:=(f6 nr (U 8 170 [0x6db6c10582099246db24206491b6c8052492]) (by decide +kernel))
  exact ab jA q6 (by decide +kernel)
def eg:=0x2e002e002e002e
def fZ:List Nat:=[0,1,2,3]
def nu:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem jD:Bp eg fZ nu:=by decide +kernel
def jE:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jF:A fZ eg jE :=
  aU
def nt:=(BC [])
def qJ:=ac jE nt
def nw:Tabs:=((Index.flatten nt).map (aw true jE),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o6:ap true fZ eg nw :=
  ak (ad jF (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kP:Cf fZ eg nu nw 0 4 12 qJ:=O jD o6 (D _ _) (by decide +kernel)
def ny:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qI:Lo fZ eg 4:=by
  have f3:=S kP (nx:=B []) (nl:=0) (Z eg 2) rfl rfl
  have q3:L eg 3 ny:=(f3 ny (U 2 512 []) (by decide +kernel))
  exact ab jD q3 (by decide +kernel)
def dL:=0xefa0efa0efa0efa
def eN:List Nat:=[0,1,2,3]
def nA:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem jG:Bp dL eN nA:=by decide +kernel
def nD:List X:=[(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def jH:List X:=nD
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jI:A eN dL jH :=
  (show A eN dL nD from af (ae (m:=0x6402) fu gC (by decide +kernel)) (af (ae (m:=0x6412) ds ei (by decide +kernel)) (aU)))
def nz:=(BC (JC 16 4 0x22921908))
def qL:=ac jH nz
def nB:Tabs:=((Index.flatten nz).map (aw true jH),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o7:ap true eN dL nB :=
  ak (ad jI (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kQ:Cf eN dL nA nB 4 9 7 qL:=O jG o7 (D _ _) (by decide +kernel)
def nC:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qK:Lo eN dL 5:=by
  have f4:=S kQ (nx:=B []) (nl:=0) (Z dL 3) rfl rfl
  have q4:L dL 4 nC:=(f4 nC (U 4 256 [0x14e4]) (by decide +kernel))
  exact ab jG q4 (by decide +kernel)
def cN:=0x8b008b008b008b0
def eO:List Nat:=[0,1,2,3]
def nF:List (Nat × Nat × Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem jJ:Bp cN eO nF:=by decide +kernel
def nI:List X:=[(0xaaaa,4,[1,2,3],false),(0xcccc,4,[0,2,3],false)]
def jK:List X:=nI
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jL:A eO cN jK :=
  (show A eO cN nI from af (ae (m:=0x6421) fV jd (by decide +kernel)) (af (ae (m:=0x6412) g3 mO (by decide +kernel)) (aU)))
def nE:=(BC (JC 16 2 0x80))
def qN:=ac jK nE
def nG:Tabs:=((Index.flatten nE).map (aw true jK),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o8:ap true eO cN nG :=
  ak (ad jL (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fp:Cf eO cN nF nG 2 4 12 qN:=O jJ o8 (D _ _) (by decide +kernel)
def qO:bU:=K 29 0x1dc926c8 64 682 [0x21591143181612b7dbea7e7]
def si:bU:=K 5 0x18 4 2048 [0x18]
def hA:=F Wd 45 (Y qO 61 64 [0x13f671eb78e6bc7a5ea663])
def qP:=(B hA)
def hD:=F Wd 45 (Y qO 61 64 [0x323a8e2a71e99e3d23])
def qQ:=(B hD)
def nH:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qM:Lo eO cN 6:=by
  have f3:=S fp (nx:=B []) (nl:=0) (Z cN 2) rfl rfl
  have q3:L cN 3 hA:=(f3 hA (U 2 512 []) (by decide +kernel))
  have e3:5 = hA.length:=by decide +kernel
  have f4:=S fp (nx:=qP) q3 e3 rfl
  have q4:L cN 4 hD:=(f4 hD (U 8 170 [0xe161612]) (by decide +kernel))
  have e4:4 = hD.length:=by decide +kernel
  have f5:=S fp (nx:=qQ) q4 e4 rfl
  have q5:L cN 5 nH:=(f5 nH (Y si 2 8 [0xb5358ffff8006]) (by decide +kernel))
  exact ab jJ q5 (by decide +kernel)
def dM:=0xaa80aa80aa80aa8
def eP:List Nat:=[0,1,2,3]
def nK:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
theorem jM:Bp dM eP nK:=by decide +kernel
def nN:List X:=[(0xaaaa,4,[1,2,3],false)]
def jN:List X:=nN
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jO:A eP dM jN :=
  (show A eP dM nN from af (ae (m:=0x6421) ds ei (by decide +kernel)) (aU))
def nJ:=(BC (JC 16 5 0x4214112212110))
def qS:=ac jN nJ
def nL:Tabs:=((Index.flatten nJ).map (aw true jN),[],[],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem o9:ap true eP dM nL :=
  ak (ad jO (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kR:Cf eP dM nK nL 5 5 11 qS:=O jM o9 (D _ _) (by decide +kernel)
def nM:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qR:Lo eP dM 5:=by
  have f4:=S kR (nx:=B []) (nl:=0) (Z dM 3) rfl rfl
  have q4:L dM 4 nM:=(f4 nM (U 8 170 [0x23440000]) (by decide +kernel))
  exact ab jM q4 (by decide +kernel)
def eh:=0xac00ac00ac00ac
def f0:List Nat:=[0,1,2,3]
def nP:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem jP:Bp eh f0 nP:=by decide +kernel
def jQ:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jR:A f0 eh jQ :=
  aU
def nO:=(BC [])
def qU:=ac jQ nO
def nQ:Tabs:=((Index.flatten nO).map (aw true jQ),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pc:ap true f0 eh nQ :=
  ak (ad jR (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kS:Cf f0 eh nP nQ 0 4 12 qU:=O jP pc (D _ _) (by decide +kernel)
def nS:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qT:Lo f0 eh 4:=by
  have f3:=S kS (nx:=B []) (nl:=0) (Z eh 2) rfl rfl
  have q3:L eh 3 nS:=(f3 nS (U 2 512 []) (by decide +kernel))
  exact ab jP q3 (by decide +kernel)
def dN:=0xacaf8c00acaf8c
def eQ:List Nat:=[0,1,2,3,4]
def nV:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,5,21)]
theorem jS:Bp dN eQ nV:=by decide +kernel
def nY:List X:=[(0x55555555,4,[1,3,4,2],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,6,[0,2,3,4],false),(0x5050505,3,[1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[0,1,4,2],false),(0xffff0000,4,[0,1,2,3],false)]
def jT:List X:=nY
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jU:A eQ dN jT :=
  (show A eQ dN nY from af (ae (m:=0x64820) jD qI (by decide +kernel)) (af (ae (m:=0x86421) jG qK (by decide +kernel)) (af (ae (m:=0x86402) jJ qM (by decide +kernel)) (af (ae (m:=0x64020) fu gC (by decide +kernel)) (af (ae (m:=0x86142) jM qR (by decide +kernel)) (af (ae (m:=0x60842) oO sb (by decide +kernel)) (af (ae (m:=0x18642) jP qT (by decide +kernel)) (aU))))))))
def nU:=(BC (JC 64 8 0x6b450c28808600))
def qW:=ac jT nU
def nW:Tabs:=((Index.flatten nU).map (aw true jT),[],[],[2,3,7,8,9,10,11,13,15,18,19,21,23],[0,1,4,5,6,12,14,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pd:ap true eQ dN nW :=
  ak (ad jU (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kT:Cf eQ dN nV nW 8 13 19 qW:=O jS pd (D _ _) (by decide +kernel)
def nX:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem qV:Lo eQ dN 7:=by
  have f6:=S kT (nx:=B []) (nl:=0) (Z dN 5) rfl rfl
  have q6:L dN 6 nX:=(f6 nX (U 8 170 [0xf6c769659d6e9b6d0b650a20419058410]) (by decide +kernel))
  exact ab jS q6 (by decide +kernel)
def dg:=0x6e6e6e6e6e6e6e6e
def ga:List Nat:=[0,1,2]
def n5:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem f9:Bp dg ga n5:=by decide +kernel
def jW:List X:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jX:A ga dg jW :=
  aU
def nZ:=(BC [])
def qX:=ac jW nZ
def n6:Tabs:=((Index.flatten nZ).map (aw true jW),[],[[],[0]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pe:ap true ga dg n6 :=
  ak (ad jX (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem fq:Cf ga dg n5 n6 0 5 3 qX:=O f9 pe (D _ _) (by decide +kernel)
def sj:bU:=K 15 0x7914 64 682 [0x8503c2612f6d]
def hF:=F Wd 45 ((U 32 102 [0x310]).take 2)
def qY:=(B hF)
def hG:=F Wd 45 (Y sj 61 64 [0xb5863])
def qZ:=(B hG)
def n7:=F Wd 45 ((U 64 85 [0x21612]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem jV:Lo ga dg 4:=by
  have f1:=S fq (nx:=B []) (nl:=0) (Z dg 0) rfl rfl
  have q1:L dg 1 hF:=(f1 hF (U 2 512 []) (by decide +kernel))
  have e1:1 = hF.length:=by decide +kernel
  have f2:=S fq (nx:=qY) q1 e1 rfl
  have q2:L dg 2 hG:=(f2 hG (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = hG.length:=by decide +kernel
  have f3:=S fq (nx:=qZ) q2 e2 rfl
  have q3:L dg 3 n7:=(f3 n7 (U 4 256 [0xb1]) (by decide +kernel))
  exact ab f9 q3 (by decide +kernel)
def dO:=0x6e006e006e006e
def eR:List Nat:=[0,1,2,3]
def n9:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem jY:Bp dO eR n9:=by decide +kernel
def oc:List X:=[(0xff,4,[0,1,2],false)]
def jZ:List X:=oc
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j0:A eR dO jZ :=
  (show A eR dO oc from af (ae (m:=0x642) f9 jV (by decide +kernel)) (aU))
def n8:=(BC (JC 16 5 0x4614410421401))
def q9:=ac jZ n8
def oa:Tabs:=((Index.flatten n8).map (aw true jZ),[],[],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pf:ap true eR dO oa :=
  ak (ad j0 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kU:Cf eR dO n9 oa 5 5 11 q9:=O jY pf (D _ _) (by decide +kernel)
def ob:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem q0:Lo eR dO 5:=by
  have f4:=S kU (nx:=B []) (nl:=0) (Z dO 3) rfl rfl
  have q4:L dO 4 ob:=(f4 ob (U 8 170 [0x124a3488]) (by decide +kernel))
  exact ab jY q4 (by decide +kernel)
def dP:=0x1afa1afa1afa1afa
def eS:List Nat:=[0,1,2,3]
def oe:List (Nat × Nat × Nat):=[(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
theorem j1:Bp dP eS oe:=by decide +kernel
def oi:List X:=[(0x3333,4,[0,2,3],false),(0xcccc,3,[0,2,3],false)]
def j2:List X:=oi
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j3:A eS dP j2 :=
  (show A eS dP oi from af (ae (m:=0x6402) f9 jV (by decide +kernel)) (af (ae (m:=0x6412) fu gC (by decide +kernel)) (aU)))
def od:=(BC (JC 16 4 0x46144108))
def rb:=ac j2 od
def og:Tabs:=((Index.flatten od).map (aw true j2),[],[],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pg:ap true eS dP og :=
  ak (ad j3 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kV:Cf eS dP oe og 4 9 7 rb:=O j1 pg (D _ _) (by decide +kernel)
def oh:=F Wd 45 ((U 64 85 [0x9e1612]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ra:Lo eS dP 5:=by
  have f4:=S kV (nx:=B []) (nl:=0) (Z dP 3) rfl rfl
  have q4:L dP 4 oh:=(f4 oh (U 4 256 [0xe114]) (by decide +kernel))
  exact ab j1 q4 (by decide +kernel)
def dQ:=0x38caf8c038caf8c
def eT:List Nat:=[0,1,2,3,4]
def ok:List (Nat × Nat × Nat):=[(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,10,26)]
theorem j4:Bp dQ eT ok:=by decide +kernel
def oo:List X:=[(0x55555555,5,[1,3,4,2],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x5050505,4,[1,3,4],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff00,4,[4,2,1,0],true),(0xffff0000,6,[0,1,2,3],false)]
def j5:List X:=oo
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem j6:A eT dQ j5 :=
  (show A eT dQ oo from af (ae (m:=0x64820) jY q0 (by decide +kernel)) (af (ae (m:=0x86421) j1 ra (by decide +kernel)) (af (ae (m:=0x64020) f9 jV (by decide +kernel)) (af (ae (m:=0x86142) fS iX (by decide +kernel)) (af (ae (m:=0x21468) fN iG (by decide +kernel)) (af (ae (m:=0x18642) lf rV (by decide +kernel)) (aU)))))))
def oj:=(BC (JC 64 8 0xa19e964a50200818))
def rd:=ac j5 oj
def ol:Tabs:=((Index.flatten oj).map (aw true j5),[],[],[2,3,7,8,9,10,11,13,15,18,19,23,24,25],[0,1,4,5,6,12,14,16,17,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem ph:ap true eT dQ ol :=
  ak (ad j6 (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kW:Cf eT dQ ok ol 8 14 18 rd:=O j4 ph (D _ _) (by decide +kernel)
def om:=F Wd 45 ((U 64 85 [0x2b9e1612]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rc:Lo eT dQ 7:=by
  have f6:=S kW (nx:=B []) (nl:=0) (Z dQ 5) rfl rfl
  have q6:L dQ 6 om:=(f6 om (U 8 170 [0x3f9fc410113fff136011249129a012492]) (by decide +kernel))
  exact ab j4 q6 (by decide +kernel)
def cq:=0x5f7f5f6013331320
def dR:List Nat:=[0,1,2,3,4,5]
def os:List (Nat × Nat × Nat):=[(0,4,5),(1,5,7),(2,1,5),(3,0,8),(4,0,16),(5,6,38)]
theorem j8:Bp cq dR os:=by decide +kernel
def ov:List X:=[(0xaaaaaaaaaaaaaaaa,7,[5,4,3,1,2],false),(0x33333333,5,[4,3,0,2],false),(0xcccccccccccccccc,5,[5,3,4,2,0],false),(0xf0f0f0f0f0f0f0f0,7,[5,4,3,1,0],false),(0xffffffff,6,[4,3,0,2,1],false),(0xffffffff00000000,7,[4,3,1,2,0],false),(0x22222222,4,[4,2,3],false),(0xaa55aa55aa55aa55,7,[5,4,1,0,2],false)]
def ow:List X:=[(0xaaaaaaaa,5,[4,2,3,1],false),(0xaaaaaaaa00000000,5,[4,3,1,2],false),(0x30303030,4,[4,0,3],false),(0xcc00cc00cc00cc,4,[5,4,2,0],false),(0x3333,4,[3,0,2],false),(0xcccc0000cccc,4,[5,3,2,0],false),(0xcccccccc00000000,4,[3,4,2,0],false),(0xf000f000f000f0,5,[5,4,0,1],false)]
def ox:List X:=[(0xf0f00f0ff0f00f0f,7,[5,3,1,2,0],false),(0xf0f0f0f0,5,[4,0,3,1],false),(0xff000000ff,5,[2,5,0,1],false),(0xff00ff00000000,6,[4,2,0,1],false),(0xffff,5,[3,0,2,1],false)]
def j9:List X:=(ov ++ (ow ++ ox))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem kc:A dR cq j9 :=
  (hV (show A dR cq ov from af (ae (m:=0x246a81) iM pO (by decide +kernel)) (af (ae (m:=0x24806) gU lT (by decide +kernel)) (af (ae (m:=0x26481a) i0 pY (by decide +kernel)) (af (ae (m:=0x24618a) jl qn (by decide +kernel)) (af (ae (m:=0x248a6) jx qy (by decide +kernel)) (af (ae (m:=0x12486a) jA qA (by decide +kernel)) (af (ae (m:=0x26401) ds ei (by decide +kernel)) (af (ae (m:=0x248a68) jS qV (by decide +kernel)) (aU))))))))) (hV (show A dR cq ow from af (ae (m:=0x26481) ik k6 (by decide +kernel)) (af (ae (m:=0x124861) ki pu (by decide +kernel)) (af (ae (m:=0x26104) ds ei (by decide +kernel)) (af (ae (m:=0x240618) fS iX (by decide +kernel)) (af (ae (m:=0x2604) iP pQ (by decide +kernel)) (af (ae (m:=0x204618) fS iX (by decide +kernel)) (af (ae (m:=0x142618) fR iU (by decide +kernel)) (af (ae (m:=0x240186) g2 mD (by decide +kernel)) (aU))))))))) (show A dR cq ox from af (ae (m:=0x28486a) j4 rc (by decide +kernel)) (af (ae (m:=0x26184) ik k6 (by decide +kernel)) (af (ae (m:=0x400286) js qv (by decide +kernel)) (af (ae (m:=0x120486) g6 mT (by decide +kernel)) (af (ae (m:=0x2684) g9 m9 (by decide +kernel)) (aU))))))))
def oq:=(IC 16 (BC (JC 256 16 0x60985090381800302070680840785810)) (BC (JC 256 7 0x488028a06491607988)))
def rk:=ac j9 oq
def ot:Tabs:=((Index.flatten oq).map (aw true j9),[],[[]],[5,8,9,12,16,17,20,21,24,25,28,37,38,40,41,42,43,44,46,48,49,50,51,52,53,54,56,57,58,59,60,62],[0,1,2,3,4,6,7,10,11,13,14,15,18,19,22,23,26,27,29,30,31,32,33,34,35,36,39,45,47,55,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem pj:ap true dR cq ot :=
  ak (ad kc (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem hH:Cf dR cq os ot 23 32 32 rk:=O j8 pj (D _ _) (by decide +kernel)
def rl:bU:=K 47 0x7c372647e068 32 819 [0xb30232deb49c9ed59d488380434522]
def hJ:=F Wd 45 ((U 64 85 [0xae78585d2]).take 6)
def rm:=(B hJ)
def ou:=F Wd 45 ((U 64 85 [0xb2b9e1612]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem rj:Lo dR cq 9:=by
  have f7:=S hH (nx:=B []) (nl:=0) (Z cq 6) rfl rfl
  have q7:L cq 7 hJ:=(f7 hJ (Y rl 23 32 [0x2575dd95f5ea6bd28edadacecec9969cd738f870a39adebb6edb6f34cc8e61]) (by decide +kernel))
  have e7:1 = hJ.length:=by decide +kernel
  have f8:=S hH (nx:=rm) q7 e7 rfl
  have q8:L cq 8 ou:=(f8 ou (Y rl 23 32 [0x27ff27ff2e7873c1ffc86a1e0006aa57ea5e92a09ca2a08b6591bd85608c3fc44f9a]) (by decide +kernel))
  exact ab j8 q8 (by decide +kernel)

def raw:Nat:=6881323621889020704
def wit:Circuit:=⟨[⟨.and,[2,1]⟩,⟨.or,[6,3]⟩,⟨.and,[2,0]⟩,⟨.or,[8,4]⟩,⟨.or,[9,7]⟩,⟨.and,[8,7]⟩,⟨.not,[1]⟩,⟨.or,[12,5]⟩,⟨.not,[11]⟩,⟨.and,[14,13]⟩,⟨.and,[15,10]⟩],16⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (lz raw) 11 :=
  ⟨wit,legal,by decide,gl legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (lz raw) t):11 ≤ t:=by
  by_contra! hlt
  exact dv (T:=raw) (Tp:=cq) (V:=11) (p0:=8) (p1:=10) (p2:=42) (p3:=47)
    (by decide +kernel) (by decide +kernel) j8 rj h hlt
end PEqualNP.Outside.V_meta_128881__k11

theorem PEqualNP.Outside.V_meta_128881__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881323621889020704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881323621889020704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128881__k11.upper, PEqualNP.Outside.V_meta_128881__k11.lower⟩
