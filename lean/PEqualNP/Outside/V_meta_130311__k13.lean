import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130311__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig:=BitVec 64
abbrev Row:=Fin 64
def zero:Sig:=0
def one:Sig:=BitVec.allOnes 64
def neg (a:Sig):Sig := ~~~a
def bin (d:Nat) (a b:Sig):Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a:Sig):Prop:=a ≠ zero ∧ a ≠ one
def allowed (u:Bool) (d:Nat):Prop:=d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d:Nat):Nat:=if d = 2 then 3 else if d = 3 then 2 else d
theorem AI {u d} (h:allowed u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b = bin (flipOp d) b a:=by
  rcases AI h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem CX {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases AI h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (target:Sig):Nat → Finset Sig → Prop
  | 0,S=>S = {target} ∧ proper target
  | k + 1,S => ∃ (U:Finset Sig) (a b:Sig) (d:Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target:Sig} (hp:proper target):Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
    (ha:proper a) (hb:proper b) (hab:a ≠ b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target:Sig} {motive:∀ (k:Nat) (S:Finset Sig),Live u target k S → Prop}
    (stop:∀ (hp:proper target),motive 0 {target} (Live.stop hp))
    (binary:∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
      (ha:proper a) (hb:proper b) (hab:a ≠ b)
      (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k:Nat} {S:Finset Sig} (h:Live u target k S):motive k S h:=by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩:=h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩:=h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma BL {u target k S} (h:Live u target k S):∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp=>exact fun a ha=>(Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h=>ih a (Finset.mem_insert_of_mem h)⟩
private lemma Cb {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp=>simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm=>hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1:=Finset.card_insert_le (a:=a) (s:=insert b U)
    have h2:=Finset.card_insert_le (a:=b) (s:=U)
    omega
def bit (i:Row) (a:Sig):Bool:=a.getLsbD i.val
private lemma bit_zero (i):bit i zero = false:=by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i):bit i one = true:=by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a:Sig):bit i (neg a) = !(bit i a):=by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b:Sig):bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b):=by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b:Sig} (h:∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u && bit 0 a then neg a else a
theorem Cd (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CP {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CQ {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact CP h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem Ai (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Ce (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,Ai,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i=>w.getD i zero)
  match g.op with
  | .and=>xs.foldr (prime false) one
  | .or=>xs.foldr (prime true) zero
  | .not=>neg (xs.headD zero)
  | _=>zero
def execute:List Gate → List Sig → List Sig
  | [],w=>w
  | g :: gs,w=>execute gs (w ++ [gv w g])
def AK (w:List Sig) (v:Sig):Prop:=v ∈ w ∨ ¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=AK w (nrm u v)
private lemma bin_laws (a:Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one:=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws:neg zero = one ∧ neg one = zero:=by decide
private lemma At {w:List Sig} {a:Sig} (h:AK w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x=>x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:AK w a) (hb:AK w b)
    (no:u = true → a ≠ one ∧ b ≠ one) :
    AK w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz:AK w zero:=Or.inr (fun h=>h.1 rfl)
  have ro:AK w one:=Or.inr (fun h=>h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a = b
  · subst b
    left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases At ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases At hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases AI hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem BN (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem By {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [Cd] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Ce d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BN a,BN b⟩)
theorem Ae {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CQ hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none=>exact Ae (Or.inl rfl)
  | some a=>exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h:Repr true w a):Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g:Gate):Bool:=match g.op with
  | .not=>true
  | _=>false
private lemma gate_rep (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):Repr u (w.map (nrm u)) ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i=>w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v:Sig):prime d v (if d then zero else one) = v:=by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,Ai,bit_one,Bool.and_true]; simp only [ite_true,Ai,bit_zero,Bool.or_false]]
    cases l with
    | nil=>exact Or.inl (Ae (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l=>simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact By d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact Ae (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma Bz {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:AK w z ∨ (c = 1 ∧ witness u w z)) (sub:∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=BL h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:Live u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu:∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h=>hne (List.mem_singleton.mp h))
        have hf:bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv=>by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh=>hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h=>hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs:List Gate) (w:List Sig)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,isNot g = false)
    (hp:proper target) (hout:target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil=>exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha=>legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha=>mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu=>mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':AK (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h=>⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=Bz ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none=>exact (bit_zero _).symm
  | some a=>rfl
private lemma run_bit (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j=>(w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil=>exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [Ai]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [Ai]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l=>exact bit_neg _ _
private lemma Bo (gs:List Gate) (i) (w:List Sig)
    (hg:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g=>l ++ [g.op.eval (g.inputs.map fun j=>l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil=>rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha=>hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R:Type):=R → Bool
def inv {R} (a:Wire R):Wire R:=fun r => !(a r)
def combine {R} (isOr:Bool) (a b:Wire R):Wire R :=
  if isOr then fun r=>a r || b r else fun r=>a r && b r
def comb {R} (d:Nat) (a b:Wire R):Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a:Wire R):Prop := ∃ b:Bool,a = fun _=>b
noncomputable def cost {R} (a:Wire R):Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs:List (Wire R)):Nat:=(xs.map cost).sum
def AC {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,AC u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ AC u bank a ∧
      AC u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:AC u bank a)
      (hb:AC u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h:Reach u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero=>obtain rfl:=h; exact start
  | succ p ih=>obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def kept {α:Type} (save:Bool) (x:α) (xs:List α):=if save then x :: xs else xs
def Run {R} (u:Bool) (goal:Wire R):Nat → List (Wire R) → Prop
  | 0,zs=>List.Perm [goal] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:Wire R) (rest:List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:Wire R}:Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero=>exact List.Perm.trans h p
  | succ s=>obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)} (op:Nat) (hd:allowed u op) (ka kb:Bool)
    (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))):Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:Wire R} {motive:∀ s ws,Run u goal s ws → Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm:∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two:∀ {s a b rest} (op:Nat) (hd:allowed u op) (ka kb:Bool) (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero=>exact perm h Run.stop stop
  | succ s ih=>obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem Ao {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem Bv {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AT {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AC u bank a):AC u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem Ba {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bc {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:AC u bank a) (hb:AC u bank b):AC u bank (combine op a b):=by
  rcases h with ⟨v,rfl⟩ | ⟨v,rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [combine,Bool.false_eq_true,ite_false,Bool.false_and]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.true_and] using hb
    · simpa only [combine,ite_true,Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [combine,ite_true,Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false,by funext x; simp only [combine,Bool.false_eq_true,ite_false,Bool.and_false]⟩)
    · simpa only [combine,Bool.false_eq_true,ite_false,Bool.and_true] using ha
    · simpa only [combine,ite_true,Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true,by funext x; simp only [combine,ite_true,Bool.or_true]⟩)
theorem AM {R u} {bank v} (w:Wire R) (h:AC u bank v):AC u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CK {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (combine op a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,Bc op c ha hb,fun _ h=>h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,Ba op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca:¬Constant a:=fun h=>c (Or.inl h)
    have cb:¬Constant b:=fun h=>c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AM _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem Bb {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AC u bank a) (hb:AC u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AC u bank x ∧ AC u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CD {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (comb d a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bb hd ha hb
  rw [e,← cx,← cy]
  exact CK roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BK {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ AC u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop=>exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv=>hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=CD roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=Bv a (kept kb b rest) ka
    have hlen' := Bv b rest kb
    rw [Ao] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [Ao,Ao]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AU (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem Af (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AU (observe v) ⟨j,hj⟩
theorem Bh (f:Wire Row):observe (table f) = f:=by funext r; exact AU f r
theorem obs_neg (a:Sig):observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β:Type} (f:α → β) (d:Bool) (a:α) (l:List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a:α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l) : (kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma Ab (a b:Sig) (U:Finset Sig) :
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
theorem list_run {u} {T:Sig} {k S} (h:Live u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (observe T) k (v.map observe):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h=>Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h=>Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr:rest.Nodup:=Finset.nodup_toList _
    have bm:=kept_nd kb b rest hr br
    have am:a ∉ mid:=by
      cases h:kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd:=kept_nd ka a mid bm am
    have ht:tail.toFinset = U:=by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact Ab a b U
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a :: b :: rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm=>(List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h=>Or.inr (Or.inr h.2.2))),
             fun h=>h.elim (fun ha' => Or.inl ha') (fun h=>h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj=>if ha':j = a then Or.inl ha' else if hb':j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem Ch (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bh]
theorem CH (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AU,Ai,AU,AU]; cases d <;> rfl
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AC u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AU _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AU _ i).trans (bit_one i).symm)
  · have:=Ch a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem BW {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub:∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start=>exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,CH] at sub
    have rep:=By d (Ac ha) (Ac hb)
    obtain ⟨k',S',hk,run',sub'⟩:=Bz (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def AN (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all AN = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [AN,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem CR {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (h:Reach u (roots.map observe) p bank) (hit:AC u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AN,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BW h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,Af,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem AV {u T k S} (h:Live u T k S) {r s:Row}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem BD {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub:∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated:∀ v ∈ roots,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=AV h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem Ap {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp=>exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases AI hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
def Lower (u:Bool) (roots:List Sig) (T:Sig) (L:Nat):Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (observe T) → L ≤ p
def AG (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def BR (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem Az {u roots T L} (hp:proper T) (nT:AN T = true) (nR:roots.all AN = true)
    (essential:∀ a ∈ roots,BR T roots a)
    (noRun:AG u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CR hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact BD run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem Aa {v:Sig} (hv:proper v):¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p:Nat):tbF w p = w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
def tbMask (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bit_W (r:Row) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i:Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i:Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i:Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem Ak (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
  unfold tbMask
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i=>by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z=>z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b:Nat):W (nb o a b) = bin o (W a) (W b):=by
  apply bit_ext; intro r; rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0:o = 0
  · subst h0; exact tb_land a b _
  by_cases h1:o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2:o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u:Bool) (o:Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _=>rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _=>rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0:o ≠ 0:=by omega
      have h1:o ≠ 1:=by omega
      have h2:o ≠ 2:=by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full:W full = one:=by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b:Nat} (ha:a < 2 ^ 64) (hb:b < 2 ^ 64) (h:W a = W b):a = b:=by
  have:=congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R:List Nat):List Sig:=R.map fun i=>W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat):Prop:=Lower u (rootsW R) (W T) L
def baseOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e=>decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i=>i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ AN (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all AN = true ∧
  (∀ a ∈ rootsW R,BR (W T) (rootsW R) a) ∧ proper (W T)
theorem Ah {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess:∀ a ∈ rootsW R,BR (W T) (rootsW R) a:=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩:=List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]; intro eq; simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv
      rw [bit_W,bit_W]
      have:=h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [AN,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [AN,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:AG u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=Ah hB
  exact Az b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem Bt {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem CW {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep:∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      AG u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    AG u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp=>exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h=>hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=BL tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,Bt (hn.erase _) b,Bt hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,hj.elim (fun h=>absurd h haj) (fun h=>h.elim (fun h=>absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩=>⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact Ab a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h=>(hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc:=Cb tail
    have len : (childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x=>Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem Bd (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem CM (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CN {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem Ca {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Bd,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CM]
def nth:List α → Nat → Option α
  | [],_=>none
  | x :: _,0=>some x
  | _ :: xs,n + 1=>nth xs n
theorem nth_mem:∀ {l:List α} {n:Nat} {x:α},nth l n = some x → x ∈ l
  | [],_,_,h=>by cases h
  | _ :: _,0,_,h=>by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h=>List.mem_cons_of_mem _ (nth_mem h)
def asc:List Nat → Bool
  | []=>true
  | [x]=>Nat.blt x (2 ^ 64)
  | x :: y :: l=>Nat.blt x y && asc (y :: l)
theorem asc_ok {l:List Nat} (h:asc l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil=>exact ⟨List.Pairwise.nil,fun _ h=>by cases h⟩
  | cons x l ih =>
    cases l with
    | nil=>simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv=>by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩:=ih h.2
      have hy:=List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem CU {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CJ (u T k):LevelN u T k []:=fun _ h=>by cases h
theorem BZ {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma AQ {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem AF {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AE {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bi {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AE rows) = kept k (AE rows a) (ws.map (AE rows)):=by cases k <;> rfl
theorem Au {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AE rows (comb d a b) = comb d (AE rows a) (AE rows b):=by unfold comb; split_ifs <;> rfl
theorem Br {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AE rows goal) s (ws.map (AE rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bi,Au] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AE rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AE rows)))
    (hl:∀ q bs,Reach u roots q bs → AC u bs (AE rows goal) → L ≤ q) :
    L + mass (ws.map (AE rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Br rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Ag (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AC u (roots.map observe) (AE f (observe a))) ∧
    ¬Constant (AE f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AE f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x=>Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d:Nat):List Nat → Nat
  | []=>0
  | v :: l=>Nat.add (cn d v) (sumc d l)
def mkPool (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | []=>P
  | c :: cs=>mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d:Nat) (vs:List Nat):List Nat:=vs.map fun v=>Nat.land (xN v) d
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=AE f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,AC u bank (RF f v)
theorem rf_apply (f:Row → Row) (v:Nat) (r:Row):RF f v r = v.testBit (f r).val:=bit_W _ _
theorem rf_land {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r; have h:=dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f:Row → Row}:RF f 0 = fun _=>false:=by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true):RF f d = fun _=>true:=by funext r; exact dom r
theorem rf_xor {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = inv (RF f m):=by
  funext r; have h:=dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:Constant (RF f v):=by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v = true):AC u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := AT hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AC u bank (RF f a)) (hb:AC u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AC u next (RF f (nb o a b)) ∧ ∀ v,AC u bank v → AC u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,Au]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bb (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AC u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem Cc {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>AM _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩:=pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next,h1,this⟩:=big
    obtain ⟨out,o1,o2⟩:=ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1,o2⟩
abbrev CutV:=Nat × Nat × Nat × List Nat
def cutNorm (u:Bool) (d v:Nat):Nat :=
  let nv:=Nat.xor d v
  bif u && Nat.blt nv v then nv else v
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  P.contains (cutNorm u d m)
def cutRest (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc=>some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    bif Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else bif avD u d P m then cutRest u d P vs acc
    else none
def keepC (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def cutEval (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:CutV):Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none=>false
  | some s0 =>
    let ma:=Nat.land a c.1
    let ca:=Nat.beq ma 0 || Nat.beq ma c.1
    bif ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb:=Nat.land b c.1
    let cb:=Nat.beq mb 0 || Nat.beq mb c.1
    bif kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz:=Nat.land z c.1
    let cz:=Nat.beq mz 0 || Nat.beq mz c.1
    let sum:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    bif cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    AC u bank (RF f v):=by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true:=by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm:cutNorm u d (Nat.land v d) ∈ P:=by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got:=hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    cases hn:u && Nat.blt (Nat.xor d (Nat.land v d)) (Nat.land v d)
    · rw [hn,Bool.cond_false] at got
      exact got
    · rw [hn,Bool.cond_true,rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out:=AT hn.1 got
      rwa [inv_inv'] at out
theorem Ax {u} {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,AC u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h=>by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv=>(by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h=>by
    unfold cutRest at h; dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.cond_false] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.cond_false] at h; cases h
      · simp only [ha,Bool.cond_true] at h
        obtain ⟨ih1,ih2⟩:=Ax dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,Bool.cond_true] at h
      obtain ⟨ih1,ih2⟩:=Ax dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (l:List Nat) :
    sumc d l ≤ mass (l.map (RF f)):=by
  induction l with
  | nil=>exact Nat.le_refl 0
  | cons v l ih=>rw [List.map_cons,Ao]; exact Nat.add_le_add (cn_ok dom v) ih
theorem Bu {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (AE f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AE f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AC u bank (AE f (observe (W T))) → c.2.1 ≤ p
theorem CV {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none=>rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=Ax dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.cond_false] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.cond_false] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a:=by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ AC u bank' (RF f (nb o a b)) ∧
        (∀ v,AC u bank v → AC u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.cond_false,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,Bool.cond_true,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h=>h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AE f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),AC u bank' v:=by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound:=BJ f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,Ao] at bound
    have m1:=Bu dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Bu dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem Bn {u d} {f:Row → Row} {bank P} (dom:∀ r,bit (f r) (W d) = true)
    (hP:PS u f bank P):PS u f bank (P.map (cutNorm u d)):=by
  intro v hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  cases hn:u && Nat.blt (Nat.xor d x) x
  · exact hP x hx
  · rw [Bool.cond_true,rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact AT hn.1 (hP x hx)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,Ag u R T s)
    (hC:C.all (fun c=>Nat.blt c.1 Z.length) = true):∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
  intro c hc
  obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hc
  have hi:q.1 < Z.length:=by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩:=hZ _ hm
  have ps:PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1):=by
    intro v hv'
    obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩:=Cc q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bn dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AP (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AU _ _
theorem CS (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AP,bit_bin]
theorem CT (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AP,AP,hr] at he
  exact he
theorem BE (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AP f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AP f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CE {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CT f onto
  obtain ⟨fz,fo⟩:=BE f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CS] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh=>hab (inj hh)) fresh ih
def hiM:Nat → Nat
  | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360
  | 3=>280375465148160 | _=>4294901760
def loM:Nat → Nat
  | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760
  | 3=>71776119077928960 | _=>281470681743360
def keM:Nat → Nat
  | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495
  | 3=>18374687579166474495 | _=>18446462598732906495
def shM:Nat → Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def swapN (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def CC (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BF:∀ (i:Fin 5) (r:Row),CC i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold CC; decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,AP,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))):=by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (BF ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd:decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3]; simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd:decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3]; simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i=>swapN i v) v
theorem Bx:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=Bx l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AP,AP,(BF ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CO {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
    (h:AG u (W T) k ((s.map (permN l)).map W).toFinset):AG u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp:∀ (l:List Nat) (hl:∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:AG u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      AG u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil=>intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
      have hs':AG u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2:permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r=>⟨sig i r,(BF ⟨i,hi⟩ r).2⟩
      have r2:=CE run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def only (l:List Nat) (p n a:Nat):Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD:=Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM:=Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q:KwD):KwM :=
  let ep0:=Nat.pow 2 q.1
  let en0:=Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwOK (T:Nat) (q:KwD):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
theorem Al (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t=>t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x:x % 2 = 0 ∨ x % 2 = 1:=Nat.mod_two_eq_zero_or_one x
      have hmod_y:y % 2 = 0 ∨ y % 2 = 1:=Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2:=by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0:=by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2:=Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2:=Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2:=by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1:=Nat.div_add_mod (x ^^^ y) 2
      have hd2:=Nat.div_add_mod (x + y) 2
      omega
theorem BS (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=Al (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem Aj {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AX (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=BS b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem BP {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem Bk {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem BQ {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs=>rw [← Bk hv]
  rw [AX,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem AR {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false:=by
  by_contra h
  have hm_eq:m = 2 ^ K - 1:=by
    apply Nat.eq_of_testBit_eq; intro idx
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
def mkRep (N:Nat):Nat → Nat
  | 0=>0
  | m + 1=>Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem BA (N:Nat):∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_=>by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx=>by
    have ih:=BA N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem BB (N:Nat):∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_=>by omega
  | m + 1,x,hx,i,j,hi,hj=>by
    have e:Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge:¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact BB N m x hx i' j (by omega) hj
def packU (blkM pow2N:Nat) (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w:Nat):∀ P:List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | []=>by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps=>by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,Ak]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w:Nat):∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_=>by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj=>by
    simp only [List.map_cons,packU,tb_lor,Ak]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false,Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj,decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge:i' * N + N + j ≥ N:=by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub:i' * N + N + j - N = i' * N + j:=by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w:Nat):List Nat → Nat
  | []=>0
  | m :: ms=>Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem Ar (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=Ar w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Ak]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem BO (w:Nat):∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj=>by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj=>by
    simp only [List.map_cons,packVraw,tb_lor,Ak]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false:=by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact BO w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem BU {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p=>Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q=>Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov:∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    AG uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=AR hlt hne
  have hQpos:0 < Q.length:=by
    by_contra hq0
    have he0:Q.length = 0:=by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i:=idx / Q.length
  let j:=idx % Q.length
  have hi:i < P.length:=Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj:j < Q.length:=Nat.mod_lt idx hQpos
  have eidx:i * Q.length + j = idx:=by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi:=List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj:=List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0:∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw=>hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=Ap run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=AV run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def An:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (An fuel mid (xs.take mid)) (An fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=An 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem As {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
    x ∈ Index.flatten tree:=by
  induction tree generalizing i with
  | nil=>contradiction
  | node tag left right hl hr =>
    cases tag with
    | inl xs=>exact nth_mem h
    | inr mid =>
      simp only [get16] at h
      split at h
      · exact List.mem_append_left _ (hl h)
      · exact List.mem_append_right _ (hr h)
theorem BV (xs:List α) (fuel n:Nat):Index.flatten (An fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [An]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List CutV:=t.1
def Tabs.kws (t:Tabs):List KwD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:Index CutV) (_kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c=>cutEval u k rest a b z ka kb c
    | none=>false)
  else
    let d:=Nat.sub i n1
    match nth perms (Nat.div d nl),get16 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w=>mem1 w s) else kd.all (fun w=>mem1 (permN l w) s))
    | _,_=>false
def suffOr:List (Nat × Nat × Nat × Nat) → List Nat
  | []=>[0]
  | (_,_,_,kw) :: ws=>match suffOr ws with | []=>[kw] | sf :: sfs=>Nat.lor kw sf :: sf :: sfs
def chkBr (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  bif Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => bif hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | []=>none
def AL (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none=>none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none=>none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none=>none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (bif Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none=>none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    bif Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else AL true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (bif Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else AL false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>none
    | some hs1 =>
    let z1:=Nat.lor a b
    bif Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else AL false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _=>x | []=>0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none=>none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs=>some hs
def goAK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs=>some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none=>none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs=>some hs
def mkWI (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM)
    (perms:List (List Nat)) (nx:Index (List Nat))
    (s hs:List Nat):Option (List Nat) :=
  bif !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def Am (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p=>Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n=>Nat.blt n 64 && !(T.testBit n)) = true
def Bj (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p=>Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n=>Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc:∀ c ∈ t.cuts,CutP u R T c) (h:Bj T t = true):TabsP u R T t:=by
  simp only [Bj,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem CL {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ s ∈ next,AG u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (_sub:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    AG u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
    | none=>rw [hp1] at hi; exact Bool.noConfusion hi
    | some l =>
      cases hn1:get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none=>rw [hp1,hn1] at hi; exact Bool.noConfusion hi
      | some s =>
        rw [hp1,hn1] at hi
        dsimp only at hi
        simp only [Bool.and_eq_true] at hi
        obtain ⟨hlen,hall0⟩:=hi
        have hall:∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true:=by
          cases hel:l.isEmpty
          · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
          · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
            have hl0:l = []:=by cases l with | nil=>rfl | cons _ _=>exact False.elim (Bool.false_ne_true hel)
            subst hl0; exact hall0
        have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
        have hlt5:∀ j ∈ l,j < 5:=by
          simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
        rw [← Bd]
        apply CO l hsym
        have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset:=by
          intro v hv
          rw [List.mem_toFinset,List.mem_map] at hv
          obtain ⟨y,hy,rfl⟩:=hv
          rw [List.mem_map] at hy
          obtain ⟨x,hx,rfl⟩:=hy
          have hm:=hall x hx
          obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
          rw [List.mem_toFinset]
          exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
        have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup:=by
          have hgen:∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup:=by
            intro kr
            induction kr with
            | nil=>intro _; exact List.nodup_nil
            | cons x xs ih =>
              intro hd
              simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
              refine ⟨?_,ih hd.2⟩
              rintro ⟨_,⟨y,hy,rfl⟩,he⟩
              exact hd.1 ⟨y,hy,Bx l hlt5 he⟩
          exact hgen _ (Ca nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ As hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact CV (ht.1 q (hct ▸ As hg)) ho4 nk hi
def WInv (u:Bool) (P Q:List Nat) (x:Nat × Nat × Nat × Nat):Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u:Bool) (P Q:List Nat) (mask:Nat) (l:List Nat):Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem Be (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
theorem AJ {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem AS {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb:=(hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu:u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1:x.1.testBit P[i] <;> cases hx2:x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u:Bool) (P Q:List Nat) {w:Nat} (hw:w < 2 ^ 64) :
    let vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length; set N:=Q.length
  set uw:=packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=packU_lt N w P
  have hvw:vw < 2 ^ (M * N):=BA N M (packVraw w (Q.map (Nat.pow 2))) (Ar w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact BP
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [BB N M (packVraw w (Q.map (Nat.pow 2))) (Ar w Q) i j hi hj,BO w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,BQ hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem CB (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Be u P Q
  | x :: xs,hxs=>by
    have ih:=CB u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
    have hx:=AS (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i=>by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact AJ hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using AJ hx ih
theorem Bf {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z]:=by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb:=hz_bit i j hi hj
  rw [hm] at eb
  cases hu:u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem kz_cov {u:Bool} {P Q:List Nat} {z uz vz:Nat}
    (hu_lt:uz < 2 ^ (P.length * Q.length)) (hv_lt:vz < 2 ^ (P.length * Q.length))
    (hz_bit:∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ BP
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,BQ hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem AO (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    AG u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.cond_false] at hbr
    cases hs with
    | nil=>cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact CL ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact BU ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem Bl {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:AL u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    AG u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
    have n1:=kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2:W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W):=by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub:W z ∈ (a :: b :: (prefWs ++ bsWs)).map W:=by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub:∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases CN hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold AL at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=ct
  set kwms:=toC16 (t.kws.map mkKwM)
  set m0:=Nat.lor kRest kz
  cases h1:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none=>rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none=>rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none=>rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AO (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AO (prefWs ++ bsWs) a b z true true) h1
theorem CF {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {ct:Index CutV} {nx:Index (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next) (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s:∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    AG u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    Bl ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (AS ha) (AS hb) (kz:=kz) hkz (hs:=hs1) (hs' := hs2) hchk
  have ha_u:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else AL false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hr0
          have hkz:=Bf (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=AQ hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.cond_false] at hpk
          have hkz:=Bf (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj=>by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (bif Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none=>rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (bif Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none=>rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (bif Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else AL true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none=>rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.cond_false] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Aj ua ub _ ha.1) (@Aj va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AX,AX,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Aj ub ua _ hb.1) (@Aj vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AX,AX,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat}
    {a ua va kaM:Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r:=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil=>cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ x ∈ tl,WInv u P Q x:=fun x hx=>hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=CB u P Q tl htl
      unfold goBK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=AJ hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none=>rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:Index CutV} {kwms:Index KwM}
    {perms:List (List Nat)} {nx:Index (List Nat)} {s:List Nat} {P Q:List Nat} :
    ∀ (ws:List (Nat × Nat × Nat × Nat)) (wsWs prefWs:List Nat) (prefK:Nat) (hs hs_out:List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW:List Nat) (kRest:Nat) (hs' hs_r:List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r):=by
  intro ws
  induction ws with
  | nil=>intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil=>cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl:∀ z ∈ tl,WInv u P Q z:=fun z hz=>hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst:suffOr tl with
      | nil =>
        have:∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l=>by
          cases l with | nil=>decide | cons hd tl=>unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none=>rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1:=by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=AJ (AS hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    AG u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=Ah hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,Bool.cond_true] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.cond_false] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=CU ha
    have lt:=(asc_ok ha).2
    have hTm:W T ∉ s.map W:=by
      intro hm; obtain ⟨x,hx,e⟩:=List.mem_map.mp hm
      have:=W_inj (lt x hx) b.1 e; subst this
      have:mem1 x s = true:=List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo:=s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst:winfo.map Prod.fst = s:=by
      rw [List.map_map]; exact (List.map_congr_left fun _ _=>rfl).trans (List.map_id s)
    have hwinfo:∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply CW ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h=>hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo,xa.1 = a:=by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩:=List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ winfo,xc.1 = c:=by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩:=List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩:=ha_ex
    obtain ⟨xc,hxc,exc⟩:=hc_ex
    have hne_xc:xa.1 ≠ xc.1:=by rw [exa,exc]; exact hac
    have allM_eq:Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1:=rfl
    have hgo':goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (Be u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair:∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        AG u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact CF ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=CX hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem Ay {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    Am u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold Am at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none=>rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact Ay hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:Index CutV) (kwms:Index KwM):Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  Index.flatten cuts = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem AD {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hf:Index.flatten cuts = t.cuts)
    (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem BI {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx:Index (List Nat)}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx : (Index.flatten nx) = next)
    (h:Am u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact Ay hB ht ecuts hnx hI Wpart hs h
def fOf (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def AH:List Sig:=rootsW [0,1,2,3,4,5]
def sample (r:Row) (i:Fin 6):Bool:=bit r (AH.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 6=>AH.getD i.val zero) = AH:=rfl
theorem sampled (r:Row):List.ofFn (sample r) = AH.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
theorem ti_row:∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb:∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem CA (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Cg (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (CA r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Cg]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,Bo _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem Bs (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [CA]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0:=bif b0 then 1 else 0
  set a1:=bif b1 then 1 else 0
  set a2:=bif b2 then 1 else 0
  set a3:=bif b3 then 1 else 0
  set a4:=bif b4 then 1 else 0
  set a5:=bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1:=by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2:=by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3:=by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4:=by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5:=by cases b5 <;> rfl
  have c0:a0 ≤ 1:=by cases b0 <;> decide
  have c1:a1 ≤ 1:=by cases b1 <;> decide
  have c2:a2 ≤ 1:=by cases b2 <;> decide
  have c3:a3 ≤ 1:=by cases b3 <;> decide
  have c4:a4 ≤ 1:=by cases b4 <;> decide
  have c5:a5 ≤ 1:=by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩=>change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem CG (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Bs]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CI {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CG x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k AH.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=Ah hB
  have goalEq : (execute C.gates AH).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r:Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm:nrm u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0]; exact (fun hh=>Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr:full.testBit r.val = true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates AH) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates AH legal mono b.2.2.2.2.2 (out.resolve_right (fun h=>h b.2.2.2.2.2))
  unfold AH at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S = AH.toFinset:=by
    ext a; constructor
    · exact fun h=>List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact BD run AH a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k AH.toFinset:=by
  intro k small run
  have nd:AH.Nodup:=(Ah hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BK (Aa (Ah hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem CY (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem AY (gs:List Gate) (hgs:∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (hlen:a.length = b.length) (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil=>exact fun i hi=>hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt:j < a.length
    · have hltb:j < b.length:=hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq:j = a.length:=by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact CY g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs:List Gate)
    (legal:∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno:∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma BH (gs:List Gate) (h:gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false):=by
  induction gs with
  | nil=>simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg:isNot g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩:=ih h
      refine ⟨g :: pre,g',post,by rw [eq]; rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0:gs.countP isNot = 0:=by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx:isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma Aw (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g=>w ++ [g.op.eval (g.inputs.map fun j=>w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil=>exact Nat.add_zero _
  | cons g gs ih=>simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma Av (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6=>p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6=>q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i:=congrArg (fun z=>z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma Bg {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
    (hle:∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true:=by
  intro i hi
  by_cases hlt:i < wa.length
  · have hltb:i < wb.length:=hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq:i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Ad (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle:∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j=>wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j=>wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil=>simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma Bm (gs:List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length:=by
  induction gs with
  | nil=>exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem BG {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
    (hnm:nm2OK T p0 p1 p2 p3 = true)
    (hB:baseOK Tp [0,1,2,3,4,5] E = true)
    (hf:LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  have h12:p1 &&& p2 = p1:=Nat.eq_of_beq_eq_true h12'
  have h23:p2 &&& p3 = p2:=Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have twoNots:2 ≤ C.gates.countP isNot:=by
    by_contra hlt2
    have hle1:C.gates.countP isNot ≤ 1:=by omega
    let x:=fun p:Nat=>List.ofFn fun i:Fin 6=>p.testBit i
    have eval_bit:∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno:∀ g ∈ C.gates,isNot g = false:=fun g hg=>Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        AY C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (Av p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=BH C.gates h1
      have lgpre:∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost:∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq=>legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate)=>w ++ [q.op.eval (q.inputs.map fun j=>w.getD j false)]
      let preW:=fun p:Nat=>pre.foldl stepW (x p)
      let gval:=fun p:Nat=>g.op.eval (g.inputs.map fun j=>(preW p).getD j false)
      have wsplit:∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01:∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (Av p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (Av p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AY pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (Av p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [Aw,Aw]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [Aw,Aw]; simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=Ad g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=Ad g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=Bg l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply AY post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Bg l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AY post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=Bm C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h=>Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | n + 1,w=>Nat.mod w base :: hintWord base n (Nat.div w base)
def CZ (base width:Nat) (words:List Nat):List Nat :=
  words.flatMap (hintWord base width)
def mapCode (m i:Nat):Nat:=Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r:Nat):Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r:Nat):Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def BM (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat)
    (vs:List Nat) (m:Nat) (fl:Bool):Bool :=
  vs.all R.contains &&
  R.all (fun i=>let c:=mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r=>tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r=>let q:=mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b:baseOK G R' E' = true) (lo:LowN true R' G k)
    (h:BM R T R' G d vs m fl = true):Ag true R T (d,k,vs,fl):=by
  have bp:=Ah b
  simp only [BM,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩:=h
  let f:Row → Row:=fun r=>⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r:Row):bit (f r) (W d) = true:=(bit_W _ _).trans (ht r.val r.isLt).1
  have hs:∀ a ∈ rootsW R,AC true ((rootsW R').map observe) (AE f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hj,he⟩:=hm i hi
    let c:=mapCode m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = mapValue c r at he
    cases hc:Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad=>by rw [hc] at hbad; cases hbad)
      let j:=Nat.sub (Nat.div c 2) 1
      have av:AC true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:AE f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp:tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact AT rfl av
  have e:AE f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
    funext r
    have hr:=(ht r.val r.isLt).2
    change bit (f r) (W T) = _
    rw [bit_W]
    cases fl
    · simp only [Bool.xor_false] at hr
      exact hr.trans (bit_W _ _).symm
    · simp only [Bool.xor_true] at hr
      change T.testBit (mapRow m r.val) = !(bit r (W G))
      rw [bit_W,← hr,Bool.not_not]
  refine ⟨⟨f,rootsW R',hd,hs,?_,?_⟩,hv⟩
  · rw [e]
    cases fl
    · exact Aa bp.2.2.2.2.2
    · intro hc
      apply Aa bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact AZ hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change AC true bank (inv (observe (W G))) at ha
      have hh:=AT rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem Bq {R T d k vs fl} (h:Ag true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,AC true dst (AE f a)) {a}
      (ha:AC true src a):AC true dst (AE f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AC true dst (inv (inv (AE f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,AC true dst (AE f a):=by
    intro q ws run
    induction run using Reach.ind with
    | start =>
      refine ⟨_,Reach.start,?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
      exact hs x hx
    | @two p bank a b op hr h1 h2 ih =>
      obtain ⟨dst,hd,hv⟩:=ih
      refine ⟨_,Reach.two op hd (liftAvailable hv h1) (liftAvailable hv h2),?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have eq:AE f (combine op a b) = combine op (AE f a) (AE f b):=by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact AM _ (hv a ha)
  obtain ⟨dst,hr,hv⟩:=liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n:Nat) (ws:List Nat):List Nat:=CZ b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def Bw (dict:PackedIx) (i:Nat):Option Nat :=
  let (len,bits,width,words):=dict
  bif Nat.blt i len then
    (get16 words (Nat.div i width)).map fun word =>
      Nat.land (Nat.shiftRight word (Nat.mul bits (Nat.mod i width))) (Nat.sub (Nat.shiftLeft 1 bits) 1)
  else none
def PX (radix len b n:Nat) (ws:List Nat):Nat × PackedIx :=
  (radix,WX len b n ws)
def AW (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=AW w
    let d:=AW (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,AW (Nat.div w 65536)]
      | _=>[a,d,AW (Nat.div w 65536),AW (Nat.div w 16777216)])
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map AW
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
def wireRows (dict:PackedIx) (bound:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    bif Nat.blt x bound then wireRows dict bound xs ((Bw dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=CJ true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=BZ hd he
def Aq:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (Aq l) (Aq r)
theorem BY (xs:Index α) : (Aq xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact BV xs 16 xs.length
    | inr n=>simp only [Aq,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:Am true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (Aq nx) d hs = true) :
    L T (k + 1) d :=
  BI hs hc hp hn ((BY nx).trans hx) h
abbrev Code:=BinaryTree (Option Nat)
abbrev V (value:Nat):Code := .node (some value) .nil .nil
abbrev J (left right:Code):Code := .node none left right
def BT:Nat → Nat → List Nat → List Code → Code
  | 0,_,_,t :: _=>t
  | 0,_,_,[] => .nil
  | fuel + 1,w,xs,ts =>
    let rest:=Nat.shiftRight w 1
    bif Nat.beq (Nat.land w 1) 0 then
      match xs with
      | x :: more=>BT fuel rest more (V x :: ts)
      | [] => .nil
    else
      match ts with
      | r :: l :: more=>BT fuel rest xs (J l r :: more)
      | _ => .nil
def K (len shape b n:Nat) (ws:List Nat):Code :=
  BT len shape (U b n ws) []
def readCode:Code → Nat → Nat × Nat
  | .nil,w=>(0,w)
  | .node (some v) _ _,w=>(v,w)
  | .node none l r,w =>
    bif Nat.beq (Nat.land w 1) 0 then readCode l (Nat.shiftRight w 1) else readCode r (Nat.shiftRight w 1)
def BX (tree:Code) (escape bits mask:Nat):Nat → Nat → List Nat
  | 0,_=>[]
  | fuel + 1,w =>
    bif Nat.ble w 1 then [] else
      let (v,rest):=readCode tree w
      bif Nat.beq v escape then Nat.land rest mask :: BX tree escape bits mask fuel (Nat.shiftRight rest bits)
      else v :: BX tree escape bits mask fuel rest
def Y (tree:Code) (escape b:Nat) (ws:List Nat):List Nat :=
  ws.flatMap (BX tree escape (Nat.log2 b) (Nat.sub b 1) 512)
def G (base:Nat) (pairs:Nat × PackedIx) (tokens:List Nat):List Nat :=
  tokens.flatMap fun h =>
    bif Nat.blt h base then [h]
    else match Bw pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
abbrev AA R T (ss:List SliceD) := ∀ s ∈ ss,Ag true R T s
theorem zNil {R T}:AA R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:Ag true R T s) (hs:AA R T ss) :
    AA R T (s :: ss):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha:AA R T a) (hb:AA R T b) :
    AA R T (a ++ b):=by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev Bp T R E:=baseOK T R E = true
abbrev Lo R T k:=LowN true R T k
abbrev Cf R T E (t:Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (Index.leaf [])
def cutIndex (z:List SliceD):Index (Nat × List (Nat × Nat × Nat)) → Index CutV
  | .nil => .nil
  | .node (.inl xs) _ _=>Index.leaf (xs.map (mkCut true z))
  | .node (.inr k) l r=>Index.branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem AB (z b):Index.flatten (cutIndex z b) = (Index.flatten b).map (mkCut true z):=by
  induction b with
  | nil=>rfl
  | node tag l r hl hr =>
    cases tag with
    | inl xs=>rfl
    | inr k=>simp only [cutIndex,Index.branch,Index.flatten,hl,hr,List.map_append]
def Wd:PackedIx:=WX 340 18446744073709551616 32 [0x44004400440044000ffff0000ffff0000f00f0000f00f0000f0000000f0000000ccccc000ccccc000c00cc000c00cc000c000c000c000c0000fff00000fff00000ffcc0000ffcc0000ffaa0000ffaa0000ff880000ff880000ff440000ff440000ff0c0000ff0c0000fcfc0000fcfc0000f0f00000f0f00000cccc0000cccc0000cc880000cc880000cc440000cc440000aaee0000aaee0000aaaa0000aaaa0000aa220000aa22000088cc000088cc0000888800008888000044440000444400000f0c00000f0c00000c0c00000c0c000000cc000000cc00000000ffffaaaa00000000ffaaffaa00000000aaffaaaa00000000aaaaaaaa00000000aaaa2222,0x30003000300030002aa02aa02aa02aa020202020202020200ffffaa00ffffaa00ffcc8800ffcc8800ffaaaa00ffaaaa00ff888800ff888800ff00f000ff00f000ff00aa00ff00aa00ff008800ff008800ff004400ff004400ff000c00ff000c00ff0000aaffaaaa00ff000000ff000000fc00fc00fc00fc00fc00f000fc00f000fa00fa00fa00fa00f000f000f000f000ee00ee00ee00ee00ec00ec00ec00ec00ccaaee00ccaaee00cc00cc00cc00cc00cc00c000cc00c000cc004400cc004400aaccee00aaccee00aa00ee00aa00ee00aa00aa00aa00aa00aa002200aa002200880088aaaaaaaa0088008800880088005500440055004400440044aaee2266,0xfff0f0f00ff00000fcf0fcf00cc00cc0f0ff0f00f0ff0f00f0fcfcf0000cccc0f0f0f0f04040c0c0f0f0f0f040404040f0f0f0f000c000c0f0f0f0f000400040f0f0f0f00000c0c0f0f0f0f000000000f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0c0f000f0c0f000f0a0f0a0f0a0f0a0f000f0c0f000f0c0f000f000f000f000e0e0e0e0e0e0e0e0d0c0d0c0d0c0d0c0cff0c0c0cff0c0c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0c0b0a0b0a0b0a0b0a0aaa0aaa0aaa0aaa0a2a0a2a0a2a0a2a0a0e0a0e0a0e0a0e0a0a0a0a0a0a0a0a0808080808080808050a050a050a050a0500050005000500,0x55005544550055445500550055005500545454545454545450f050f050f050f050505050505050504fff4f4f44ff44444f4f4f4f444444444c4c4c4c4c4c4c4c44ff444444ff444444ee446644ee446644cc44cc44cc44cc44cc444444cc44444444cccceeeeeeee4444cccc4444cccc4444444444444444444400004444000044004444440044443c3c3c3c3c3c3c3c3333333033333330333330303333303033330000333300003330fff03330fff0333033303330333033223322332233223300330033003300323232323232323230303030303030302a2a2a2a2a2a2a2a22a222a222a222a22222aaaa2222aaaa22222222222222221100110011001100,0xaa00aaaa00000000aa00aa00aa00aa00aa002266aa002266aa002222aa002222a8a8a8a8a8a8a8a8a0eca0ecaaeeaaeea0e0a0e0aaeeaaeea0e0a0e0a0e0a0e0a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a02020aaaa2222a020a020aa22aa22a000a0a0aa00aaaa8a8a8a8a8a8a8a8a88ff888888ff888888cc888888cc888888aa88aa88aa88aa8888cccc8888cccc888888888888888888880000888800008800888888008888808080808080808077770000777700005f4c5f4c5f4c5f4c5f005f005f005f0055aa55aa55aa55aa555500445555004455550000555500005554555455545554555055505550555055445544554455445500dd88ffaaffaa,0xbbaabbaabbaabbaabb00bbbb00000000b0b0b0b0b0b0b0b0afaaafaaafaaafaaaeaeaeaeaeaeaeaeab00ab00ab00ab00aaffaaaaaaffaaaaaaffaaaa00000000aaeeaaeeaaeeaaeeaaeeaaee00cc00ccaaeeaaee00000000aaee22eeaaee22eeaaee22ee00cc00ccaaee2266aaee2266aaee2222aaee2222aaee0000aaee0000aaaaeeeeaaaaeeeeaaaaaaeeaaaaaaeeaaaaaaaaaaaaaaaaaaaaaaaa00008888aaaaaaaa00000000aaaa2222aaaa2222aaaa222200000000aaaa0088aaaa0088aaaa0000aaaa0000aaa0aaa0aaa0aaa0aa88aa88aa88aa88aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00eeeeaa00eeeeaa00aaeeaa00aaeeaa00aaaaaa00aaaa,0xececececececececeaeaeaeaeaeaeaeaddccddccddccddccdd00dd00dd00dd00d0d0d0d0d0d0d0d0cfcfcccccfcfcccccfcccfcccfcccfcccececececececececcfcccfcccfcccfccceecceecceecceeccccccccccccccccccccccc0ccccccc0cccccc88cccccc88cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc4444cccc4444cccc0044cccc0044cccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88cc44cc44cc44cc44cc0ccc0ccc0ccc0ccc00cccccc00cccccc00cc88cc00cc88cc00cc44cc00cc44c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0bcbcbcbcbcbcbcbcbbbbbbbb00000000bbbb333300000000bbbb0000bbbb0000,0xfafafafafafafafafaf0faf0faf0faf0f8f8f8f8f8f8f8f8f5f0f5f0f5f0f5f0f5c4f5c4f5c4f5c4f3f3f300f3f3f300f3f3f0f0f3f3f0f0f3f30000f3f30000f3f0f3f0f3f0f3f0f2f2f2f2f2f2f2f2f0fff0f0f0fff0f0f0f0fffcf0f0fffcf0f0fcfcf0f0fcfcf0f0f0f0fffffafaf0f0f0f0fffafffaf0f0f0f0fafffafaf0f0f0f0fafafafaf0f0f0f0fafaf2f2f0f0f0f0f0f0f0f0f0f00000f0f00000f0c0ffccf0c0ffccf0c0f0c0f0c0f0c0f0a0f0a0ffaaffaaf0a0f0a0f0a0f0a0f0a03020ffaa3322f000f0f0ff00fffaf000f0f0fa00fafaf000f000f000f000eeeeeeeeeeeeeeeeeeeeaaaaeeeeaaaaeecceecceecceeccee00ee00ee00ee00,0xff550044ff550044ff54ff54ff54ff54ff44ffff44444444ff44ff44ff44ff44ff444444ff444444ff33ffbb00000000ff33ff3300000000ff33aa22ff33aa22ff30ff30ff30ff30ff22ff22ff22ff22ff0fff00ff0fff00ff0cff0cff0cff0cff0aff0aff0aff0aff00ffccff00ffccff00ffbb00000000ff00ffaaff00ffaaff00ffaa00000000ff00ff88ff00ff88ff00ff44ff00ff44ff00ff0cff00ff0cff00ff00ff00ff00ff005500ff005500ff000000ff000000fefefefefefefefefef0fef0fef0fef0feaafeaafeaafeaafcfcfcfcfcfcfcfcfcfcf0f0fcfcf0f0fcfc0000fcfc0000fca8fca8fca8fca8fc54fc54fc54fc54fc00fc00fc00fc00,0xffff0c0cffff0c0cffff00ccffff00ccffff00aaffff00aaffff0088ffff0088ffff0044ffff0044ffff0000ffff0000fffcfffcfffcfffcfffcfff0fffcfff0fffcf0f0fffcf0f0fffafffafffafffafff3ff00fff3ff00fff0fffcfff0fffcfff0fff0fff0fff0fff0ff00fff0ff00fff03330fff03330fff00000fff00000ffeeffeeffeeffeeffccffccffccffccffccff00ffccff00ffccf0c0ffccf0c0ffcc0000ffcc0000ffc0ffccffc0ffccffc0ffc0ffc0ffc0ffbbffbb00000000ffaaffaaffaaffaaffaaffaa00000000ffaaff22ffaaff22ffaa3322ffaa3322ffaa332200000000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff770000ff770000,0xfffffffff0f0f0f0ffffffff4444ccccffffffff44444444ffffffff00cc00ccffffffff00440044ffffffff0000ccccffffffff00000000fffffff0fffffff0ffffffaaffffffaaffffff88ffffff88ffffff00ffffff00fffffcfcfffffcfcfffff0f0fffff0f0ffffccccffffccccffffcc88ffffcc88ffffaaaaffffaaaaffff8888ffff8888ffff4444ffff4444ffff333300000000ffff0f0cffff0f0c]
def n0T:=0x2e2e2e2e2e2e2e2e
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 4 4 n0X:=AD n0B n0tp (AB _ _) (by decide +kernel)
def n0d2:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 3:=by
  have f2:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 1) rfl rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 []) (by decide +kernel))
  exact AF n0B q2 (by decide +kernel)
def n1T:=0x606060606060606
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 2 6 n1X:=AD n1B n1tp (AB _ _) (by decide +kernel)
def n1d1:=F Wd 340 ((U 512 56 [0x1057fd509043]).take 5)
def n1x1:=(B n1d1)
def n1d2:=F Wd 340 ((U 512 56 [0x415daadaa3b5aa43]).take 7)
def n1x2:=(B n1d2)
def n1d3:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AF n1B q3 (by decide +kernel)
def n2T:=0x2e002e002e002e
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 4 12 n2X:=AD n2B n2tp (AB _ _) (by decide +kernel)
def n2d3:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 2 512 []) (by decide +kernel))
  exact AF n2B q3 (by decide +kernel)
def n3T:=0x1a1a1a1a1a1a1a1a
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 3 5 n3X:=AD n3B n3tp (AB _ _) (by decide +kernel)
def n3w:Code:=K 23 0x7c9868 512 455 [0x6f35588bd38996c8edaa555c6ad]
def n3d1:=F Wd 340 ((U 512 56 [0xed6f5517aad]).take 5)
def n3x1:=(B n3d1)
def n3d2:=F Wd 340 (Y n3w 356 512 [0xa54dcc9bc8b])
def n3x2:=(B n3d2)
def n3d3:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1:L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AF n3B q3 (by decide +kernel)
def n4T:=0x2ce02ce02ce02ce
def n4R:List Nat:=[0,1,2,3]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4z0:List SliceD:=[(0xaaaa,3,[2,1,3],false)]
def n4Z:List SliceD:=n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  (show AA n4R n4T n4z0 from zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil))
def n4C:=(BC (JC 16 1 0x0))
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 1 6 10 n4X:=AD n4B n4tp (AB _ _) (by decide +kernel)
def n4d3:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f3:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 2) rfl rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n4B q3 (by decide +kernel)
def n5T:=0x24e024e024e024e
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x624) n0B n0L (by decide +kernel)) (zNil)))
def n5C:=(BC (JC 16 2 0x80))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 2 5 11 n5X:=AD n5B n5tp (AB _ _) (by decide +kernel)
def n5d3:=F Wd 340 ((U 256 64 [0xedd5ad2a]).take 4)
def n5x3:=(B n5d3)
def n5d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 5:=by
  have f3:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 2) rfl rfl
  have q3:L n5T 3 n5d3:=(f3 n5d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n5d3.length:=by decide +kernel
  have f4:=S n5cfg (nx:=n5x3) q3 e3 rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact AF n5B q4 (by decide +kernel)
def n6T:=0xee0ee000ee0ee
def n6R:List Nat:=[0,1,2,3,4]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,5,21)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0x55555555,4,[3,2,4,1],false)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  (show AA n6R n6T n6z0 from zCons (mkMap (m:=0x63490) n2B n2L (by decide +kernel)) (zNil))
def n6C:=(BC (JC 16 1 0x0))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[],[1,2,3,5,6,7,13,14,15,17,18,19],[0,4,8,9,10,11,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 1 12 20 n6X:=AD n6B n6tp (AB _ _) (by decide +kernel)
def n6d4:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 5:=by
  have f4:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 3) rfl rfl
  have q4:L n6T 4 n6d4:=(f4 n6d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n6B q4 (by decide +kernel)
def n7T:=0x25a025a025a025a
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n7Z:List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n1B n1L (by decide +kernel)) (zNil))))))
def n7C:=(BC (JC 64 11 0x11c14626045251012105049418008))
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 11 5 11 n7X:=AD n7B n7tp (AB _ _) (by decide +kernel)
def n7w:Code:=K 43 0x73e2646e4c8 512 455 [0x1dad5178b8f643b2562af5699ab6a9277fb913c96439348d0b]
def n7d3:=F Wd 340 (Y n7w 356 512 [0xf652c76161bb6eecfd])
def n7x3:=(B n7d3)
def n7d4:=F Wd 340 (Y n7w 356 512 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n7x4:=(B n7d4)
def n7d5:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 6:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3:4 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4:L n7T 4 n7d4:=(f4 n7d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4:10 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5:L n7T 5 n7d5:=(f5 n7d5 (U 32 102 [0x1aba44000002000400000429c1cc93c0000020]) (by decide +kernel))
  exact AF n7B q5 (by decide +kernel)
def n8T:=0x12a012a012a012a
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,3,2],false),(0xa5a5,4,[0,3,1],false),(0xc3c3,4,[0,3,1],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4262) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n1B n1L (by decide +kernel)) (zNil))))))
def n8C:=(BC (JC 64 15 0x11c944058510245848c16a23091c1428484921060608400))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[[],[1]],[1,3,5,8],[0,2,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 15 4 12 n8X:=AD n8B n8tp (AB _ _) (by decide +kernel)
def n8w:Code:=K 129 0x1de436e4c9e4c9c991bf24c9c329791a8 512 455 [0x10b82b8cfc43ab552ab578f44e110783401d0e06cb61accc5e2e94a9b479f4f867291308e4176b547e3e188b5badc409d4d061259004b2e4f4cdfcff7b2b5c2cb431464e4d27d925f58]
def n8d2:=F Wd 340 ((U 512 56 [0x1aa4baab548225]).take 6)
def n8x2:=(B n8d2)
def n8d3:=F Wd 340 (Y n8w 356 512 [0x19be51568fe9853d32307ddedf97dc4dd32df26a819f1303fa751fd20a7ccd6ff6346cf9cfa34a12fc4be0966e964eb69d634edad3adee86374a1bb037a7352a,0x51e2d4705bf2a71a457bdf178de5559512faa76f8ab8d394b0f9da74b06758b67e2])
def n8x3:=(B n8d3)
def n8d4_0:=F Wd 340 (Y n8w 356 512 [0x9a01f5e74a0697d4a3a69d32d3a11703e74429a395f2ef6ff7a6f386b7e981b3e746a3e74fd1f3a5e8f9d0f47cbbda50100e74de765bc072ce96f4e986f38daa,0x10aaf9ba5f274be7cabe5cabe6cbb52e4cba8e5c6f3b4b0f9d24a68e76f8b52808073a647ce8253e74e29f3a6d1a39dbce9a74cad9f3a314f9992d1940faf3a18,0x29784bf12f825a456b399000801006afd7d575e952be7c2f9])
def n8d4_1:=F Wd 340 ((U 512 56 [0x24f0babc2dfeed71b56a93385c15aaad]).take 14)
def n8d4:=(n8d4_0 ++ n8d4_1)
def n8x4:=(I 64 (B n8d4_0) (B n8d4_1))
def n8d5:=F Wd 340 (Y n8w 356 512 [0x94047d7fb2be5de87ce991f3a5b3e74c0f9d0d9f3a2a])
def n8x5:=(B n8d5)
def n8d6:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 7:=by
  have f2:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 1) rfl rfl
  have q2:L n8T 2 n8d2:=(f2 n8d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n8d2.length:=by decide +kernel
  have f3:=S n8cfg (nx:=n8x2) q2 e2 rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 32 102 [0x62d303c1f1]) (by decide +kernel))
  have e3:40 = n8d3.length:=by decide +kernel
  have f4:=S n8cfg (nx:=n8x3) q3 e3 rfl
  have q4:L n8T 4 n8d4:=(A (f4 n8d4_0 (U 128 73 [0x114b578106a14810849311428c1914515288020842006200010676e8600700843800808483c4378448a420245c93024c999820560f7edcbaa2aac80f20fa002,0x18535218196c61a80662072707312039805205081069b6809881027c2172c004081c8d74c069230102b1b5e04a59194cc002294ac1030004a012604993]) (by decide +kernel)) (f4 n8d4_1 (U 64 85 [0x25041144133]) (by decide +kernel)))
  have e4:67 = n8d4.length:=by decide +kernel
  have f5:=S n8cfg (nx:=n8x4) q4 e4 rfl
  have q5:L n8T 5 n8d5:=(f5 n8d5 (U 256 64 [0x20226001b4004761c3b031d02021f0f21030303031e20840347030203000003018f3f03030203105a531712131116140f5b521848160203810200013e003514,0x10101010000247a67372f143936302f020270034d87380200002d0190447b001514121311312f352f021c8503005f42014831020226022325080810241d0202,0x27f026b6c6a0149003c00313031163936219464511b1a4a45024f04040092040404040000002e0146341f0262005f1949430322460200910600010118512050,0x2b2c2a044a028002254b69006900000000923201493a173700911615282927038c]) (by decide +kernel))
  have e5:9 = n8d5.length:=by decide +kernel
  have f6:=S n8cfg (nx:=n8x5) q5 e5 rfl
  have q6:L n8T 6 n8d6:=(f6 n8d6 (U 64 85 [0x4428026805c008054048f593090742019500]) (by decide +kernel))
  exact AF n8B q6 (by decide +kernel)
def n9T:=0x1a001a001a001a
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n9Z:List SliceD:=n9z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  (show AA n9R n9T n9z0 from zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zNil))
def n9C:=(BC (JC 16 5 0x4614514214110))
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 5 3 13 n9X:=AD n9B n9tp (AB _ _) (by decide +kernel)
def n9d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 5:=by
  have f4:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 3) rfl rfl
  have q4:L n9T 4 n9d4:=(f4 n9d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact AF n9B q4 (by decide +kernel)
def n10T:=0x7f007f007f007f0
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x6241) n3B n3L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 5 0x4714412312110))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 5 7 9 n10X:=AD n10B n10tp (AB _ _) (by decide +kernel)
def n10d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 5:=by
  have f4:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 3) rfl rfl
  have q4:L n10T 4 n10d4:=(f4 n10d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n10B q4 (by decide +kernel)
def n11T:=0x1aa01aa01aa01aa
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zNil))
def n11C:=(BC (JC 16 5 0x4714412312110))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 5 5 11 n11X:=AD n11B n11tp (AB _ _) (by decide +kernel)
def n11d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 5:=by
  have f4:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 3) rfl rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact AF n11B q4 (by decide +kernel)
def n12T:=0x730f0000730f0
def n12R:List Nat:=[0,1,2,3,4]
def n12E:List (Nat × Nat × Nat):=[(0,18,19),(1,12,14),(2,0,4),(3,6,14),(4,0,16)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12z0:List SliceD:=[(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,7,[2,1,3,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,5,[2,0,4,3],false),(0xff00ff,5,[0,1,2,4],false),(0x22222222,4,[2,3,4],false),(0x44444444,4,[2,4,3],false),(0xf00ff00f,6,[4,0,2,1],false)]
def n12Z:List SliceD:=n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  (show AA n12R n12T n12z0 from zCons (mkMap (m:=0x68240) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86241) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x68214) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46210) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x26684) n7B n7L (by decide +kernel)) (zNil)))))))))
def n12C:=(BC (JC 64 15 0x1ac969258c962258496027841250200828c18))
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[4,5,6,7,12,13,16,17,18],[0,1,2,3,8,9,10,11,14,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 15 9 23 n12X:=AD n12B n12tp (AB _ _) (by decide +kernel)
def n12d7:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 8:=by
  have f7:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 6) rfl rfl
  have q7:L n12T 7 n12d7:=(f7 n12d7 (U 16 128 [0xe3d3cba93873060606030606521241341523241521510041]) (by decide +kernel))
  exact AF n12B q7 (by decide +kernel)
def n13T:=0x1818181818181818
def n13R:List Nat:=[0,1,2]
def n13E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 0 2 6 n13X:=AD n13B n13tp (AB _ _) (by decide +kernel)
def n13w:Code:=K 41 0x1cb9327c4c8 512 455 [0xd5aa2b5ecdf5ea6d2c7b33194c861aab8d1a43b2559feed]
def n13d2:=F Wd 340 (Y n13w 356 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n13x2:=(B n13d2)
def n13d3:=F Wd 340 (Y n13w 356 512 [0x11122deb3dc59e999e82cf5e67ba])
def n13x3:=(B n13d3)
def n13d4:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 5:=by
  have f2:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 1) rfl rfl
  have q2:L n13T 2 n13d2:=(f2 n13d2 (U 2 512 []) (by decide +kernel))
  have e2:8 = n13d2.length:=by decide +kernel
  have f3:=S n13cfg (nx:=n13x2) q2 e2 rfl
  have q3:L n13T 3 n13d3:=(f3 n13d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = n13d3.length:=by decide +kernel
  have f4:=S n13cfg (nx:=n13x3) q3 e3 rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AF n13B q4 (by decide +kernel)
def n14T:=0x188018801880188
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x6042) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zNil)))
def n14C:=(BC (JC 16 12 0x47146145144143142141140182112010))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 12 3 13 n14X:=AD n14B n14tp (AB _ _) (by decide +kernel)
def n14d5:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 6:=by
  have f5:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 4) rfl rfl
  have q5:L n14T 5 n14d5:=(f5 n14d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact AF n14B q5 (by decide +kernel)
def n15T:=0x246024602460246
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x4062) n3B n3L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 5 0x4714412312110))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 5 4 12 n15X:=AD n15B n15tp (AB _ _) (by decide +kernel)
def n15d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AF n15B q4 (by decide +kernel)
def n16T:=0x1e1e1e1e1e1e1e1e
def n16R:List Nat:=[0,1,2]
def n16E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  zNil
def n16C:=(BC [])
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 4 4 n16X:=AD n16B n16tp (AB _ _) (by decide +kernel)
def n16d1:=F Wd 340 ((U 256 64 [0xede3]).take 2)
def n16x1:=(B n16d1)
def n16d2:=F Wd 340 ((U 512 56 [0x1dae3aa3b5c6adaa3b5aa61]).take 10)
def n16x2:=(B n16d2)
def n16d3:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 4:=by
  have f1:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 0) rfl rfl
  have q1:L n16T 1 n16d1:=(f1 n16d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n16d1.length:=by decide +kernel
  have f2:=S n16cfg (nx:=n16x1) q1 e1 rfl
  have q2:L n16T 2 n16d2:=(f2 n16d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n16B q3 (by decide +kernel)
def n17T:=0x1ac01ac01ac01ac
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zNil))))))
def n17C:=(IC 16 (BC (JC 64 16 0x45410888921450c96741290494506047448612124841801041)) (BC (JC 16 5 0x4616345a45947941452)))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 21 5 11 n17X:=AD n17B n17tp (AB _ _) (by decide +kernel)
def n17w:Code:=K 61 0x1d7264f261c57264 512 455 [0x42d5b569b3f14c7e3e8fc5f5793a0ab10018bfe0ad5aabb6a933b24e611065e20c9e4d]
def n17d2:=F Wd 340 ((U 512 56 [0x4160082aa4150431]).take 7)
def n17x2:=(B n17d2)
def n17d3:=F Wd 340 (Y n17w 356 512 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n17x3:=(B n17d3)
def n17d4:=F Wd 340 (Y n17w 356 512 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n17x4:=(B n17d4)
def n17d5:=F Wd 340 (Y n17w 356 512 [0x3ca6835dfef2aeb9d75e39d7580])
def n17x5:=(B n17d5)
def n17d6:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 7:=by
  have f2:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 1) rfl rfl
  have q2:L n17T 2 n17d2:=(f2 n17d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2:2 = n17d2.length:=by decide +kernel
  have f3:=S n17cfg (nx:=n17x2) q2 e2 rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3:14 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4:21 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5:L n17T 5 n17d5:=(f5 n17d5 (U 64 85 [0x180e10ca20a10a942082042041a412825610838810452051030e70c50690c10c104131a0810821c10820c28021023020420830820c35020820c21024420427c2,0x5d69a30c30e80c31030da0250190240030c09c30030c20820c20d21121030e80d271d6c18417812490e2041]) (by decide +kernel))
  have e5:6 = n17d5.length:=by decide +kernel
  have f6:=S n17cfg (nx:=n17x5) q5 e5 rfl
  have q6:L n17T 6 n17d6:=(f6 n17d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact AF n17B q6 (by decide +kernel)
def n18T:=0x256025602560256
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x3333,4,[0,3,2],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 3 0x231211))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 3 5 11 n18X:=AD n18B n18tp (AB _ _) (by decide +kernel)
def n18d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact AF n18B q4 (by decide +kernel)
def n19T:=0x6000600060006
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 5 0x4614514214110))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 5 2 14 n19X:=AD n19B n19tp (AB _ _) (by decide +kernel)
def n19d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AF n19B q4 (by decide +kernel)
def n20T:=0x18001800180018
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0xff,5,[0,1,2],false),(0x9999,4,[0,2,3],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x642) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n1B n1L (by decide +kernel)) (zNil)))
def n20C:=(BC (JC 16 12 0x47146145144143142141140182112010))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 12 2 14 n20X:=AD n20B n20tp (AB _ _) (by decide +kernel)
def n20d5:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 6:=by
  have f5:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 4) rfl rfl
  have q5:L n20T 5 n20d5:=(f5 n20d5 (U 16 128 [0xba9800000076543321]) (by decide +kernel))
  exact AF n20B q5 (by decide +kernel)
def n21T:=0x3d803d803d803d8
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,3,[2,0,1],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6240) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2065) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x274) n0B n0L (by decide +kernel)) (zNil))))))
def n21C:=(BC (JC 64 13 0x11c9470484921048d9234485921458408020))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[3,4,6,7,8,9],[0,1,2,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 13 6 10 n21X:=AD n21B n21tp (AB _ _) (by decide +kernel)
def n21w:Code:=K 53 0x1ee4c8f93129a8 512 455 [0x552c9559cc0a02f76ca6dda7d3499ca24d18896ad3356cbab0d582d5e4f0b]
def n21d3:=F Wd 340 ((U 512 56 [0x42e055685c05dad5]).take 7)
def n21x3:=(B n21d3)
def n21d4:=F Wd 340 (Y n21w 356 512 [0x4a1888a88a7be2536e52ab5c909dd471f4f94f07f29efbe3d2f7c7a4ef8f4adf286248a78d])
def n21x4:=(B n21d4)
def n21d5:=F Wd 340 (Y n21w 356 512 [0x887bca189229e9f1e9bbe3d3b7c78d])
def n21x5:=(B n21d5)
def n21d6:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 7:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 16 128 [0x2e00212121d1]) (by decide +kernel))
  have e4:16 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (U 32 102 [0x2170130318f24190631b742988220d02a525201800002d600101600c01080021000020000031800100305401080021000043c003b8083b4e2084210842108421,0x2108842100dc00842108402ec062e8a420000200921dc64c08220bf831c4972000018063c88220bb60]) (by decide +kernel))
  have e5:7 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6:L n21T 6 n21d6:=(f6 n21d6 (U 32 102 [0x1c4911e388c8380c4d0cc411044110441]) (by decide +kernel))
  exact AF n21B q6 (by decide +kernel)
def n22T:=0x3c203c203c203c2
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0x5555,5,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0xff,4,[2,0,1],false),(0xc3c3,4,[3,0,1],true)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x6420) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x275) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x2774) n3B n3L (by decide +kernel)) (zNil)))))
def n22C:=(BC (JC 32 6 0x30421200c008))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 6 5 11 n22X:=AD n22B n22tp (AB _ _) (by decide +kernel)
def n22d5:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 6:=by
  have f5:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 4) rfl rfl
  have q5:L n22T 5 n22d5:=(f5 n22d5 (U 8 170 [0x124924ad8c2000040001000]) (by decide +kernel))
  exact AF n22B q5 (by decide +kernel)
def n23T:=0x18a018a018a018a
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n13B n13L (by decide +kernel)) (zNil)))))
def n23C:=(BC (JC 32 5 0x879c4100))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 5 4 12 n23X:=AD n23B n23tp (AB _ _) (by decide +kernel)
def n23w:Code:=K 21 0x1cb270 512 455 [0x42daaadb249d3c683f096a8ed]
def n23d3:=F Wd 340 ((U 512 56 [0x10b76ab4d15476b54fc25]).take 9)
def n23x3:=(B n23d3)
def n23d4:=F Wd 340 (Y n23w 356 512 [0xa78eae3b15c77971d6])
def n23x4:=(B n23d4)
def n23d5:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 6:=by
  have f3:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 2) rfl rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4:L n23T 4 n23d4:=(f4 n23d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4:4 = n23d4.length:=by decide +kernel
  have f5:=S n23cfg (nx:=n23x4) q4 e4 rfl
  have q5:L n23T 5 n23d5:=(f5 n23d5 (U 16 128 [0x11110000000000658711110000]) (by decide +kernel))
  exact AF n23B q5 (by decide +kernel)
def n24T:=0x7f0300007f030
def n24R:List Nat:=[0,1,2,3,4]
def n24E:List (Nat × Nat × Nat):=[(0,18,19),(1,4,6),(2,0,4),(3,6,14),(4,0,16)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0xaaaaaaaa,6,[2,3,1,4],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,6,[2,3,0,4],false),(0xff00ff,6,[4,0,2,1],false),(0x44444444,5,[2,3,4],false),(0xaa00aa,4,[2,4,1],false),(0xaaaa5555,6,[2,3,1,0],false),(0xcccc3333,5,[2,0,3,1],false)]
def n24z1:List SliceD:=[(0xf00ff00f,5,[0,1,2,4],false),(0xaa0055,4,[0,2,1],false),(0xcc0033,4,[2,0,1],false)]
def n24Z:List SliceD:=(n24z0 ++ n24z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (zAppend (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x84261) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x64200) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84216) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x20684) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64210) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x40261) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x84268) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x86284) n11B n11L (by decide +kernel)) (zNil))))))))) (show AA n24R n24T n24z1 from zCons (mkMap (m:=0x86642) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x20462) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x60264) n3B n3L (by decide +kernel)) (zNil)))))
def n24C:=(IC 16 (BC (JC 128 16 0x8e403514c008420216002610006322c445848b01180e0828)) (IC 16 (BC (JC 128 16 0x8761250ec2099d0515088610482664304142c205898c942b0126540450ac0098d8892019)) (BC (JC 64 11 0x109963050e1424369090e26263090d0a26362090d94285881))))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[[]],[4,5,12,13,14,15,16,17,18],[0,1,2,3,6,7,8,9,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 43 9 23 n24X:=AD n24B n24tp (AB _ _) (by decide +kernel)
def n24w:Code:=K 47 0x7e4a5265e498 512 455 [0xaa94c7011a3d58bb54993b274ad76c2dab64148743559ac3449357]
def n24d3:=F Wd 340 ((U 256 64 [0xd5ad1d11]).take 4)
def n24x3:=(B n24d3)
def n24d4:=F Wd 340 (Y n24w 356 512 [0x1bd9c375016847b508efdd9e285e1c9eec0df771bdc5d9e262ece1fd423ffa1bcf])
def n24x4:=(B n24d4)
def n24d5:=F Wd 340 (Y n24w 356 512 [0xd9e9ef502cc8bac39fdead81bbd405870bf7561942ef45d0df7758150e1fed0885a17cf])
def n24x5:=(B n24d5)
def n24d6:=F Wd 340 (Y n24w 356 512 [0x6f569eac386ead0bf75684f])
def n24x6:=(B n24d6)
def n24d7:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 8:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n24d3.length:=by decide +kernel
  have f4:=S n24cfg (nx:=n24x3) q3 e3 rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 64 85 [0x2b]) (by decide +kernel))
  have e4:12 = n24d4.length:=by decide +kernel
  have f5:=S n24cfg (nx:=n24x4) q4 e4 rfl
  have q5:L n24T 5 n24d5:=(f5 n24d5 (U 64 85 [0xb76b944934d24d2514d7602dc944d2c74c1c05b35509508fc8d382adfc1e743af179d75e7df7ef79dad1091b428e4d674648d14679e3926973b248f4]) (by decide +kernel))
  have e5:15 = n24d5.length:=by decide +kernel
  have f6:=S n24cfg (nx:=n24x5) q5 e5 rfl
  have q6:L n24T 6 n24d6:=(f6 n24d6 (U 64 85 [0xb00d30b00b00b104b2daf4cea1e9a28a68a471c4cc0aaa0c5d070811e9000a40369a228acb6bbee8a288682186086018616f00388012e181042620840000819,0x2f1b0c5a0da01a0341f4bf8d9a68114108137515a1405806406175965d7597585150433bb8d87cc00100f9437006b9010237210110110b30c2cc]) (by decide +kernel))
  have e6:4 = n24d6.length:=by decide +kernel
  have f7:=S n24cfg (nx:=n24x6) q6 e6 rfl
  have q7:L n24T 7 n24d7:=(f7 n24d7 (U 64 85 [0x280280b2bbad00a28004104100a041040041041200200248009008000009208008040040041]) (by decide +kernel))
  exact AF n24B q7 (by decide +kernel)
def n25T:=0x344cc000344cc
def n25R:List Nat:=[0,1,2,3,4]
def n25E:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,16,20),(3,3,11),(4,0,16)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0xf0f0f0f,6,[1,0,4,3],false),(0x550055,4,[1,2,4],false),(0xa0a0a0a,4,[1,4,3],false),(0xcc33cc33,5,[1,4,0,2],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x86420) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x68421) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x68024) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x42826) n15B n15L (by decide +kernel)) (zNil)))))))
def n25C:=(BC (JC 64 10 0x43450914145011a18420008))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[2,3,6,7,10,14,16,17],[0,1,4,5,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 10 8 24 n25X:=AD n25B n25tp (AB _ _) (by decide +kernel)
def n25d6:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 7:=by
  have f6:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 5) rfl rfl
  have q6:L n25T 6 n25d6:=(f6 n25d6 (U 16 128 [0x4444322222222422987655442223220100000000100000000010]) (by decide +kernel))
  exact AF n25B q6 (by decide +kernel)
def n26T:=0xef00e000ef00e
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,12,28)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x55555555,5,[2,3,1,4],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x84370) n15B n15L (by decide +kernel)) (zNil))
def n26C:=(BC (JC 16 9 0x6616416216014714514314110))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,12,13,14,15,17,18,19],[0,4,5,6,7,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 9 10 22 n26X:=AD n26B n26tp (AB _ _) (by decide +kernel)
def n26d5:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 6:=by
  have f5:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 4) rfl rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 16 128 [0x87654321000000000]) (by decide +kernel))
  exact AF n26B q5 (by decide +kernel)
def n27T:=0x7f3c00007f3c0
def n27R:List Nat:=[0,1,2,3,4]
def n27E:List (Nat × Nat × Nat):=[(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x55555555,7,[1,2,3,4],false),(0xaaaaaaaa,7,[2,3,1,4],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,5,[2,0,3,4],false),(0xf0f0f0f,6,[4,0,3,1],false),(0x5555,3,[3,1,2],false),(0x99999999,7,[2,3,0,4],false),(0x22222222,4,[3,2,4],false)]
def n27z1:List SliceD:=[(0x44444444,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0xa0a0a0a,4,[3,4,1],false),(0x550055,4,[4,1,2],false),(0xaa00aa,5,[1,2,4],false),(0xaaaa5555,7,[2,3,1,0],false),(0xaaaa,3,[3,1,2],false),(0xcc00cc,4,[2,0,4],false)]
def n27z2:List SliceD:=[(0xcccc3333,5,[3,0,2,1],false),(0xf00ff00f,5,[0,1,2,4],false),(0xc0c0303,4,[3,0,1],false),(0xc00cc00c,4,[2,0,4],false)]
def n27Z:List SliceD:=(n27z0 ++ (n27z1 ++ n27z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (zAppend (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x86420) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x84261) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x62400) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x86214) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x26084) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x2740) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x84266) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x62401) n3B n3L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n27R n27T n27z1 from zCons (mkMap (m:=0x64210) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x26040) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x42061) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x20650) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x60421) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x84268) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x2741) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x60214) n3B n3L (by decide +kernel)) (zNil))))))))) (show AA n27R n27T n27z2 from zCons (mkMap (m:=0x82684) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x86642) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x62064) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x62214) n3B n3L (by decide +kernel)) (zNil)))))))
def n27C:=(IC 48 (IC 16 (BC (JC 256 16 0x30404109200063096109600858881050187028)) (IC 16 (BC (JC 256 16 0x4711441161214541524739213945519841518f410a809060216b193878)) (BC (JC 256 16 0x6b214261474145630a4861450a226143192141681981681a45094589411921116921)))) (IC 16 (BC (JC 128 16 0x654505008a09140b589816b14d2c4091f0b2b10245c28ac409880e8836914cac209a44b081)) (IC 16 (BC (JC 128 16 0x43431e8a090d0912323e26345c48486891d1b121218569048985010a36141428ad209a514122b282)) (BC (JC 16 11 0x856b26b187692691896728963a6718b6528b61a8d41a651)))))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[6,7,8,9,12,13,14,15,16,17,18],[0,1,2,3,4,5,10,11,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 91 11 21 n27X:=AD n27B n27tp (AB _ _) (by decide +kernel)
def n27w:Code:=K 129 0x1e3af264e237932724f079d48b9917624 512 455 [0xed56ceab156469409c4a1a0c03c1b0981e913496b56672b8a3e1b4d468b3598c8369ac55317a95471129fd5eab471905c3121ad51a5d54980720b0479952930b24144211529d32b364]
def n27h:Code:=K 183 0x7d83b3925b6067dc990f90f2645f172646f264e4c79264 128 585 [0x2886370600305731d72d4074b9142686d59f10a82096ca467ed14a74a8cf1f112198a126c75ab15aa53a139312206098b0f4a8cd992a4c280ae1be76e9c366ac982c54a121c2d2e2bc62becd782f4c8f]
def n27j:Code:=K 213 0x1ff24390ef609bc993234b1eb932678b9322cde4c9c986fc932254 256 512 [0x472e2d201d17c1bc21c8c7c3045b101a0d554f44c914c615463f34292725231e48330a0900081f0ebeca1bc2bd015a58565453504e26c01218130b0752514d4c4a4942402b0311c5433e3b3a38363532302c2a28241c164bbf02453c312f5957413d190f220c05063739c4]
def n27g:Nat × PackedIx:=PX 32 15 1024 204 [0x6018e1000c040084420a24080910040021042]
def n27d3:=F Wd 340 ((U 512 56 [0x2753190bb6a93f972b43954569203817]).take 14)
def n27x3:=(B n27d3)
def n27d4:=F Wd 340 (Y n27w 356 512 [0x26ff091cda8988af4e267f9b48c5b5cd4bf8d2268f453e467e29fbb25c69137bf6a9eaf26d2315fcccfc32a764213eafe797b63d1c7bd5dc7defc76f7abb2b6,0xa2f26f389])
def n27x4:=(B n27d4)
def n27d5_0:=F Wd 340 (Y n27w 356 512 [0x69cf5753699bd5fce2bf0ca9e67b89b4ecc08b3d227abfa7abb29b53cf5b1eba7abfa7abd1e73df8f387abf6b6a73d5f8da7937bf9cf7d8f337bf658a73d5d8d,0x69cf577369b1eb9eaf66d39eae66d3c9ad13c85f2eb3115fce2bf8f8b3eb340b8697a38a73c848809f59bd5dc69cf57d369ba7ad8f519eb6b37f25fccdefc76,0xb8f407dae7bac0be2202839f5e67ea7c8d73d53e79378a5e88839cf764d39eae6a0509e42441ce2bf8d3a08b8ae2548f51702e540eb63eafe715c4a8a715e8d8])
def n27d5_1:=F Wd 340 (Y n27w 356 512 [0x173312d798a56b9c92b459e417c8c17906845073eb86f5e5885ce1800891ed000fae700eb9b83ae6a0eb86f5c4f48e5d72c075de98171f4008a5a4227d6609f57,0xa2cd2d6c74ad2ce295acd24bfc273cdae7935a8bc85d9e41])
def n27d5:=(n27d5_0 ++ n27d5_1)
def n27x5:=(I 64 (B n27d5_0) (B n27d5_1))
def n27d6_0:=F Wd 340 (Y n27w 356 512 [0x1e3b539cf57f39eaf41269c1e67abb2a799eae1905383ccf579b539eaf6d4e7ab84814cd02e697da2ace70799eafe73d5e8f39eafd9629ce7ab81814273d5c0a0,0x157f1a702e7ab89539c08ab16706683313c2e79a56d73d58a07a29cf57d8a2cfacd3ed7981139eafe715e8e29d59cf5771a13eb375ce75c09f5b5cf5e4bf9cf57,0xf5837afd3d663add3d6c605c520b903005c7c802e5a42e0485c92f5f09cf56903ce73d553e2ce7da2ace70799eb29f3ccf514bd39cf5736029ce7abd268559cf,0x2e66])
def n27d6_1:=F Wd 340 (Y n27w 356 512 [0x173ccb44f2179305b10910205022b0ab235d0716822fa43cf5c1e794f57])
def n27d6:=(n27d6_0 ++ n27d6_1)
def n27x6:=(I 64 (B n27d6_0) (B n27d6_1))
def n27d7:=F Wd 340 (Y n27w 356 512 [0x8a0e8167d79eb340b9a5ebe73d652f4e7abd269cf57a29cf57e29cf57ed4e7ab9269cf5758])
def n27x7:=(B n27d7)
def n27d8:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 9:=by
  have f3:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 2) rfl rfl
  have q3:L n27T 3 n27d3:=(f3 n27d3 (U 2 512 []) (by decide +kernel))
  have e3:3 = n27d3.length:=by decide +kernel
  have f4:=S n27cfg (nx:=n27x3) q3 e3 rfl
  have q4:L n27T 4 n27d4:=(f4 n27d4 (U 128 73 [0x170d25ba6ee5c3972ddcb76eddb]) (by decide +kernel))
  have e4:21 = n27d4.length:=by decide +kernel
  have f5:=S n27cfg (nx:=n27x4) q4 e4 rfl
  have q5:L n27T 5 n27d5:=(A (f5 n27d5_0 (U 128 73 [0x152e48884cb8cc91b9942622e0405bc410be2c6080019524064b786f920846ee1057addcbd7c22e5a9ae125ab8912b78172d5ab88262a00091dc840114c54001,0x1e298f61b3e6cf9e3e4421f2210f9b3e080800844a800208080c59efa2440cd21426912243bd12344850a1068b683059f66a047af1bc5a014dcc0005d2a5c080,0x108000e904442692844211081089f288f34b1c57310963800199a40003e6cf80367cd9f3fa0d9f3e6cf9f]) (by decide +kernel)) (f5 n27d5_1 (U 128 73 [0x11000519100012e1438f6ef340008002942672e00080244421108842112a842112210aeada641010054080020008002000a60a0370003af20202001800207017,0x194168de4489208442042248904]) (by decide +kernel)))
  have e5:97 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(A (f6 n27d6_0 (Y n27h 91 256 [0x3ad01148bdad5d6116b8d01148a7d627b1483e2bcb2eaea0a242d1a17b54b2ba0ee36eb96c3a71dfe3617136ebbae49fe1cf82d718d3ea558a41e05ae315abac,0x3349d927353eff66bf9f098288145214f8493d88eb173b24e6a7dfff1b6b8a0e5d4617957178bdab5daa49ddeedb5c2d9b827576a978bd5276ba518e77d88b5,0x28129294a5292c909496484a4b243da13dafd7b7af89173927dfe4ad9d342694d4a484af6f76ba0ec098544431a6450cc8962459aa290a334925c0bb32aebada,0xfdce276cff238211c937f6cd737a6e2bae6bedb13e2fb3814f1ae81633a0e635df6f436db5ada9b17d1b7f7ffb6d6b3de65b76de6d9d37f3f01ee846d53f087,0x13f48f6bb3ddd3b3f6e2737f9ffcf49d6209f6dbffd9eb6dce26d8130a104117108208de8465344129ac104127708e48411b54da11c1082543581b4dfb256dd0,0x3b5df2e57c4efeb17d3c85f869d55099d71ed38f49a38e3471c776c4fa9c25e53471c722944a71ddc70b861913ddd3c23f49d6ee81eec8ffa1eea8fd21e7e90f,0xc4135dabaa737a09794798916f5073d226925e22014136b890dd5a86eaebb47776c4ecd89f943fa77cb104e5df960146fd2e5cba5cba5cb972daa3d276f72e5,0x5de97df20994cb6d5dc6bbefadd9a5b64864ef2bede6d52a8e2d884e3b7f6cd742a26c42ea24978a290a1784b5b54e9bedb492496ff2f3f9a874125cbbda8d,0x925c7a3468a390ca363146c444412497a28a43451471e8f468e12c5cfb11b492c96ff7a7f351db8e7db6fff65db6ecd37f7de36cec3278d7b5f6fe375cc69c2a,0x7ede083e08e51e96b91df59dc11a96ad7c5816b916ad722d5ae47b7addadda7c72c4e6ff5bfcdc9111049260925e8d1c68a38d14721a384924c6b916a1944441,0x4b3b6aed5fecdebf7abb0b06b99d7059446b9d02c914b6dc3b95f6dbfbfb6a371f6cefcfb740e904e993ed727b24fee86893594ef7dafabe8107f879829907,0x3fca37f9f6a7c25cea6fae9137f1b96f36ddbb2eadb6fef36edb7ffb3e713777b4f3ddb3cf6cf9b471c7f90f3dcffbfef23f21e7f9192f6fca35df96285175c2,0x1fecdebf7b6d5aedabb3777b5b9532eb6f0b24deb94453b6aed57afdff67fd5aff66fae1b7837cdb65b25964b6feedb79b7ffb6eef6c475b886c524924ba05148,0x3b4f75b80e39f5605b6475bf7fd646b56d916adb235f5f06e6a363b4bc7c341da5f6ae7afdff661bab50dd5d992dc9456a8145825b68d3c7caa5059c261368ae,0x95b46813229f4eabb6cb1ae741903ef5b6dc22db4c9e2b968229db573d7effb3fead7fabb36e1f7373e9bd2a6db2d92cb6ddb6f36fefff6fbd6db782cd2d]) (by decide +kernel)) (f6 n27d6_1 (G 188 n27g (Y n27j 91 256 [0x975cad7d76eb2b9f38dcb29a4d3db6c35a1d0bcac1d957437fe058c7d58c5618c7f42e182c4469d24bd5af6fcff42c4f1af17dfba342db6c1c55a3a86b7d7c6a,0x3d9779887fc43b5ddc235c8b9674343fe2090a76711aeaddd0d98d66c63c947433262735ca8c745f6a1a516baba38f3438ba87916f2b2fcb14e25dfdfdfdfdab,0x39514726cad6ec3b9b58e6c1b9b56e6adaac758eb1d6f5d358fb7bde07de07de596f3436d77708e706493cd4bcc33d42e7cfff2c3ff087fe10ff88daece39e2,0xc4144ac55da596c1c7b131562b7710a28fef167699da426ced339da36baf6ccd45145aa1fed9c52251452979a8a2926d45148067f514533aa9feab964fd45355,0x1aae24420ad4cb68de1890885bb5bdfbc2d9c1d583aa09a10841d5])) (by decide +kernel)))
  have e6:78 = n27d6.length:=by decide +kernel
  have f7:=S n27cfg (nx:=n27x6) q6 e6 rfl
  have q7:L n27T 7 n27d7:=(f7 n27d7 (Y n27h 91 256 [0x768cfb6db31f67ce1b65d50c2a1797c605f23e2fa81492763b31a38ecc48eaedb6db576db576db12a836c496776c2d2a955b615f6163d67176d5e6d9c563ed85,0xb67dfe80d9f6cfbfd01f7ad8e498ff46a4e4137a779b916633cd8ec6edc3501c763ad68c06c4607623a7683ba493b1da0eaedb6db576db576d89da36d1b624be,0x27679471d9e11ce492ef57cfb3ed57cf9eaef9c9da456da796dbbb6965b624bbbecc7ceeee1b6677ae499d6fe8e09f58ceb5d50d9d87151d86d51f4636e80fec,0x2d6b5a7e4b5dd52f5ebdee8db323f991dd3efe64774fbba7dfcc8dddf56b5272e9f5759d2052fcf68b2f8b3cd8f746edc3191b6a87650ea97baf5ef0bdddd2f7,0xefbfe6ccef376e1b3710dfc864e222052492c924925c06da8fea38fbfa8dc0fb3f7f2f17d25c12dc9724896490062cb63965b5b009af77814bddad75eed793fa,0x125891249824924924b93a95f3a99d4d0f985c924800e2ea3ea57724925c45a6de1149c3c225417b46224e38e3897dd9ccad9bece51677b6ab6f3fe75fbfe75fb,0x18ec474e2fc89b3489af48924b98ec5328e963449249249e925e1124b2baaa661724920038d6aa624115aeaa9995c4924c44412c889326893049e95eebde1e1ce,0x16769d33aeeebd7bd425efdef7bd77ebbc2fa88946334231a2133b14ca3aeee97c2f763a0e8041ddc10190631df20ec418e83a01d8eec741d00812ca893308b8a,0x138c1249e9888883460912495e5cbfa8d9f51b1110492498c44982492f2892585c924800e36057554d553457554d60571249140542d49a533a66548a754e29b4c,0x17047d0a3e055d17c0a5eeebddcf5ef5097b98759711a05a354326053ea291ed8a691eebd7bb0e8ef9077af149903a3a0ea441d4881d1d075239d1dce8e83a910,0x17c148a8d3e080582856067594e99d3196d18d1ca185445aec4761d9460631d9baecaf081bac675840ef59d677ac20758ceb19d82075dddcd3a2e9f48a8974f,0xf7bd724c6392677acef61142a]) (by decide +kernel))
  have e7:13 = n27d7.length:=by decide +kernel
  have f8:=S n27cfg (nx:=n27x7) q7 e7 rfl
  have q8:L n27T 8 n27d8:=(f8 n27d8 (U 128 73 [0xba23388be3330c1033208c16f2e11173188197b10c0e20388161c40b101c408102c387101c3880e20587]) (by decide +kernel))
  exact AF n27B q8 (by decide +kernel)
def n28T:=0x3ce03ce03ce03ce
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6341) n0B n0L (by decide +kernel)) (zNil)))
def n28C:=(BC (JC 16 4 0x23121108))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 4 7 9 n28X:=AD n28B n28tp (AB _ _) (by decide +kernel)
def n28d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 5:=by
  have f4:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 3) rfl rfl
  have q4:L n28T 4 n28d4:=(f4 n28d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact AF n28B q4 (by decide +kernel)
def n29T:=0x8e8e8e8e8e8e8e8e
def n29R:List Nat:=[0,1,2]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  zNil
def n29C:=(BC [])
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 0 4 4 n29X:=AD n29B n29tp (AB _ _) (by decide +kernel)
def n29d3:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 4:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3:L n29T 3 n29d3:=(f3 n29d3 (U 2 512 []) (by decide +kernel))
  exact AF n29B q3 (by decide +kernel)
def n30T:=0x26e026e026e026e
def n30R:List Nat:=[0,1,2,3]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xaa55,4,[1,2,0],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x4271) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x563) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n3B n3L (by decide +kernel)) (zNil))))))
def n30C:=(BC (JC 64 12 0x46451194544899424481941460610008))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 12 6 10 n30X:=AD n30B n30tp (AB _ _) (by decide +kernel)
def n30w:Code:=K 85 0x1de8c5a26ec8b9327e4990 512 455 [0x42d1a2cb255aaedfac2584b299090daaed568aa2f167db5e5c616b32992c452a8d24653218ca245913a948883c0baab54]
def n30d2:=F Wd 340 ((U 512 56 [0x42d1061aa258c22c]).take 7)
def n30x2:=(B n30d2)
def n30d3:=F Wd 340 (Y n30w 356 512 [0x7cd5c3dd931ee5839af815dbeae69cb7e73243dc780dc974eec1cb93ce5d0326e87d63])
def n30x3:=(B n30d3)
def n30d4:=F Wd 340 (Y n30w 356 512 [0x7087376c1cdc84145dcfafabba639ba082b9dec73727ba7307377e057393ebe6cd39bee415eebc0af706146e4f74d39ded39d24f70686e19d0e6c93d0d0ddd63,0x68cbb859197b45ad72da8be71be55b7c8d37cf154e6b127368b0e6e])
def n30x4:=(B n30d4)
def n30d5:=F Wd 340 (Y n30w 356 512 [0x1573539a4587d7cdd31cddec737010e6e90f70639b860e6ee873763])
def n30x5:=(B n30d5)
def n30d6:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 7:=by
  have f2:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 1) rfl rfl
  have q2:L n30T 2 n30d2:=(f2 n30d2 (U 2 512 []) (by decide +kernel))
  have e2:2 = n30d2.length:=by decide +kernel
  have f3:=S n30cfg (nx:=n30x2) q2 e2 rfl
  have q3:L n30T 3 n30d3:=(f3 n30d3 (U 16 128 [0xddcc]) (by decide +kernel))
  have e3:15 = n30d3.length:=by decide +kernel
  have f4:=S n30cfg (nx:=n30x3) q3 e3 rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 32 102 [0x2880f13d4004811180020804305c2206401b60002c0c20d4000d002988200d82375a7508442a08400684f03b21085ae62c4d1b107384203b1a1]) (by decide +kernel))
  have e4:38 = n30d4.length:=by decide +kernel
  have f5:=S n30cfg (nx:=n30x4) q4 e4 rfl
  have q5:L n30T 5 n30d5:=(f5 n30d5 (U 64 85 [0x108208208208204204200000f0c008200200002602902300100f0c30d40cb2cc0d04d14835000820030e404110c0c10410cd1c10413810410020809c4a04043,0x740a8004049e0410570410c4bc30020800410570020020000800c0b800000807c004045a3810416580410415c312d0c00820010415c8415201341041041041,0x2bb000c30d40c324904406556269e0800000020c0c4000008008001b040193886041041059041041180840700800042042002000082000080040058043030000,0x140c2582002]) (by decide +kernel))
  have e5:11 = n30d5.length:=by decide +kernel
  have f6:=S n30cfg (nx:=n30x5) q5 e5 rfl
  have q6:L n30T 6 n30d6:=(f6 n30d6 (U 32 102 [0x4e10c6db0e221542c08c2f106930c032]) (by decide +kernel))
  exact AF n30B q6 (by decide +kernel)
def n31T:=0x8ee08ee08ee08ee
def n31R:List Nat:=[0,1,2,3]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x6042) n29B n29L (by decide +kernel)) (zNil))
def n31C:=(BC (JC 16 1 0x0))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 1 7 9 n31X:=AD n31B n31tp (AB _ _) (by decide +kernel)
def n31d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 5:=by
  have f4:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 3) rfl rfl
  have q4:L n31T 4 n31d4:=(f4 n31d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n31B q4 (by decide +kernel)
def n32T:=0x1616161616161616
def n32R:List Nat:=[0,1,2]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  zNil
def n32C:=(BC [])
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 0 3 5 n32X:=AD n32B n32tp (AB _ _) (by decide +kernel)
def n32w:Code:=K 63 0x7694ad19b9327898 512 455 [0x76b8dbcc482a34c8d5aa90ec9087fd515b566db0d769649228f661260f6aedf4d9b884fd]
def n32d1:=F Wd 340 ((U 512 56 [0x82b7aa8c356d50dc64]).take 8)
def n32x1:=(B n32d1)
def n32d2:=F Wd 340 (Y n32w 356 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n32x2:=(B n32d2)
def n32d3:=F Wd 340 (Y n32w 356 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n32x3:=(B n32d3)
def n32d4:=F Wd 340 ((U 512 56 [0x1dae36aab6a8ed6aab51b5476b555a43]).take 14)
def n32x4:=(B n32d4)
def n32d5:=F Wd 340 ((U 256 64 [0xedd5ad]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 6:=by
  have f1:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 0) rfl rfl
  have q1:L n32T 1 n32d1:=(f1 n32d1 (U 2 512 []) (by decide +kernel))
  have e1:3 = n32d1.length:=by decide +kernel
  have f2:=S n32cfg (nx:=n32x1) q1 e1 rfl
  have q2:L n32T 2 n32d2:=(f2 n32d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2:17 = n32d2.length:=by decide +kernel
  have f3:=S n32cfg (nx:=n32x2) q2 e2 rfl
  have q3:L n32T 3 n32d3:=(f3 n32d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3:25 = n32d3.length:=by decide +kernel
  have f4:=S n32cfg (nx:=n32x3) q3 e3 rfl
  have q4:L n32T 4 n32d4:=(f4 n32d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4:3 = n32d4.length:=by decide +kernel
  have f5:=S n32cfg (nx:=n32x4) q4 e4 rfl
  have q5:L n32T 5 n32d5:=(f5 n32d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact AF n32B q5 (by decide +kernel)
def n33T:=0x666066606660666
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x6142) n1B n1L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 1 0x0))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 1 6 10 n33X:=AD n33B n33tp (AB _ _) (by decide +kernel)
def n33d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n33B q4 (by decide +kernel)
def n34T:=0x66600000666
def n34R:List Nat:=[0,1,2,3,4]
def n34E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,1,17)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0xf0f0f0f0,5,[0,1,3,4],false)]
def n34Z:List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x86142) n19B n19L (by decide +kernel)) (zNil))
def n34C:=(BC (JC 16 7 0x6a16916616516216110))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 7 6 26 n34X:=AD n34B n34tp (AB _ _) (by decide +kernel)
def n34d5:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 6:=by
  have f5:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 4) rfl rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (U 8 170 [0x6a000008d1]) (by decide +kernel))
  exact AF n34B q5 (by decide +kernel)
def n35T:=0xf7770000f7770
def n35R:List Nat:=[0,1,2,3,4]
def n35E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0xaaaaaaaa,5,[4,2,3,1],false)]
def n35Z:List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x26481) n18B n18L (by decide +kernel)) (zNil))
def n35C:=(BC (JC 16 6 0x4714616316114510))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[4,5,6,8,9,10,12,13,14,16,17,18,19],[0,1,2,3,7,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 6 13 19 n35X:=AD n35B n35tp (AB _ _) (by decide +kernel)
def n35d5:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 6:=by
  have f5:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 4) rfl rfl
  have q5:L n35T 5 n35d5:=(f5 n35d5 (U 8 170 [0x2c24b400000]) (by decide +kernel))
  exact AF n35B q5 (by decide +kernel)
def n36T:=0x1a801a801a801a8
def n36R:List Nat:=[0,1,2,3]
def n36E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0x3333,5,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n36Z:List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x6402) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n3B n3L (by decide +kernel)) (zNil))))
def n36C:=(BC (JC 32 13 0x8e1460a285102861420a0850030210900500))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 13 4 12 n36X:=AD n36B n36tp (AB _ _) (by decide +kernel)
def n36d5:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 6:=by
  have f5:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 4) rfl rfl
  have q5:L n36T 5 n36d5:=(f5 n36d5 (U 16 128 [0xcba90000000000000876544321100]) (by decide +kernel))
  exact AF n36B q5 (by decide +kernel)
def n37T:=0x1ee01ee01ee01ee
def n37R:List Nat:=[0,1,2,3]
def n37E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n37Z:List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:AA n37R n37T n37Z :=
  (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x6420) n3B n3L (by decide +kernel)) (zNil))
def n37C:=(BC (JC 16 5 0x4714412312110))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 5 7 9 n37X:=AD n37B n37tp (AB _ _) (by decide +kernel)
def n37d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 5:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4:L n37T 4 n37d4:=(f4 n37d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact AF n37B q4 (by decide +kernel)
def n38T:=0x1e001e001e001e
def n38R:List Nat:=[0,1,2,3]
def n38E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n38Z:List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zNil))
def n38C:=(BC (JC 16 5 0x4614514214110))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 5 4 12 n38X:=AD n38B n38tp (AB _ _) (by decide +kernel)
def n38d4:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 5:=by
  have f4:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 3) rfl rfl
  have q4:L n38T 4 n38d4:=(f4 n38d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact AF n38B q4 (by decide +kernel)
def n39T:=0x12e012e012e012e
def n39R:List Nat:=[0,1,2,3]
def n39E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n39B:Bp n39T n39R n39E:=by decide +kernel
def n39z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,3,[0,1,2],false),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n39Z:List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok:AA n39R n39T n39Z :=
  (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x642) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n1B n1L (by decide +kernel)) (zNil))))))))
def n39C:=(IC 16 (BC (JC 64 16 0x22450b141051c942058d16a23a50712144869810c18200)) (BC (JC 64 5 0x118145050e941a68)))
def n39X:=cutIndex n39Z n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 21 5 11 n39X:=AD n39B n39tp (AB _ _) (by decide +kernel)
def n39w:Code:=K 73 0x1ed42ec8f1327e4c158 512 455 [0xe382936c939aac2ddb567bafd025299930632f93c1dd4e06eb64d26833980a22dabcbaa8d556984fd58]
def n39d2:=F Wd 340 ((U 512 56 [0x4ba0ee3]).take 3)
def n39x2:=(B n39d2)
def n39d3:=F Wd 340 (Y n39w 356 512 [0x14b53b3c3e9afa14efc14ef814c8fc496de13bff93bef925ef827f06533fdc9afd74d7cf6207b0f2e])
def n39x3:=(B n39d3)
def n39d4:=F Wd 340 (Y n39w 356 512 [0x16385c0c59cf66f2cf0f2ec1e5d030eec5984ec8994efc413b23f27643e49b22f27bd3a5d98277e1e4c0673b237277e1dac83bb30ae9df9e29d90e29df877642e,0x2cefa4818828bbe777d0c4cf7a7677ce97bf29])
def n39x4:=(B n39d4)
def n39d5:=F Wd 340 (Y n39w 356 512 [0x177e248181459cf7bcbbf213b2104ec8bc9d98276457])
def n39x5:=(B n39d5)
def n39d6:=F Wd 340 ((U 512 56 [0x85bb5aaad]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 7:=by
  have f2:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 1) rfl rfl
  have q2:L n39T 2 n39d2:=(f2 n39d2 (U 2 512 []) (by decide +kernel))
  have e2:1 = n39d2.length:=by decide +kernel
  have f3:=S n39cfg (nx:=n39x2) q2 e2 rfl
  have q3:L n39T 3 n39d3:=(f3 n39d3 (U 32 102 [0x3545507]) (by decide +kernel))
  have e3:16 = n39d3.length:=by decide +kernel
  have f4:=S n39cfg (nx:=n39x3) q3 e3 rfl
  have q4:L n39T 4 n39d4:=(f4 n39d4 (U 64 85 [0x231d890001789d0641da1dc09c1df88100278708200279b05e90c28332328302132058516175c00f6ce2cd34d35b56164330c60c06010c60c1cb040557001585,0x1059207]) (by decide +kernel))
  have e4:34 = n39d4.length:=by decide +kernel
  have f5:=S n39cfg (nx:=n39x4) q4 e4 rfl
  have q5:L n39T 5 n39d5:=(f5 n39d5 (U 64 85 [0x9420840910810a90800828820420810420840ab0810800a70993e03c104104104184104000000000000000100008408209a30c50265b082102042a02002442,0x41d81c0001211112316c042082002000440cc25ed084bc30c1c430c30c104900602104d04d095b020c91840701c1000940cc01c0180140140000000080082,0x6c7d477d6d321d81870410760411c10410410000041020821021240ed062b84bd20110134c4460d4105d79c0ed12a11ab82082042041c6602c]) (by decide +kernel))
  have e5:10 = n39d5.length:=by decide +kernel
  have f6:=S n39cfg (nx:=n39x5) q5 e5 rfl
  have q6:L n39T 6 n39d6:=(f6 n39d6 (U 32 102 [0x2a4e92e1e0481d0700d80808003607b20]) (by decide +kernel))
  exact AF n39B q6 (by decide +kernel)
def n40T:=0x354fc000354fc
def n40R:List Nat:=[0,1,2,3,4]
def n40E:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem n40B:Bp n40T n40R n40E:=by decide +kernel
def n40z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x550055,4,[1,2,4],false),(0x99999999,7,[2,0,3,4],false),(0x22222222,4,[2,4,3],false),(0xa0a0a0a,4,[1,4,3],false)]
def n40Z:List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok:AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x86420) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x68421) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x60420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x86244) n39B n39L (by decide +kernel)) (zCons (mkMap (m:=0x46201) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n1B n1L (by decide +kernel)) (zNil)))))))
def n40C:=(BC (JC 64 6 0x40859a20200))
def n40X:=cutIndex n40Z n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[2,3,4,5,6,7,10,12,14,16,17],[0,1,8,9,11,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp:TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg:Cf n40R n40T n40E n40t 6 11 21 n40X:=AD n40B n40tp (AB _ _) (by decide +kernel)
def n40d6:=F Wd 340 ((U 512 56 [0x13a85bb5aaad]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L:Lo n40R n40T 7:=by
  have f6:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 5) rfl rfl
  have q6:L n40T 6 n40d6:=(f6 n40d6 (U 8 170 [0x5b6b6db6da492492494692001008000000000]) (by decide +kernel))
  exact AF n40B q6 (by decide +kernel)
def n41T:=0xa0442060aa442262
def n41R:List Nat:=[0,1,2,3,4,5]
def n41E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,6,14),(4,1,17),(5,1,33)]
theorem n41B:Bp n41T n41R n41E:=by decide +kernel
def n41z0:List SliceD:=[(0xaaaaaaaaaaaaaaaa,5,[2,5,4,1,3],false),(0xcccccccccccccccc,8,[5,2,0,4,3],false),(0xf0f0f0f0,7,[4,3,1,0],false),(0xff00ff00ff00ff,8,[5,2,1,4,0],false),(0xffff0000ffff,7,[5,0,3,2,1],false),(0xffff0000ffff0000,6,[2,5,0,3,1],false),(0xffffffff,9,[2,4,1,3,0],false),(0xa0a0a0a0a0a0a0a,4,[1,4,3,5],false)]
def n41z1:List SliceD:=[(0xa0a0a0a0,3,[1,4,3],true),(0xaaaa5555aaaa5555,7,[5,3,1,2,0],false),(0xa0a0a0a,3,[1,4,3],true),(0xaaaaaaaa00000000,4,[1,4,3,2],false),(0xc0c0c0c0c0c0c0c,5,[0,5,3,4],false),(0xc0c0c0c0,4,[0,4,3],false),(0xcc33cc33cc33cc33,6,[1,4,2,5,0],false),(0xcccc3333cccc3333,6,[2,5,1,3,0],false)]
def n41z2:List SliceD:=[(0xcccc0000cccc0000,5,[2,5,0,3],false),(0xcccccccc00000000,7,[0,2,4,3],false),(0xf000f000f000f,6,[1,4,5,0],false),(0xf000f0,4,[1,4,0],false),(0xf0f0,4,[0,3,1],false),(0xf0f00000f0f0000,5,[0,3,1,5],false),(0xf0f00000,4,[3,1,0],false),(0xf0f0f0f,7,[1,3,4,0],false)]
def n41z3:List SliceD:=[(0xf0f0f0f000000000,7,[4,3,1,0],false),(0xff0000ffff0000ff,7,[5,1,3,2,0],false),(0xff000000ff,6,[0,5,1,2],false),(0xff00ff00000000,6,[1,4,2,0],false),(0xffff,5,[0,2,3,1],false),(0xf0f0000,4,[3,1,0],false),(0xffff00000000,5,[0,3,1,2],false),(0xffff000000000000,5,[0,3,1,2],false)]
def n41z4:List SliceD:=[(0xc0c00000c0c0000,4,[0,5,3],false),(0xc0c0c0c,4,[0,3,4],false),(0xc0c0c0c000000000,4,[0,4,3],false),(0xcccc000000000000,4,[0,2,3],false),(0xf000f,5,[1,4,0],false),(0xf0f000000000,4,[0,3,1],false),(0xf0f0000000000000,4,[3,1,0],false),(0xff,4,[0,2,1],false)]
def n41z5:List SliceD:=[(0xff00000000,4,[0,1,2],false),(0xa5a5a5a5,7,[1,3,4,0],false),(0xa5a5a5a500000000,7,[1,3,4,0],false),(0x8844884488448844,5,[0,2,5,4],true),(0xa050a050a050a05,5,[0,1,5,4],false),(0xaa550000aa55,6,[0,5,1,2],false),(0xaa550000aa550000,4,[5,0,2,1],true),(0xaa55aa55,5,[2,1,4,0],true)]
def n41z6:List SliceD:=[(0xaa55aa5500000000,7,[1,0,4,2],false),(0x8888444488884444,6,[3,5,0,2],false),(0xaaaa5555,5,[3,1,2,0],false),(0xaaaa555500000000,5,[3,1,0,2],false),(0xaaaa00005555,5,[0,3,1,2],false),(0xaaaa000055550000,5,[0,3,1,2],false),(0xc300c300c300c3,5,[1,4,5,0],false),(0xc3c30000c3c3,5,[0,1,5,3],false)]
def n41z7:List SliceD:=[(0x8822882288228822,5,[1,4,2,5],false),(0xc030c030c030c03,5,[1,4,0,5],false),(0xcc33cc3300000000,5,[1,4,0,2],false),(0xcc003300cc0033,5,[2,5,1,0],false),(0xc0c0c0c03030303,6,[0,3,4,1],false),(0xcc00cc00330033,6,[2,0,1,4],false),(0xcccc00003333,5,[0,2,3,1],false),(0xcccc000033330000,6,[2,0,3,1],false)]
def n41z8:List SliceD:=[(0xf00ff00f00000000,6,[2,1,4,0],false),(0xcc0000cccc0000cc,6,[3,5,0,2],false),(0xff0000ff,5,[1,3,2,0],false),(0xff0000ff00000000,5,[1,3,0,2],false),(0xf000f00000f000f,6,[1,4,0,3],false),(0xff00000000ff,7,[0,2,3,1],false),(0xff00000000ff0000,5,[0,3,1,2],false),(0xf0f000000000f0f0,7,[4,3,1,0],false)]
def n41Z:List SliceD:=(((n41z0 ++ n41z1) ++ (n41z2 ++ n41z3)) ++ ((n41z4 ++ n41z5) ++ (n41z6 ++ (n41z7 ++ n41z8))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok:AA n41R n41T n41Z :=
  (zAppend (zAppend (zAppend (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x56b281) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x29a517) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x24179) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x28056a) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x2069a4) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x5192b7) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x5837b) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x847031) n2B n2L (by decide +kernel)) (zNil))))))))) (show AA n41R n41T n41z1 from zCons (mkMap (m:=0x46121) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2b497b) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x46021) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x147931) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x496013) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x56113) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x84373b) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x47837b) n35B n35L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n41R n41T n41z2 from zCons (mkMap (m:=0x418317) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x178513) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x640028) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x40126) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4162) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x814073) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x12157) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x74039) n17B n17L (by decide +kernel)) (zNil))))))))) (show AA n41R n41T n41z3 from zCons (mkMap (m:=0x124179) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x26695b) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x400962) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x140728) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x6582) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x12057) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x104962) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x114973) n15B n15L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show AA n41R n41T n41z4 from zCons (mkMap (m:=0x416013) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x74013) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x156113) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x116513) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x40026) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x104162) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x112157) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x562) n3B n3L (by decide +kernel)) (zNil))))))))) (show AA n41R n41T n41z5 from zCons (mkMap (m:=0x100742) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x74939) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x174939) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x782512) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x692042) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x402962) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x215685) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x68358) n28B n28L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n41R n41T n41z6 from zCons (mkMap (m:=0x174924) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x472917) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x92759) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x172957) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x204962) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x314973) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x640228) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x608442) n15B n15L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n41R n41T n41z7 from zCons (mkMap (m:=0x843731) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x843037) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x143937) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x460368) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x874082) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x780274) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x806582) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x917295) n22B n22L (by decide +kernel)) (zNil))))))))) (show AA n41R n41T n41z8 from zCons (mkMap (m:=0x172259) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x422917) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x44739) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x144937) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x848026) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x606582) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x414973) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x224179) n21B n21L (by decide +kernel)) (zNil)))))))))))))
def n41C:=(IC 240 (IC 112 (IC 48 (IC 16 (BC (JC 512 16 0x543628090041c080f0701605158d81807000)) (IC 16 (BC (JC 512 16 0x8a23793444829199312098a04b0245a22815c06244b02410e31851888030b8)) (BC (JC 512 16 0x888a1944025a23814d0094354a32c50df312294045440c91116298a880d101160a2228348486d2)))) (IC 32 (IC 16 (BC (JC 512 16 0x64420851f035b101a8d14c24588901a38020c0c2b404a20334808340458172444182)) (BC (JC 1024 16 0x760b05a2223c1ab36b02a36201a422a610221a18489ad880ca10425a6c118ca4048580d9))) (IC 16 (BC (JC 1024 16 0x742308c47049a0c147565a9c9ae8a0290159ae88069b8281c8401183e190)) (BC (JC 512 16 0xcc57c48ab5153180aa98e05478a696206549103244c4e21ac12c486aa8244c120226be206578))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x432269a2032b2463288a1158098a98732a191422b26a06a10c94684329a11c12a7880c91ca9232c51cf9)) (BC (JC 512 16 0x4170a28848543551c0a858819303404a12206510496b680522606223c6442f18b8e0546c40ca2c331609))) (IC 16 (BC (JC 1024 16 0x8b8408a21a8326a880c91da0128b880698089888b06a26380a89880698c89880c6221832686304a0888870c91981)) (BC (JC 1024 16 0x8f8806880616054570888d06a1821230a51029816a228788e0259620328e433888481826b608a9a889)))) (IC 32 (IC 16 (BC (JC 512 16 0x40624555c68a98901155b14324290b1365ae28150e214368d5c388a15a824c4918a0cb5045897310cc32)) (BC (JC 512 16 0x4243b52020e2aae1595151e1a4168c4c50688b02d4c28a2242c16810185155f14326a60c5350690d09a512d00a))) (IC 16 (BC (JC 1024 16 0x64226091de17a23a240a6b18585a88ab14632a32240a603c5a9e98e418a9aa281ab34632a391dfa614022a29a00a)) (BC (JC 512 16 0x848a1945420c90d0ad5151e32890cc50c51f72c7e1f853450cac5a83555180a4740c33269628655b141a)))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x4558c34388ac1a01480d48a8e680543c308aba201518d60a8510c5438c887031e198d8a0d119e610f28881)) (BC (JC 1024 16 0x8a660c88991828a8d06a09a88a658a0ca299432422260a30098a470c91e28328b230a88c8143622a881014082504a9))) (IC 16 (BC (JC 1024 16 0x6b2463431418a624c98b324e86a8f0690981230048cf18d870c88211405a634193419411)) (BC (JC 1024 16 0x41825908182404182a31062ab04508a219412ac8902aa23432470a538442250c0a622a6851c2a42585adc1)))) (IC 32 (IC 16 (BC (JC 1024 16 0x478d0ca21848a6a065058a2a404742981ac626018508d1414082a19098245860891614228a6b02a25ac0a854260a25a81a)) (BC (JC 1024 16 0x670450181aa8f0ca299c12a38902950a78d0ca359832880842914224840a2189029910982676b18a351c32))) (IC 16 (BC (JC 512 16 0x6440b1a458522d51e3247670933a384a3c62cec61240c4c588506d28ef18f87194392517030b1e32)) (BC (JC 512 16 0x24342e485c28109a0680533b865104d0baaa841947a38c91e3c64cf5143c4d8b58299cc2428582))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x21206a21432a88d06a386a8848861814720a363c1a21025801184470c91e103243026950c0a840c6161032)) (BC (JC 1024 16 0x4c218672463da81a640a59c8144186b61c324732510c9aa870caaa3c1a652462d9492802be1432))) (IC 16 (BC (JC 1024 16 0x8e452491119866a22830860c5a8b9aa860c99a1c328f8d0698c1144870c9ae296a870c91209a98f0688209)) (BC (JC 1024 16 0x475451d09846124a3104d26b386962c2247285a879636a22a05ae2a871c6c5a832435a629a41a4704590f9)))) (IC 32 (IC 16 (BC (JC 1024 16 0x63366391c128b8a0698d8892888902a26200a602a6322c0a6b3c61d849242826be241a8e8b029aa241aae8b02a9e241a)) (BC (JC 1024 16 0x66456e88ce942565aa107a22245a91c32476a0c9ad8a2a868b08989ae2aab85089a8316906695a832b26a0c90d21))) (IC 16 (BC (JC 256 16 0xad47328ac988c9b247328d438ab147324431b24432b14432666a326a66324766aa6647aa47616a237a238f2a)) (BC (JC 512 11 0x23ae5986354cc32b266197810ae362cc326518b3238c91d98648e31)))))))
def n41X:=cutIndex n41Z n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[]],[1,5,6,9,13,18,22,25,27,29,31,37,38,45,50,54,61,63],[0,2,3,4,7,8,10,11,12,14,15,16,17,19,20,21,23,24,26,28,30,32,33,34,35,36,39,40,41,42,43,44,46,47,48,49,51,52,53,55,56,57,58,59,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp:TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg:Cf n41R n41T n41E n41t 491 18 46 n41X:=AD n41B n41tp (AB _ _) (by decide +kernel)
def n41w:Code:=K 129 0x1efc905f9286c52b724f0d1ae961754b0 512 455 [0x10b8cb41809f778946527ab2b46af150a4e42772fa36aeb73950a86abad159dad55552552a44ab283e109f510e2975cb3e213aaa8a95ecb8e2c82d53aa536b2a06103249588929e8364]
def n41h:Code:=K 983 0x7eff264e4c9e4993c9939327c932724e25c9f13263ae98c9f131a45786f44c8dd8eb9321a7f264e4c9e4c9c993e4c9939327c99389c3b6a3645f24c1ed4bb23c993923fc93292b27c42f64e4c9e264f14c5b4b5e4c9c991c5cfc99393279327264f9327264f264e4c9fc99393278993c9939327c99393279327264 512 455 [0x3edc4cf662f50c4a228d029a1bbdcaa32970371a0c544574dc8f20b256e7c0231d4a461ba069faabcb2d86c0561fd62311c81c547d9aad5463d7e38d505e2e0b4335ea2c7db420198d4a83c465181a0507c9ccc523505461e7f248208f06ca0cf617058210871328ac207af077fb7dae872b8bc423954155488ef363a6cb6471784c05c2c762ae542974aa4d2285409d4923d158a44e1f0883bfdf0ec75399a88231984ba230ff4f8188bd59eaf3994425faf976b5d88bf5e2e4f0742c930971675b4c64225d2a4041b3787827c3911c357a3c6dfc5206642c92c21d4d58d660500380051092d230250e20383beda6b167a8d266b196ea64fa62f5689d885bf8d09dfcf772b1a4adb491105056e5bd0c44f475a620c21d0742c4917044344e0080f4f8eb9dbed13095ca9ced55314076369c4d976b65529d309026cf4da3f60a34ee3ef58262e72200b0be64f3797c3deeef63afd5ea7479fcee6f3393c85c14c70240648e25c6deeef75b9dc6df61add16833f97cae430f85c1e0b037ebe5eeed74b5daacb64ad54a9d47a25067f3b994b21b0b8541a04f3793c5dce872379bacd652f95eae56aad48a24fa75389b4ca4d228b4521cf275399b0d2672d9609043137abd3e8f1f8bb3d6e971f85b6d96bf5da5cf6733799cc64f258fc56270d7dbc5d6e36cb3586bf59ac54e9b439e4d2672e96c9a391b8741607007d3d9dee9,0x1870b7db0d66933960a14f2692e954a2250a7e34168ae2fee6d7679dca5b6c15baacde5f218ec661901]
def n41j:Code:=K 1127 0x7fc4db932793272649fe4c9c993c93279327264f2630d9627e5c47c9323c51d743937264f26327e262c3f519c29f523593c99389f2631e07ec98daf264e4c89b91d7c993932793272647f9327264f264e4c9f264e4c9e264f9327264f264e4c9f9327264f264e4c9f24c9c993fe4c9c93932713928ce6c1f9364e49963c99e4993e264c7e298d7449bc899d644 1024 409 [0x146494db24844e7cf40a169e900218b9d440c213f7e2383a07449e1805144060b816eddcbea01106b8200da7639735bd684c12b4a8e7354a61403b0d9384d8bb2d8aa29c982404ded13d1b7880fcc12343ede5eb45c77eb3a9e80721037c0b05f191e6795e1779dd761d7755d4745cf739cd731c9720b80e001ddfbaeb78a48f7ae0512719bd6edba6e5b86ddb06b5a26819f65d956418761583609815f97c5ed765d16b5a9655915a5494e04947511414fd3b4c92c4350b42906408f33c8f13b8e8390de374cd328be2bcae2b4ab290a227c9d2709b264932448b228871e4751cc6c1a46716c5812043099ea7a5e878de2765d6749c7709b66c9af6b9a56799c66d99661936498f629896197d5e1755c56c5996157d5956153535434f1344cd2e4b5264711b4390540d003e8f63bce9384df360d6348ce2c0a12789a25c95250892147e1a05a15c2f771b56cd9d6516d5815b555374bd2147519431013ece233ccc2f486128450d014685775c9514a4e0370d0314885746eeefb0e9fa2e879a23cc9eaba5dd018010b71f0412054fe537d000c729453118376a97932cc3300ac1fc7de34b1dec2401c31ec439e2783e5792e30294d4b528c3ded4fc38ca81785c0b419e9b9ee5d5e5151f36b840cc4e083b8e1c351503c23127210521983079de4ee5204101502f783c0d920c7be3c711942b0287a05de077ddb76b98e4f80,0x10e2c1c11f7f553b3741ca715c46f1b1699966458b611805c1635895c5414b52949521425013a444094911e4551444d0f421073fcf83b0ea398d4208631845d08c1f74dc06217a59d574e528424fd3e4ed35cc42fcbc2e4781d0591304b458eb34c320881eebbab2e8a90200d1a81be146febfa3dd427e41221c01370dab68d8d0317f320b225bb6ec9a95586b1800e283992d055e5b91dd80f0a821705be2038e46025e739b2cdb46b1a86919a6316e5313e4c4f534476109bf468fe3dce531856]
def n41g:Nat × PackedIx:=PX 256 72 131072 120 [0x1514d183ca24e2718079383414a21e53530286820244e105105020009c3c38380800041380034044e000428a703c34100a5108050509c08101a0d0007a709c00004e0c0c02878214410244e0f02a881420aaaa060642421394400100708058583c14000c6a6a028000400120c24240002804040c12052713828201c00020909020203420120201090c0c03434a2a20f0f13938000010100505]
def n41d3:=F Wd 340 ((U 512 56 [0x1daaa19082a94d76a76aaf1abbbeaeee55559da95ab2a8b55655166acaa2c55954571907ea8e6abb955b5676a4c3e10]).take 42)
def n41x3:=(B n41d3)
def n41d4:=F Wd 340 ((U 512 56 [0x38d55dab75697eaaed56a68655576ab5262aaad35daa2ab535daa1ab535da9cab3b55a5fab3b52e320f842a8ed550c83e03aa3b554320f806a8ed550c83e00,0xaad35dab2ab54eb151ac542b14fac53ab141ac4a2b126ac465db5776b0aaeed55aaaaced552a6aced56972aced55158641faa49dcd5793b95aaadaac2dda93,0x1955274ed49a36aaed5525eaced56a54642aaa4e9dab35555674ed4a8a84b5476aa8642a11d5274e6abce9cad556d56750b76a56ab4d76ab47755a6bb55a39,0xabc9ddf5793bbaaeed74b56ad4d76acaaced5b55ddab356aaaab4d58ab5315593bb5aa95aabb5aaaa405569aed5955a16ed4a9c6aaed5bab4b95593b555457,0x9d39aaf3a72b5596adaa535dab156a86a93a8e42ddb559d42ddaca4ad529aed5bab47354a6c9ddab2aad35dab256d564ef1]).take 268)
def n41x4:=(B n41d4)
def n41d5_0:=F Wd 340 (Y n41w 356 512 [0x1b70d39714ed81b711f08a5b6e220f014fab10b0680977ce85eef457484a7656c1675ece0b78c0a5c76dea5b6e2209012f6716e03012f6716e01012f6716e000,0x1427b8ec0cf31d9101bd4b7799c45b4edc34e5c6c1edd83dcf6c733dbb0067ab60b4ede0a76cbc0df956b83c8ef5bee09e5b9ccf2dfe67971a72d92622d1662d3,0x35f66cf3a11f53fb309fd8760ff6c1ee7fb7ba7f523050d2f66cff6d08e75f6c2103a96c21fceaba42531171a756c09dc6b50b3dc770cf31da600ebd9c13fdc1,0x3ace09e5c50b7a9716fc8444bbe742f77a2ba426cebd9c16e9214b8eef3ad4be9f7d91c1])
def n41d5_1:=F Wd 340 (Y n41w 356 512 [0x116fb8f21180a6fb92a9450a211c242dd4d4939b21311a8d280a349828dfbfd3efb307df61e35bee2d1a9acde75acd8e75bed9702b7dc40ea5117a9cb78b711,0x1d6c3303a116d3b70f13dbc5a27d70599ed9700f6f1036fc85bece089c05bece089805355a0635bec946846a37ef53d61e27d71689f5c1667d6cb807d7103e477,0xd023ea7f6613fb0f13fdc5a28697b367fb684b814bd9c4ff714206dc5bee3835bed946b59b3cea6b799f58760fad83dcfbea640fae7704fbea5019d6b6cc73a,0x32ad02cebd9878d2f67168d6b2647fb38e0d7d9b28d6ab60b67517])
def n41d5_2:=F Wd 340 (Y n41w 356 512 [0x35bee0e8d08b59323eb38ec7316a5f4fbec89f7dc765c016a5f4fbec8e20629f6d08e405a3a166ff314a414e5670191e5c6b10ba12e29c1c085ec9e5c778b7,0x27df64706b7d93cd98b7d9c50002df66cf4029bee276016fb8e0d6fb651adf7059d6fb6790d18a6fb92adf59007df71c1adf4fbed9f7dc4a35bec9e75bee2790,0x2711a97dadf5d2134237d91ad4becc54df7255bead80fbeacc2eb52fa7df6461e22d4be9f7d91c5a229bd6216980165f213c18fb3822cbfd9288b52fa79007d9,0x665fee48508e361f6b6457481f7d7381f2ee603e5dca13508e12171d4df725629974e692852])
def n41d5:=(n41d5_0 ++ (n41d5_1 ++ n41d5_2))
def n41x5:=(I 64 (B n41d5_0) (I 64 (B n41d5_1) (B n41d5_2)))
def n41d6_0:=F Wd 340 (Y n41w 356 512 [0x41a00a014d4be9e6fb2279bee3ba8bf12e766cf3eda16f535ced9e5b4e5b66df954d6f91dea6fb62209012f66dba4a97b36de3003012f66dba4a97b36de30010,0xdc3a8bd9b1d057d9b19857dde8125eca72c99272ce3b3af66e19d7b3606deacdc34e5b66df954b36dc46a52fa9cfb229cfb8ecf2df23b9e7db11f0c6053ee3b,0xa7becc59f7db8679bee279bed44fbed819e7117b69cb685b9e5b6fc846a7db1149784517b29cb2656dea6fb6220f014fb8efc20d0165fdf34f2ff779bafb2c80,0x1dfbdb4f5b869cd714f5b03e477a9bee33cdf6c8f352a26c8a228f88e1e24ec3811b8d280e349838dfbfd])
def n41d6_1:=F Wd 340 (Y n41w 356 512 [0xdb4206dea01b679f6d500796ec1c45a25c744b6569db869cb78a72dd453b606dcf3ed8ac3954034403f6c501535be4270a9adf213054d6c938e1e046b7c8efe1,0x6453df71d9fecdd83fdbded3fb690840ea6fc76440a9c4fb687f3a8bd9b23885eca72e3b3af66e19e2f6713cfb649c5f811f68fb3169fdb869cfb8a13af66d3f,0x223ecd9fecdc33cfb38d8afb3760f7a9bf1da602a7dbb0740a8068807ea623ed1f662f7b3fdbdee19c47da3ecc5a7f6e1a41e7d4e7dbb079f6e73435a97d4f7d,0x3bf7fb8cfbee35a85d6a5f53df6453df71dc3a9a97d3cdf6471a])
def n41d6_2:=F Wd 340 (Y n41w 356 512 [0x14f2ff779ba8bd9b1e05092f653964cacebd9b8675ecd81b7a966db88a485352fa79bec8d954cbd24e28f811a97d388df644fa97d983cd914470f0237dc77e1,0x114a287108f513063edd4d44cbfd3cdf6f1a9acdce7537dc50d4d66ff3a9ace33c51f127616539a9927accc59f59b8679adb33eb3606dea6fb8f211165fdf3,0xefb3655becd943a11bec9f7d9878d6fb38b46a6fb8a1adf66c8fbece207508f5b3cd539ade27d6d981f23b8a6fb8a1a9ade3c848029bee3c844029acdfe6210,0xe8d001a30187851a1e1f64f301ac70bac06cdc3a980db66280108df66eb7d9b875becd8189c04237d9badf66e1d6fb3606260108])
def n41d6_3:=F Wd 340 (Y n41w 356 512 [0x1b370ec56b3760f7a980db3cd539add83cd6d220cea6b7611615bede27d66ec1f7dc69eb9db4f7da8b303a9adb31b054b789e6b8d3d6e1a735a8b33eb6cc0dbf2,0x40ea69c764406e2dfbfd9badf66e1d4df6d98ac0508f5ce9e68f851bf70346030f0b27980d6385d60366e1d4d91408dc6fdfed9f7db878d6fb78b46a6b3779d6,0x1b2ce03eb38d6a175f64829eb2649eb38ee1d45ec9e2fc08fb367fb370f1afb378b46a69c76980a9f4829cd71db3a9a9959e7d4e7dbc50d6b2649eb38ecff66f1,0x3a2216539ab1c13d6662cfacdc33cd66c1e6b6cd0fe62cbbe69e5eee9c51f12760bd93c5ec904f17])
def n41d6_4:=F Wd 340 (Y n41w 356 512 [0x6b7d9b45856fb3739d6fb36740adf6f13efb6cf475beb202cfbea7bede27df66c1f7dbd1a103140366c7402def204f7dde6c6e02997b375359bb15359b9cff3,0xfdb0cea6fb611614237d4f7d984f7d60859f7db87a3422df7a32d80b2f91460c7d9bacbfd9c6b7d9b48856fb36900adf66827d4bea7200fb29efb2367df66c33,0x6a746811a8997a2692851352a26c8fa7df660f3a3c08df53df662cfbea7bedc3c6b7d4f7dbc5a3508feda456fb3307df661d8adf66c1ef537db48854c06d9e6,0x308fea7beb042cfbedc3675bed9cc34629831e9c23f84853e030f0b27980d6381f01b3307847f6f7bac06cdc3])
def n41d6_5:=F Wd 340 (Y n41w 356 512 [0x370d1802df66e1d6fb367ba2c0532f64fbeccc1f7d95f05d6fb370e7316fb367bd4df6c333a00b7ddcf08fedd6fb6ac0a11bea7beb042cfbedc3c6b7dbc5a3a3,0x1df6570175becdc34800b7d9a0ae02a6b9d2a7c061e164fa97d98badf66827d4bea780f1a1c1c4f020e401f653df4829efb2370eb7d98762b7d9b07bb3111fd9,0x1fb3537d91a9a97d3cdf644f37dc679bead02eb2ff661e22d250fb37597fb38b444c3ef204d87eef375f65f7b869029ace3bbcc53e5601698016fb370d2202,0x1847be9e6fafbc8d6030f0a343c3ecb1c2b7bc013df779a0d423df71d4df71ac42c5831f64e06cb340f80f1becb1c0fbecb182e18a6a5f6a65f2131197a32f260,0x66face032a])
def n41d6_6:=F Wd 340 ((U 512 56 [0xa6d0e751c85bb6ab419d49e2557a0cea4b58a0ceab33a93492b13a9248e16edab4ea16e56ad569b3a8e42ddad0aad36750b76b3d96ad]).take 48)
def n41d6:=((n41d6_0 ++ (n41d6_1 ++ n41d6_2)) ++ ((n41d6_3 ++ n41d6_4) ++ (n41d6_5 ++ n41d6_6)))
def n41x6:=(I 192 (I 64 (B n41d6_0) (I 64 (B n41d6_1) (B n41d6_2))) (I 128 (I 64 (B n41d6_3) (B n41d6_4)) (I 64 (B n41d6_5) (B n41d6_6))))
def n41d7_0:=F Wd 340 (Y n41w 356 512 [0x3f66d22b7d9b1b80100597b36deb2ff66d25597fb37180180b7d9a0d80805becd06e987ecda456fb7a3adf66c6e1597b36deb2ff66d25597fb367fb36de30010,0x41602997e26b9fd9ba9bede8ea6fb679bedb34353ecd9e7d9b66dea6fb679bedb3e5537d9b3bd4df66c44009014d4bec9e7d9bdeea7d9b48a9becd9dc100261,0xd9b1d054fb36370a8bf100f025f66cf3ecdb33cfb3685bd4df6d99e59b6fcaa30fd9b3cd66f91dea6fb3623517fb3679f6d09e7dbe479f66cefe18c0a6fb3751,0xcc8d838053ec9e41cdf671dd4fb37c81a02df774e65c0d02597e26b9f1352e2647d93cdf64c8f37d9913cfb2c803cdf671dd4df66ea35301b3762a6fb6cd0d4f,0x337d])
def n41d7_1:=F Wd 340 (Y n41w 356 512 [0x1fb7513cb6df954df66c4e1537d9b13054df66c8f37d9c4f37db4279adf23bd4df6f90882a6e265fed9e6fb684f37dbe423517fb3692f08a65fec9e6fb26560f0,0x1e228f8997e26a5c4d91f539f6f74e6fb65679bea737dbc4f3eda41e6fb7a343517b29cfb365679f66f13cfb685bd4d914470fd4e6fb8d39bed959e6fb789e6,0x16f537d9b11490a6b9fd9b0a80a6a5f66c2802997fb3655352fa7997c8a201a269287130638807ec9e6fb2279bee3ba997fb38d4fb3762a6fb78e8ea6fb6479d1,0x66fa657537d9a8d4dc4d73fb6cea6e265ecd9e6b3685bd4d66dbf21114cb81a04b2ff64f37d932ba8bd9b])
def n41d7_2:=F Wd 340 (Y n41w 356 512 [0x364f37d97dcf37d9209e6fb3657537d93cdf66f1a9bedb34351c3acd9e6b6cf91dc537d9bc44802847071c3becd8880537d9c75352a228e0e3860e4ec37d9b11,0x1b8cf35ce8847071c3bed9e6fb51675359b1b854d671d9e6b37513cd6d9b7a9becd8ac390a60344dc4c07ecd8a00537d9b1380a6fb3626014df66caa11c1c51ef,0x1209e6e265ec991e6b38eea7d9bc6a65f89ae766d9d4cbf1147f66cf37db6685b8a6fb362b01423df4f301a24f03ec9e6fafbdd4df6f1a9becdaa02a6b3762a6f,0x225becdd4df66d9d4df66d08dc0537d9b6636014d44df66ea6e26fb3687f316fb3633016fbba62597a228fec9e7d9])
def n41d7_3:=F Wd 340 (Y n41w 356 512 [0x1b78d4df64f37d9bb1537db47054e8c1c23838a3dc4d73e26a5f539bedef679beda433a9bedb346054df6d9a242a6fb3739d4df6f4684537d9b3780a6f9c76440,0x4537d9b3f80a6fb37398a6fb37537d9bb074010971520df6ea6fb78d4df6d9e8c537d9a0d423df4f301a2603c4d0d0fb279bebee79be991e6fac80ba9be9e6f,0x9e6fb2279becd04f37dc7751860e11fd9b48a9bec9e6fb3762a6fb36910662847f66ea11fd9b668c014df66ea6fb3762a6fb36cd16029becda1405beef36840,0x19f65f7b481470efb375114df38ed30029becda440537d93cdf6683690014df66835352fa7980d134382893c0e248038980f134383ec9e6fa41])
def n41d7_4:=F Wd 340 (Y n41w 356 512 [0x646a60344dc4c07ecb1c2a6fb2c60a12df668351c3bece3a9f671ac02a6c8fb365537d957058a65fecd4e8f132fc4d250e26c8fb3788b7ddd31261e211fd9b48,0xee265c3144a5041c6183847ae74461838a3d4a89a30144d0d0fb3532ff65a61532ff65f7a997fb241a997fb2ce0a806cb342a52c20e51420e30efb26551877d9,0x1997fb364261def203e5fdf33f47861d465feee7997a49ccbe42728a10708e0e28e0e4ec32f44])
def n41d7:=((n41d7_0 ++ n41d7_1) ++ (n41d7_2 ++ (n41d7_3 ++ n41d7_4)))
def n41x7:=(I 128 (I 64 (B n41d7_0) (B n41d7_1)) (I 64 (B n41d7_2) (I 64 (B n41d7_3) (B n41d7_4))))
def n41d8_0:=F Wd 340 (Y n41w 356 512 [0x31814df66ea6fb36cc12029becdd4df66d08200537d9ba9becdf202809877d9b0200b2ff66c0602e8c1b0ee32ff66eb7d9b48adf66d0815becdb7adf66e30010,0x3691537db4353ecdb7a9bedf2a9becd9dfc22980d13a3c461e04b7132fc4c07e89a14164f3ecb342ea6fb36cea6fb3686a7d9b6f537d9be5537d9b3bd4fb37e1,0x1fb37537d9b67537d9b435359be47714df66d9d4df66f90880537132ff66ea6fb3686a6fb37c844537132ff66d2429d1e265f89b23ec9e6fb3657537d9bc6a7d9,0xcdf66cc4029071877d9b1b80a65e812df66ea6fb36cea6fb3685b8a30c1c70efb279bece3ba9becdd46a6fb6cea6b36df90a30e])
def n41d8_1:=F Wd 340 (Y n41w 356 512 [0xcdf66d9a300537d9b668901096fb37537d9b6684014df4f37d9bd18a7460e30c1c51ee265f89a97d93cdf66f7ba9becda454df6d9d4df66d08084537d9b42700,0x6a6fb323537d964054df6683537d9c7537d9b2b14df66f11461e04b7d9b4814df66ea229becdd814df66d1c029d1838c30708f7132fc4d73fb37537d9b48662,0x77ddcf3014e52c3812e8f024c3c423e228f88e1e24f435025072961071872f44d73a26a544d9144c07e9e6fae209a9becbef537d920d4dc4cbfd932])
def n41d8:=(n41d8_0 ++ n41d8_1)
def n41x8:=(I 64 (B n41d8_0) (B n41d8_1))
def n41d9:=F Wd 340 (Y n41w 356 512 [0x89713a3c461d44cbfd9a9becb342c537d9b4814df66d98a6fb3684014df66d08a6fb36dc537d9be429becd9dc537d9bf08a6fb371816fb36010])
def n41x9:=(B n41d9)
def n41d10:=F Wd 340 ((U 512 56 [0x29b3a85bb5aaad]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L:Lo n41R n41T 11:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3:L n41T 3 n41d3:=(f3 n41d3 (U 2 512 []) (by decide +kernel))
  have e3:13 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4:L n41T 4 n41d4:=(f4 n41d4 (U 512 56 [0x3ebf4f9fc8c9f2f77cbdbecf97dbe3f0f7fb9a5f2f97b7d9ebf5fafd7f2fafd3e7f7]) (by decide +kernel))
  have e4:62 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5:L n41T 5 n41d5:=(A (f5 n41d5_0 (U 1024 51 [0x211841547487c1f07c839ee828d7010047c4207c820338c7804c77f4c7359fc7c201809ee31def7e5fa08209459161c444886230820807ded881ec87deb17a1e,0x21b1c47c1c4da36e197b942860647b9f6854d77d6147c4c731d605515431d6074da974d547cc7c6a5d47bdf5625d274dd374dd37ccc76a4491f1541f1f37b9f4,0x1ee37dfd816167fa046f1f189a2535e247cd427d8c731cc731ce77bd427bdf631df60121d6a5ce1f07c581cd]) (by decide +kernel)) (A (f5 n41d5_1 (U 1024 51 [0x2107e409024c183a2483e0e5860e836078260808201801ff7f9fd7f1fb349f17bcdf7ea0a7e60a7e6067adfb08020080200802080203872077b5ff889ec7f221,0x52505fa8602b7ea154e9f9876180adf9856118420e829f38490e28a1228e121c2017f21b1c1fb86a121c9a96a5d0840711c87c1f07c73c727ea141f07c1ca11,0x305fc7ee174b923844d748e10862151c4c1805fd7f1fb]) (by decide +kernel)) (f5 n41d5_2 (U 1024 51 [0x6485464190641902a1902a82a250a9033fd021902a3fc640a8293fdf643829190641912e7d4a389624851b758625892081382a864c18993b81a1380a013041f,0x222019f82120c8a12145921235f72120b89d2145921236231ba218761c1ba1b86a0f864d78620a1685a8486085c061b8641546402103190081921635c29]) (by decide +kernel))))
  have e5:189 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6:L n41T 6 n41d6:=(A (A (f6 n41d6_0 (U 1024 51 [0x89cc420781a1c8721c071108701c8421c4707b9ef1a86a1a86a1f46a0f0421a86a1a87c1f06a109ee13c2d0f0751b819035ee0781d89d167d05e89916179f3,0xf035ef2d80d1100f7c9f0111f11c5920346a249ee334be01004010041b80413c6e550b731ccb1b9b513df50640a065ef1baa07b8791e03c7b84410c3c7b82d,0x1177cc0d0340d0e11b210090244e0240914451024081540d1480d035f3489220200913809020520211745d8e638511445115451148510200802051469169c514,0x1f68b0847e8c831c047fc83092297b8b631cd5321a37f41c1f1545506a8a0d31a95431d297d8780f1f69c12d0f1f6078081b9f56cc0845d177d00d0340d0e117,0x233021f88e0c50823968dbc7de008ba2f021f7320c87e4d334cd334cc731cd334c04354da365fd011fe7ecc88b62b7e1fc7b8d3361f634cc8354c7010c74c12f,0x7c57e445807c3c243914bf8047c00a3f901fd081fc078048e8d38e5fe071fe7ee38020d58dcc6354e78d8c63563501dfa8d0c67e4d6]) (by decide +kernel)) (A (f6 n41d6_1 (U 1024 51 [0x20274402741d0928721c87292c7c1c87c1c8721f0021c0711c8721c071010c71c4700ec0431c041a86a1a86a1a86a1a86a0ed54011541b9c5064041b87c1ba45,0x20473049938711f0711f0711f07c5507c820fd551f8550d993cfc1a86a5507c0b9a868cd91f46a1c9a91c95480c7c1c87c8147c1f07c8187c1f1a91c9f78347c,0x1fb851a81a9541aa4f1a87c1a86a1f1541f1a91ca0b6a1a669dfd0107d1a8d95507c6a4723e55455dfc1f4f81f1a9551541f07c8247c1f07c7e6111f07c84c7c,0x3b008c70106a1a86a1a86a1a86a1a80413e0531cc7824c781d545519431cc731cc7010040b8c70100482909821573f4f91c8721c07c1f0701c87c8287c1f070,0x2431e63211fb87e62021fa87a61319f939e1d980087e0fd988fc090db7de1583ca9462199725e0adf783a178625b0225d1c0711c8721c0715501d1c4701a86a,0x54c478338517ec054626c835a769e128321069e117f4d3364d9364d988cd901004851a79bcd99adef365b87e40d2a1189a5f8015369b26d015fc3e42d3e0d3,0x40908c7fe229d678884089d2778340800a768151885ca98821b3ca1a8305511c2b0ac290a82a0a4280102a0a616010047f8240902409024091fe0108c7f005,0x431c2a0a4c7010280102409024090240908c0100431c0439c283c0e73c61731cc78700431e1e31cc731cc7010040100487d093f4f90200831e1d010c7090c7,0x1a601c7057e1231849a5808a5611020f011a9d2f69b4da0a4621f016094621d2a20801008016074621c13808841ac00a9231cc731c8c0a42a0ac2b0a42a]) (by decide +kernel)) (f6 n41d6_2 (U 1024 51 [0xdd2a1ee0881f7de2a3263036cde2a6288d4c56f0d045d1789c082103845d17898082103846a700340f896247d8190669f0129d0229ba68d90104f1ba140206e,0xc53163233c208dcd13423aa663d316368b0cfa7ea78acc58cccf082a07fc04012298d0c50823a0a829a0dfe0106d145fd8c5ee111f67d8227e8c90346d7e4c9,0x1399d0a90743a1ba3f2fcbf90a442fd5e4e24757403034ed340bf90ced09e41004013b6883b44f09ccf300721a8c00106d1463c8ed2f078278b420080200822e,0x1c4841c58a39c051c48f3d422010052a2492a40900648024019169b01643a54a890a932a0ed590018fe46]) (by decide +kernel)))) (A (A (f6 n41d6_3 (U 1024 51 [0x22e81650960c9952539486a0b83c928fc3f24e1c8723f24d1a86a1f47d1f47d1f47d1f47d720fc8b62b8a26b3b47d1f66a366571c656990a30b87293250944a3,0x2438ce98936421c232a5e0b95e3182656324f581e55550c93d48c012500882295402008a10c02e0c004010220102295830010180083a010300124a8fc7296a59,0xf92a5c03e5b022669960c1387a36d900244403592000a8034921a81c0603a00871211891c58b62d8a014712a08f3d47d1a84f8e64f1c2458e1c68fa448d64e,0x1af6b80f6b00c36c4f7bc9808a5b3f02b0acfc97c20406613f22d30629304c109c273f8fe090243f8fe3f8fe3f260082638ac2736e670de7a834a936ca36be79,0xa86e4a3369ed4f25c9b93a4ea2d8b1374dd377ae6813c4f1e12d4d535014054d5351e0788adec9a6634dc4f2124f1466c9880893a69980089366897c0714610,0x380e0842108448a26488842348448c8d36884368da7cc840351647c8d210841443821122212a223484210840e03821084210449c5149c2121b5ae28d140de11,0x2a13a72010220a8510a8e3858220100521227210842348447c8d36884368da7d0840351647c8d210841443821084212a32348421084]) (by decide +kernel)) (f6 n41d6_4 (G 884 n41g (Y n41j 491 1024 [0x117ee1378a02817effbf0bc5e2f17fefd6330018cc14051146bb7fdfb77dbee6ee1378a379bbfefc7bedf67fefd233004934277a77ebb7fdfb79aa5b4c1a243a,0x6660c1563a8527d0465b381b0cd86c16782ce2e33a9b3c05860a302a50067e3676767673e1c166586a04d9cfe6173353e9c0186c13d9f71a65084d3034d85e2f,0x34335586185e71d4a691238dba908fd2065c3edf171a70d1e4f1c78899c6a38a58d389c55d1a4751865022d8745917910bc7c8a8923e45e5760c15782873431,0x55347a12f9b3b3b354548c8d287d0f43459e854f4346470f19a874cd43866b4adbca3941eb0f5d1f66bad2b3eecf3ce58b4f3962dfbfba15279cb16abb4b4b4,0xe05d59aa47069d3918eba98cf394f95d3fd7383d3c69a33f51d1bfa591c9984d9d9d9aea3434d15454f43d05d646bac8d75e84c06cececd75199a58d9e8f43d0,0x3663f671cdd123091ad262a4ec332a4eb079ccc766a63665ab13d5e62ccc59e28b2feb0605d59aa38ae2e463cc45660])) (by decide +kernel))) (A (f6 n41d6_5 (G 884 n41g (Y n41j 491 1024 [0x1b34504ab38614b2e106a292fa57944fbb3cf3962d3ce58b5a08355da4f3962d6969fbfba15031660c0bab354ddb49ecfd0993153f6b153f767fbb3d0a87d9e8,0x3199de683191a28eff87ff7e0a3f7ec5ff1e013fe17eff87ff7ed1fbf62ff8f009ff3ee233ae749c625a4fa6669348b2cb1d3e2c6c8b9588b7ce34aa45b3f2c6,0x2c580451c57163a3ce4ea67eb9be943b7e29e3e52d8e4cd9b0c707f0d1b1715c59d0c2bce27a856932b3239faa588f4f9856952b26b23f38cecd44791cf39349,0xfe1ffc3ffafff5cbfbf1ff9caefdfae5fdf80003f3eff7e9ff7e9bfb7fc3ff87ff277feb97f7e3ff6ffbf5cbfbf5425ba9bcbea52bf491714ff445114dcb45a,0xce04b72f80007e3ff7e9ff7e9bfb7])) (by decide +kernel)) (f6 n41d6_6 (U 1024 51 [0xc60180702008020080200802008035a00340d0219d02008020080359d0340d0340d154551545502008020080340d036a20340d67d6d154556759e6799d9c400,0x5101451024060240801809]) (by decide +kernel)))))
  have e6:393 = n41d6.length:=by decide +kernel
  have f7:=S n41cfg (nx:=n41x6) q6 e6 rfl
  have q7:L n41T 7 n41d7:=(A (A (f7 n41d7_0 (G 884 n41g (Y n41j 491 1024 [0x6718805c32e18c405c658a60b46200b7b09e6274293d92deb3b969d0a4184ac56d059eb2b0b078f8518dbd07969552acd0ba26ce239e7820d59faa6dc124f1f,0x679f313567cfab3cf9399d6160772de6c697cb0b0796447b4277a77eba343e000b7711d0ea5e5d61ec2b060ac56121812091eb2637f5f2492404d9c6160c404e,0x1e64ef0ae5097c3e2ee52c77642386cc0a38377ab17a0bc5c29c56b13021a3ba791d1c1b3eecf3ce58b4f3962c91a476891a473ce58b2476891fefee8549e79e7,0x13101013a718802d1880b90b14c168c4016f713cc4e52cf84b7b4ee5a72960d2be2e72e6851ae6e6b8c2b94b15b385dca58eeca470d981470b582e72e6851ae6,0x1be97505c10b7bd378138d73590bc5c29c56f0347750238696a1d7c5b65a945911edb2d74687c0185de6941d4bcb987b8c049248243024123da4c6febe026ce,0x1c9ae37eec9abe05f8238b659234380f2256ebf0a4d45b501f822deb9aa09c3bbde4416b5b4154bfc5db0d378e972c08b2cbe2ab5f6a0b822c74b2ebebc17c556,0x563b54ac4f92d1c22daf897afa97d0a2bdd13b50fc878e1f23aef7537b7af720f817b217be2a3bde5f73a9a955d7d4d4ddafa85b5df1219aef997bcbdd12f35,0x3392e60494b12aca184be57012d5e025dcb372c7d0acc1817566a8f797e4e46392929292eedcb0fdc4b6cbf33c88b76ec307c8bd1f6347afb17d08e3a5202963,0x3191d7d47f0bfc7103bd295a5344ae56e93ea3f42352bec5ef23cbefb7c88957a2dafa97bcf157cce897bc56b39ab1555e8ab30605d59aa060612e463cc5425,0x19726a95fb238031796fd30b0605d717159aa3f65ff3918e4a4a4a4b2e9970acdcb376e584bbdbd7b907f0803485ef8a8efd97f4ea6a6a6a6a478524f5f7d7d4,0x35d1d4cac9265d10111e012ade8bc56d5b1e41b4732bf7800c0a6d74d77c88fafbfbead8fb6c7b18fba4fe156c749f0295036fbb800bf657e94a796d734fef79,0x38862dbc0ae86a7e785e36b09ef0399de378f98f8436ef0f1d4aa9579e179ccfe67f3804eeb2dd8c1e8fa8d13b50caf56003b8fe41167f4fa1f920130dfafbb5,0xcae5780ebe0d0b2c007c8b56bea7b4c03406607384006062f59810965d5d52eaeaeaeac73861c35c05f6300bb05134c30d8d375d086419a0206d8be2eb1ce1ad,0x6d32be14013e882cec2f6db69e052fe93d4b6a32af9efdd1fbee78bf72bd24e95cad7668955db7c580596f33c3092eec30d8d348d05153fc0362d5781c99ad74,0x1c5ed5d5dddb584c76073b969d2b594786ff16dd7dace0d3fe476bb52b5acfdf92ac0030463e0d0bd8a56bf03195c37b5dcdacbfebfafbfc434d67efc16bb52,0x4f7dcd7dee84abdc46fb7de83d5cd0ae6eae55ab810fc5c46fb3f7765830ee56b409a15c5734057d9bde6857dce9d342bec2057ddf857de80afbbf0afb9c46a5,0x4b2eea5f4998324fd115cb860dd270714a6a94b970731f49f75a0c96d18f328d1868c965b12cb6041fc86cd1b90f9f911e1f6048beda995b890413df735f6784,0x20331ed74df2fe9ccf731a38f1e97f44b24871c01cd36381239753a355aac8bd925fd14a5111e529e1fe3b9a68d2c20d2f62ce8c5841c5f3e645cbe93ba9775,0x4fed0552f])) (by decide +kernel)) (f7 n41d7_1 (G 884 n41g (Y n41j 491 1024 [0x562674397bcf12c2e84cc384f22130c1898c85ef7d7579f4b5ebef354b091cbfa65e45cd52c2260f23cbd7adf22255e1420432d83ce8979aee3532bb513d57b5,0x11f61e2787f14404f57890a6713187c9e3593df119a2cd1261931297bc9f0793f88f3c874c2478a153f81ce45cad1860f3451de1430d93ce28888fb121b3542e,0x3161fcfc3fdf499ddf49ebdfc0f6578acdb79fd2a69431418b4be077776df6df6df1798f7217bdf5dff7a41fe902d75f7858fca3e8fbf2c2e4f0f21a2fd9e2fc,0x1d76759dd78bcdb387521e99fec7171b7743a84c60013d8d2b51bed8b4db399a78b89bc8a8a0db321b69c30ad37abf16177d6993bc4e7f3f2292fe19f8a8fe3d,0xb3bbd1d16777d9d6777e4198b7fd7bec5bdadeb7bd1a1858c2664731c18f7527527ae219ddf8e4def5fd7bfafbdafbdaf5798d4ebc6e5f23aececfbd9ddf62,0x3af141bdc86beff8f6193bb95b04feefac23a8f2c687f2f721aef437b0c14cf49afa48ccb16f7af7f798bd7bfbf1b162ded6f5bde6777f7d9ddfdf6777b7d9d,0x3a9bdbd7b90d78ecc585ec85ef5def151e213361d4d4d4d48e0dee435de8ef6437929a89db9b0c4c515d7eea3737b90d7de2e2f6437b5e2d27c13894ee8271a9,0x494b8ba5532a12e2e2e2e3e5327c847d64b689b40c7e6442fa13df427971e5d3ef6775deea6f6f5ee435e7ff1ec85edeea071199b4ea6a3dd7b08ea69446bbd,0x32497d8aeda1a373fbd8ded5f3464926443ade7877fc8def8d4c8a63f3fb7ab2a326126de7db0494b551e9f5e0c1eb9008fb219904fae1623ec2847d1f762e2e,0x884f66a9b8943993acc24feeea83c944900d1f1121c671c2c6152729ca72892462f5ec864e55d5db7a6a49757603a7d35d5d4a48224c06b61136c05b46d93229,0x772c864cca7231f1e2a84bfaa84a4bf8598d159816605950b330cb372c5d2cdcba59bb23c5cfeaca859ba4d3fbfb2b12ee22595cfef1716d2576960feeea82e,0x1b038a713121c6cbf2789f097762338d1de4e3fa5dc5fb2c959ba5a3fbc5c44bb4b67f4b8437544eba59bacf02e96542cc8f7542c8271f9598302e966eb354,0x574b38acd51671128fa3ee463929292e3e7182b094977e2592595925125c18174b3759aa2cdd1119c4e46392929292ae96174865fc39c8e4c5663a772e59371,0x762543b1b1d3980a56aba72f10c3d89e633d39e6121de6dfadeb3f6b0f5991e5c7f49609c885660c0ba59516782cd52a1644a6742b032525dd504b50b1f3060,0x10dcac9865f276e662fe9970fdcab95898bfcd64ed9fed1a6d3b1179609b95d54bee6d914c3275a2626adf6b64293cf4e3a2927b1b1b1d39889ff4d24fa72a9,0xf4d24e5c23a94a562287d1f6513d33cfcf7f57e9cce5fe3c4b3239bcf4cfd027bcf407a47eb075633219ccbf06473ae39572bae4a04ed9db9a49f0719e5cd933,0x11f0c02851d1ff4fa78612e91d21d21d4a5294a562294a0d29434b2ee1ee26757ab5ffbec8f52db387b81f1308d02855618601c6067c9478524c7d921cd0fd83f,0x36cbbfc09e4abcf3f3c7d1f6242ff291b02c09a0bfe78a7c94e46703601f96d70eae66533a17e4db9ead88cee44496db7ad9c82851d61861860142a5189d92,0x6783afb5dcda8bfcaf5f7b8c034ec679384ea6782f619dc965d5d52eaeaeaec05be61126175767a33a9848a96696d734ff079af4196aca7b59c95a94ae493129,0x30a9cf54119a4a68b50170975e62ed30a1a04bdbf968433f99a4a883691b4371e13334a55edfcb1ee852fe9ef7f7c7b8df4a14abb6aeaec04dc263b3c93cc4e,0x8f9a841e8e5acfc5edc2c7e5cf59eb3d3dba00c007e5cf53f9f97e56b6bf97e5f973d4d4d7cbf2a4a5449f2aa832719c672d046d0a14a56aa862f6d4acea7e5,0xd047998ec1e68e25965976ef7fb508b8f6f334e2710c1b9982e17d764965b02e920399901fa09fcf331d2cb7bcd1a427f2d5cb])) (by decide +kernel))) (A (f7 n41d7_2 (G 884 n41g (Y n41j 491 1024 [0x140699a852ae30ec4c522cb2cb2cbbadd5e117f9476243752cb2dff75ba974316ba10bde5fe222a59be296fed6ff10952cd0ab6a0a18b5d0660f2ff10152d68b,0x54922ff5dd28b0d8e5256c7a4ceafd8f81a589fe5b0245f245cff9de7726b907b020c464af489856923385b67120f7bca3bdaac2937c545b5036929429378b5f,0x14b8068389d3a65c09eefb7d4b9856953be791e479215a68b38ce42b55455e457390afb7fb7eb053d42a9e93d55556dd28615a6cc2b4c9793716d9c4b7d588f55,0x1f495868b223db861a0aa848bd305c4f2a6f71352fd37cb8ce24a5f52fa8b1dbc364f5ed2c7c55248b6ed2474b7771ad0d175b96d072dc3c9025bb5a43a0dc5b,0x3aeaa0c6047403a0d202604ea23d33f0268de8de8dfd3a8c877cb8ce74c7ca236d48de1a4ad92fbfc88f1e1867d5421f557eabf4f98c0ca4bf181501a8970b97,0xec658c4eb8fafb1fd4e7454c529a1ea5210b55513134c68850c28c1ff362b14afa9caecd246369c4e3502faec92cb64c1f4034f1a80db7fa0490111e1d01e5a0,0x1ab4c0279d7c8ebbe275f9ddb9de75ab5e779dae4d7079de779de779dadcf3a286f5a38db1d5867f3699ab8ef3f9dee370c46c7191ca7dafbd96746cc4d1549,0xecfaecd8f631975366cd9bfbf9061ec4b2d8ac8747c8b0c25071c1df4f63efeb6ec7deae35e9df8afe55d7285294686ac3be9ec7df1f7fa871eed0fad567d7eb,0x9ffd668feae3486acc9dbd9b366c4b63fec3fd88bf3bced644f360793e66c8396c7fcb607b36560721c6bd9068d23810d763d7d4deac3f63562590db366c0f2,0x67d3aa9a40e9115d50f751ee3b23a04b7dac30864c87ea818f1f20ad0cd47455bd8d8d89aaf0efefec6c572762b83355d9dfdf0f603ad8efefc834d169a9a9a,0x670807419204906c65d4aaecaaecd9b03d9b14f8c876aa12b22eaf2f46df6f9e8d5a9fdfdafcea52a77d4a1df6fb7b7bf6be3a955a44d577da9601fdda8b3449,0x6c53bfbe658f0eb8fae3cf83b10e8b0cefec0f5d1085ab18989a634428614615da48319b158a57ef3a68ff69c4e3502e17d764965b026b82e142e3a9024839a0,0x11df1a2ca3b281bcbe3d9247ca236d57d4192a7c1e2111eaadbaf6d8fe5f15afb53532d7aaea0e35deef6f5ee435c46b8652c471217b7baef75f8a8f469d8ce8,0x2f2cfe5f6262d01f727f2fa90b1b71f737104866d225a80b889cbb8f34633727f4fa1095aa1097a1fc822df433f9b65c8b0b2165869d8c7f2fed78651f5c7d7,0x1eeb5cd735cd06d34eb9a0d681fd9a494c2af3bef93e4f9094b5cefb7d6d1df5b270b44fc9681f93e4252d626576f9feb4ae9de5f90f53caf2a9e5795e5795e5,0x77372cad9548493e34f06cad04611263712dcb38e5591ceb9685a168655b78a8c1add70e3b30f338ed53bda059d7e55b6cc0a75cb42d0b42d334293975cd73ba,0x1083e107c8b32e1b04cc3d91ac8c3ab45ba6cbf7011ed433976855e173d1de8f679121ca72db081b6ca9c6719cb411125b86063656d227296b2b655ab5b2b6576,0x19e7f59f3df9f3ce3e7d909f3c06133121e39e4bc7005a38ce3121812090c4881c98dfd7c040739dd631013a7188052c76ac7860e9b1a068bd5c442191eda331f,0x4db1f9cdb1f44bf3c00db1ffd801b66da559e79eacf9f76af72cdaf59f3eefacb16abe0702acf8209f3ee96b8c9692083702afd7a347ae711cfb69ab9e744bf,0x4215f7293fba8e8ba48f73148feeb34319288e8bd50c4fe5f20f6025f6c053ce3ea41f520fa907d493ce58b29001483f0493c7e71fdc7f71f0000d03feb36cdb,0x5433c0af3f1eec34793f0a154ac30c1d121d21cd0feed25ea60f841a78d9a3ef0a5111e1e4a868056be32c96560eb07d17394874ae521025d06685d0a5c47440,0x1bc0c39c6e3a686c3292dd541bf2403adde0b45fea15606d0c1c1944eaf4faffeb2dd54f96d05aa19e1814d53a0a6453a0cf0a5029a191433c0af3f1c2050a64,0x548a478de39bcc76f379b84f9ee3aa428949d678f98e911e])) (by decide +kernel)) (A (f7 n41d7_3 (G 884 n41g (Y n41j 491 1024 [0x9e4bbbc5c5be07c757836251d2cb991c5f4717c2b7f975509e39b9a5b08bb308ccd261badc634bbf1a584085da177f7e5f74122e5f02ea5dd4b2eea58e8756,0x6db94f33584af01e8e5ae8a6c045f212b041f8891d608c4d961fb2c3e5332e3e41ec059b1ffaa20a4797715e27f7f7063839fd25ddbb70eb264cc209f3fefe3,0x11f6daf23352a92ed8d8d8d8d89ac38a5341ec07851c40cd4f34bf5347fb18593f950cd61e529ad8c2cfa4fb2d59a3f1d2cb250afa5af8b2f8822dfe2b596ac,0x1b3c18c9b354fd5d6e25cc338b459a1ceb871b2e2e0b3b3c03ed681c60de67f6cff553f553153678a14264bbbf14c9c74fe3059d9e0fdc489292e2c7f6893ab9,0x16a1177a9f592ecd9b1e5b361fb0f403ee4827cb62c5458ba545d5a2509acc7cac4277a1b3c1faa983012e0b3c16782cff551531336684c9777e29238e1fc60b3,0x6698d0a530a3147347fcd8ac52bf0c27fe92e10f2d84875ba2e3e9a3f1d715b550aea58e92845d90b2cb7f97b611c5bfde0bb48f331d252cb7f08b2cbb7796ff,0x36867ac1d2e96cb2c32cb5f1658f8d2d841965ac25c94e0c0ba582166226cd5042cc84aca34ee67231f46484cb2e9583acdb233a320294d243a5861085ac8898,0x515c18264ffbfb999593c97743de8aef82d3012e5a7f51545776edc3acd91432f63fbfb941993eaa2accc0acca8ee87bc337c0f8eaf06d949fdc8337056415ee,0x6d307959e79f0603cb16c16983f7f6f304f3cf3cfbb3e0a4fab9e79e79cb169e7cbc9f3ce58b24768919fab3ce58b2476891fefee85479515bdcfefee5849515,0xcd3dd8d9b260fe434f1b90f8ac35554175223cf723cb412f19acc8cd66666b632d59a4b60f0f01f80f9e79f06f827d5c183060df06f8279fcacf8301e58b60,0x7f56bf0e965b3814c8e2fa38be15bfcbaa84f1cdcd2d961865977c9ffa7bb1b1b1ff59a14b373307f35234f1bff43e2b0d5555759b517223cf64a8790ad7d7c1,0x17815dd79b9afa1845cf38fd59e3f38fee3fbcf3c511416ab00ab3f179ff4ffb7fdbd5fe1ffd563ffb47ea727dd9ff6f3feffd59e6dfe44bf3cdbfd4e4ffafe7,0x1ce8d40e8af5ee6047451f2fa8ca8e25f477327bb99c9d92fe92b0d1fdaa7b55223db0feb63b9851dcce0ee65b094e4834b71f19248143a5bc5d664717c34b78,0x4fc44ba5f67736362b922e36c6c6c6e67652dccc8861ec4e7f3a1bf73630b219e19e1d707733c296e6165793a3e41a5383401bdadcb50e5b7a8b8693c30732e8,0x364bed45ae8ff507b5f8770257dccf4a2f757e0ed25241ccf702416a419faf275adcba210f41037da6690c3a596a0116597752cb7dcec65fc27f45c3d4d8d951,0x500c7b0fefd3b99237ee67e723fc9639d633d1514f48fd04eb836e6f387c75738d87ebc9dc83ae88fb07e8377a7f3b7c837c2481abd4904e7b6a11ccaf8d19f1,0x76a948fa342296e6184fc72d40168c28c246177739b158a57e184fccaf8d1a09c8ff212a144ae23a248273d4031ec3f32be34680723fc84a8512b88e89201c3d,0x87a452e5fd2561a4900f55223c58658772e9443d228458614b77f9b97296ee5d2087a450c39d9ca718b7941bcbbf8d81606864b2df93b99c834b4727fa346265,0x2197552c32dddd4bba965dd4b1dbfab689bdc04dcaf65b1c4b72dcb772e966a1170d32dcbfa4adedb3a2a4aaa8e00e692a1cb61961e006e57b2de52d8edcba49,0x4caf81d7c0017a34e25968a3e2e3abeb90fd1a656afb2b6d53dd4be6eb45f1a5a74697817a616932c3])) (by decide +kernel)) (f7 n41d7_4 (G 884 n41g (Y n41j 491 1024 [0x27962d6820d5769fba347e9f3b6a76d4f567cf7e7cf989fd9e7ef57e7ce239c7771c347476f07477171c7ce39e30cb7000b2060e685e22713177af73023a2eca,0x11cc4f5330aefb1d3ce7a3d48b1a3fd22b89ce42b8e19da91aaa5be456fe9d2c236bd7bad9c689a6ef6eb557b936a76d4f3d59fba59b5fb3ce58b5a5a1f3cfa79,0x6da3e537dbef290aa7ac08989fb7fb7d1668a3ce739ce6fb9c8f5a897af6ab0ad577c8aaafb6feb0df0e68adf6fb0c7c8f8c1d8d1555aaee3a2b97a8d2d93449,0x238bd308e2eea3ebaeb9ae4b893c4b85dd4b2eea59a5b1ababdd8de98c27b928757c34b991c7fbc3fcb92f85550afc71618e2c3b216f058130aad642cc4f592a,0x9e0be8d748fc415d6aa3474f1a3a9d1a3af18ece3bcc76e38747431d728e8e9e3b71db94752ee929b0cd52bfc7d6d8e638d5030eaf86973069695f4af96f4bab,0x968c28c1ff362b14afa9ce8d7ca5b99191cfe8f7363285c74a5fd2561a0bdaa9f111e0be8d78a4f7605757ba3662807b10cf92b5d0ca80797f49586903fc322,0x11cc7330394d45ad101b012d246175779b158a579f8e63630bda2df7837efbda8e256194715ed16fbda83796d7be92f0552da0dd47da3673b19764aa723a45a80,0x7b480734b7882bad54b34b430b0cb6a696a2848b96d4d2e023ed66fa3e34b7c8fb51beaf8b5a202018b5785ae778639b179b179a5005a4874872bd2e70100398,0x1efa3d4d6d45328d471469e2b6414bc1548bf152db0af94d769724d6fc94a7126d8dc86cc1fc905a1a0c20ed329e3da96e41557604802ca5fd14a51781e3c3a17,0x136c6f898d983fb717f86b7dbe4adcadc0cf899e3c19e8a9f5e97dbeaf5e27b097fbff2635ebc4f6f3e96e0325bd186bd46957cac30ca0e17b440de5b5328d47,0x1d96e56e50092b2b70422438ce34072e5b366c49ee5354a13c3fda1865321c51c5285284f15635a8a65321c51a5285284f1e297769dee23354aff5f1776931709,0x7f5ffeff804fa6c7cd963c3cdefcf0f3f5ffe3c3c8a22837bcfa013efe830fedcb7edff4e37b9bde49f87ff4fa3ff8f3f1e170013fd171d9c8a45a2e5965dd4b,0x421e3e107f7bf0bfa6fed15a7dbecf8a22857375700024ff8ffd35f67e9e4ffcdebf6ff87ff0ffe573f683ff4d9eccdfdbb719dcb1bde71b363f3e8fef7e3f24,0x962c15f735f7bcd11bedf6da5737573757380ae04dc2bee6bef79a237dbedb458b15b81c009a15c5734057dddc42fe9bfb7ad3edf67df8fcdfd37f04009afb1f,0x1009f4d8f9b2c7879bdf9e1e7ebffc7879144506f79f4027dfd069fdb96fdbfe9c6f737bc93f0ffe9f47ff1e7e3c0afb9e711bef77742bee6bef79a237dbef7dd,0x10a05e2f178bc5f144501405014000502f3ff0bff0bc5e2fd408bff37afdbfe1ffc3ff828fc141ffa6cf866feddb90ee58def38d9b1f9f47f7bf1f927ebffd45f,0x96f05be19f0c15e18773732f8c1165bfcb2eaa1162f178beef22f17fe17fedc5e2f178bc5f7e3e2ffc2ffc10005e2f1f082f1f083fb8502f17fe17fe])) (by decide +kernel)))))
  have e7:303 = n41d7.length:=by decide +kernel
  have f8:=S n41cfg (nx:=n41x7) q7 e7 rfl
  have q8:L n41T 8 n41d8:=(A (f8 n41d8_0 (G 884 n41g (Y n41j 491 1024 [0x13f77657b0ee560810ada314c534055837bcd0ab13a74d0ab1242b4d58b8cad356340558b8c2ac1f3d69626ac08c46232b56a25210295ab55a1d05583c475a58,0xfacf9ee33e79c7cef913e79e79e79e79ea13573cf3fee79cd9f3d444f9e77ac9eb13560f0a3159626ac15b72b042b08d616341f8a68c5372b04c50ac7e2e2358,0x1979797973c71e36cd35679e9797d51bcf738d3d2acf3cf3eea47b966d7acf9f77d658b492d2487bd64f9f74b3dc4b492d249ebd1a3d7388e7ffc9279d12e39e7,0x33cf3cf3cf769ab9e79ff73cf3cf3cf39e3c78f4f3ec2c4478fc5cf15ce3e1f246173247cda02a70f9db42b6d0afff243c70ad12e33c70ae9c3c57719e2b9a2b,0xe2867d367a5e5e41b1a7ceda9e748cfdd2cdafd9e72c5b45a2467cf3be24f2c592348ed12348ff7468fd3e76d4eda9e487cf719f3be07f679e2adc67ce239e7,0x4b1bde71b3678f5c63a4815c6149071e3db9e7fbf7b8ffde7815c611e1e6c37b8e00e67b0845a351a9c6f737bc902e692737fbc23c97979120d8d97973638d8d,0x10a4838f1e3c7ae30a14d0b45696160fd98a6e4478f158ae6ac1ef8915b7a0a35cdcd8a05a14660a365e5e5e5e68e9a371523a3d2f2e3a1a2b9af699a16ebdc77,0x3b958262856dc2ac4d58de688d6161b458b1582042b68c5314d136b4b13560f9d616046231195ab58b10814ad5aad040a1561ef21429a3ead2c2c1f718e9a14d,0x3cdccc5f08f25e5e44836365e5cd8e36371733e9b3d2f2f206966c685589e711ac6eee95a6ac4d58dcac5658582b6e56dcadb85589ab1bcd11ac2c36b14df14,0xe306943d2f2e106973468ae6bea6685bafb1dcb1bde71b3678f5c63a4815c6149071e3db9e317f7b8d8be7815c611e1e6c37b8e00e67d0845a351a9c6f7371a,0x140f8f8803413841b8e832419203c2f6a9f72a7f8f94a198e7878e638f1e3c7b11e1e3114ad9b111e0d3fdfea7e0bc37a1f55aad64b2489d0d97979797e63b98d,0xdb969727b860f87c489aa51b95a94a7c506a19a9d153ad55e66d56d389c6a05c2faecb66cd8135c170a177a3a0505c741cd04e100e8324192091ae0b9bd705c7,0x1781d252cbbe961069734696fd9bea8b7a13f842e6e6be961c1a58b834bbeb5856010b9b9abf37d10097c5a94142a94ac30c14ac300a154a0bed8601428e94a9f,0x1dd97ee1e5fd25fd2d50ccf731a38f1e3c7a5fd14ad9b0e00e69b1c0835fef0fd1787e484f6ad56b259241906bc1b958db5fead7de30536bc0639e398eb6c8a10,0xa9d86a557d14d4e8adca8048e657fc8fa1ac680c8fb0950a256a07a856cf5fd30317a80638108f019db189dd8145edb6b86bb5c26dd3b6303d8d7dfcfadc3b6e,0x2a54b065536a94a5283b55b94a5085294a0a16022a50cf0c0a6a19e14a053229d2003b6d8601428e94a7aff181cbdc308108fb6d226a946e56a529deea54e9ca,0x14a751ecbb9a1c0e01a13c93f7f8eeda4a57afd4d35a95a142e18618601428f051db6c300a147400d04983080361841676db114a52a2036a9453745295516a94a,0x23d0250626252868338882da3a34236cb846c2341267e0e347b2a11b7819a0f3bb38ce6cbbcc9e1475ecb6ab653e8f65e769ce1e3b6ca585b2c2dd9a0f2ef7a3,0x23c1475c7d71f27c6fa128c3e4f8838d18f089093128c7d6b44287ab2b5d6f89eb6857ef0d9834c387654eebb5c3ec77bed491a3dbb57fda101eb870011f5f7,0x1a3858d1b92d39c247684ca69dd72b526403c2be11355f3874a6463ad362e78557599257e2f8b47afc2a68d63b4a653a788ee90110d4e9a1829a1023d1ed7865,0x23e834c425c96857c327697f42f26d7b5846c13b111e1c406b038108eb370fbb70fabfbca34ce70a13f9ef807bc357f63c2068c7a37255cf598f599f28d328f7,0x12be193b27475e1f6b86bb5c46de3b76afc3b708f3e101edbb2fdd2b0ed50c4c48488e650082cac1d60fa130d7db22fd2fd0fb432424c4c31f5ad0a53d4ffc5cf,0x19d26699bcfcfb92d39edb62e7ed9799257b6260067c7c42994e7d68789b65f3c2647bc328fb42247d07630e1eb686f86f8648fb6afedd750a74ddd96222e4b4,0x68c7da7ae14a05343262ea55b74746e4c0afd92854e94a54ea3b466a19a9d14e8ab6d5abfbbc99cef0fe6e4abe7abfbdb62be7a9f3a3132332f403f629aa668,0x1a3b54a0a161536d1daa52b029e186183a6db6db1a5b8ba9b5469a8f65890d1cd9d2adbd7e8f5f52945329e2626bea5050b46a50cf0c3052867852814c8a7474,0x4f7fa97d0b15da3a35dd968efdf11900abe757ce0c33e3c1a4787cbd86fdfb9658b6cb47bd1cbfa043e2cef7a3a39d47121dc88f6045ad0392d36b55a08689ad,0xf3fb779f6f7c300b3e139bcf17e7d6c37d96233be185e7dbfb779379f58fe7d6e7d677be1d69d3b0eb07cfad806f1de730de30f9f58fc14b5a7d09e1265fbf17,0x798e7fd58f1e97f451789b361c01cd3638106db8b970790b48d56ab592c92fe8eed5294a223ca52653c7d6e75a11c287add6a539e1d6eb73c30ad08f9f59e3bc,0x15db54a9d05322619e1860a50cf0a5029914e8e9b4f5c2940a68649fb54ab6e8e8f7c30db6529ddaa52adb5294a53a2956da9fe35fe365fd2172f0f0333dcc68e,0xa5d3b7a76cfe7a71c1b52b54a0a14750a952867861829433c2940a6453a3a6d3d70a5029a19317b54aa35d890c3479e057ec942a74a529dd1a8a6a29ab11588a,0x33ece339d37b1a157993c287a92b5d693ff4c3bfbf0e542afd30e7caeaef5ec816c866dcdefd316cff7d2e97734381c0340b4ee67631a97e4cfa67831b17f8ce,0xc74631317194cc7a63230575ef5da77bd750d7df4af75e3f2f77d7ded7ded7a3cc7675e3c3001d73cb6bd4d36975f4ba5e2374de9fef199d2abababf4f88d049,0x74bbebe975d5b7ad5f90de69def7b7b5379eef0f5de9069deef6d5f90de0a3a93fbbd8cce974ba57bbd2121bcd5f90bdb4ef7207bd7baf1f1d7dd1f6de9090de,0x3ce402f83be0ef89a775cad49b99e9aaf9bd92b3f6a7944bad33aecae327ae57e2bd53d58ed198cc353d3464136c8460236a69f7a6d7bdebdef7bddedec7255b,0x35e1aecc8e6462b24f3241810ac3cba042b1355a53488566afed18d339facfe6f701eb86afec78e4e95f1f1f077c7bceae7accf5ce8c699a57ba590ce95ef3b4,0x11f7d9974164964525c3ec6864c23ee0b3b3c03efb35469ae8f924972c934ac3cb87d8c4c5e65a32591f7059d9e01f6af1951634d516282c4f7ac928acc0b302c,0x14dba4a9e203dc3cad5c33193f4fb6e7ed9f9f19d5db57cc353ee7e8db51516a6104cb15162e951752012e59271585c3efb3c0d354c18097059e0b3c166d35454,0x55fb354adf5b771198cdd14aa8b5421516eafed48d339fe9fcdc957cf57f63cfeedc3b92ae7accfd9d48d3379f9f725a73914ee1f70fb8f9f75d73edae67d5f3,0xd3836d1f5013b6f436911ec4dd516d43c2952091994e4aaa3b239a295ba353291c24723c8c474a2b55a08696a95baddcf7a72b97a1e01a61e5021cfb2f55834d,0x4c8ab6dedaf54a514ca789771b6f436c844665392aa8f0a515aad0434b54add6d43d8dcd43d0c220601f39e09873ed8d14aa88d8cb67093c8f241d941803f68d,0x3a5cb123a5964ee4478b5e46f032910b19214b660735a11be5af6d529edaa50cf00f987cca7255419ef4fdbb51f97a3ec696cfbde9d43d7b2c99288e981355eb,0xaee974abbd35782f9e5f877e1bd7affb871898c0bf8efe1bfe95fcf20bf0619f7af5ef4dee964c2ff207cfc61a6c69e0fb5b0d3861958daffa80aa2d8b0daef7,0x17c19e1814d433c2940a640ed529d34bb6d8601428e94a9fb5ee974af70c24e23edb294a776a94ab6d4a5294e8abc4daa5296b4787849905f3d5169b5d73f219,0x1340845f9f8d287d2f95da3a35dd968c8bf309003198e2d33e3cbc47980bda48be10f8b6cbbd1cbfa04be2cef75da39d47311dc88f6025ad161dcba3b553a0a64,0x2fe83240ae17b553a0a64a35295861814d4ac300a154ac4db6c300a14753ea55b74747be186db19152b52834a54ea35283b5453562283b552b53bb54a50afa9,0x1e6af8bf8499843e2e633939c4e22e2fe170bebb2d9b05bc7d00d3c1a807f8904d8503fa0223cd6826939209bc841791ae0b9bd705f7403a05757401a09c20b8,0xc81a59b1a5c6b0e21065e26726173733f84ebcb990e4c762f2fe596fe1162de34b3c1a5f1053690b26d614dc7265f3734d05fc22c3834b1706965c15f55c2e6,0x22de34566cf3c1b317dc56bfe6b22b579b8e4c31d7e15f8e0c27f9a8bfa673792cf06962de34b97885c5329c9cd05931de6ab4605ac13f8535109fcb2cb6b08b,0x42f9357419207f0bcbfa4bfa4cc726d793c9b58b79e3c1a38f1e3c7a5fd1fe312d66b05dfdac700731e4705be390690b8829ac985936b0b9b99ac14d05fe44c,0x773ebf5dcddab58f771389c46455c2e17d764965b3ddfae0bced705c3104e050248270827081aa09d905cfd048d705cdeb82f3fb85e912385dac81d86179f538,0x297bbf73257dcf77e47f90b7aed70b618fe99c486247f3ae371ace1ddeeef9c6c3fc62777178145edc4edbe517707b808fb88affb98c0f72fcd7dfee076d957,0x191941c729fc981b27792b9fce655c4bf2329a3794fe53a1c9de4c0d93ba9cd653591f9fc848da4adcd2534ada4ed2419929a483483c8fddd4e6b20d2505757,0x4b4d64c23fba9a1c0e01a0af3a93f97f42ed8b8b223cae187935b5fd7eaebe41b37204bf21dcd1b76c0ced819da46d2574a332aeae92ba4ae93bca68de425f,0x19d49fa7579793a8bb22bfee077f7e1db655f703101ababb56bbb5dc30d27621dababa55ef9a8d0abe4af355ef48b6b495d29d4c816ebdfb9bde685bddf933d9,0x1caccdeb8bfb9683cef3ece043e97f4dcb4ac345911ebf08fb0b421b7273370aeaeafb90863fdc6b3a93f5716cb0b7bbfc67c3b9f9fceb8dcdcd0e0700d057,0x77fd7be9ed5bdfb713631f7f9bbd6f5be6ef72d429998cc669b34318f61efba087c10f9be2d9bddbd6f205be2fc1e68ecc959b7e2fb7ae01a1c034127e4a53d1,0xbe0ef9be3eb63bb4f7ebdfdf06327bdf840ecadefbbd6f5b76f8f9b5085f15bdfdf56f7f7ea7beadbbdf56f5bdf56df03df0df07dfa34ab7beadab7be25727b,0xe37b510a10e368b269af641995127210a0d72071b2a20e5341cad93461d9bb59a0e4eee1ddc65bfbfbfbe0c64f7bfebdf4f7bfb6fa7bdfdf4f7bf1c956df07,0x2d684370d6e2e1af21b44d5a6bcd71bdae37b56ad5ab5c9a6bd9721b459422720cca7337195c35cb1bf26ba25e5ed1064005ff3499a28866cd9459b8ddab5c6f,0x6883f5d86f5d96ba427727c65be4187b1def9077f9079080f20cb6417b332efd93889ec4572ba4e5f5cb499199e5a4ca693920ca7648133d9a25e5ed12f355e,0x1df20e7d5fec761ec101e41d4f2d891fecd94614cf20b9498fe434ed8dc87e5ccaf6391f911eeeb2fae5b26f21203f41429d45666c868e8fd42fb364d6a2cb66c,0x17c65471d93a167b1e8921025d1a685d10a23371d4827c741b20042bf7ba4cd86f63381a18baf2933b71e94cc2e96c37aecb5d213bb22623ec9fdf628641bb,0x841fc86cd1b90fe0c763c2078c965c903af2b5592332223c3ec2df1aed72742e207113e763efb18ecf7b196fc39f5e4fb7d71c46bf6a3e3ae3eb8e171f7d1746,0xbe17062037ccaba35c92e0ac4211717558422e3cb8fb2cd5c4b8f5f646f5d96ba427727c50e72b36c7796fb196fc3c83119079074817c6a65b366cd8f8cb66c,0xfad7df0912ec9d2e477c1e95331635f79f3faff1ce5d6d3e6da58eeccc727321c996c9f37c7c0e6f94a9d8383e5c345c1a5c3ed6d7b0707170fddb1f2e1d5e9,0x3b6313a8abc0a2f22a75ab5db181a2df9afbf450df030df2d636a94545b90db451516d13679453d14fb9cda8514f453cfe8fe876b5f7faccb2012e7c7c7c7c7c,0xf3f59e19e19f3ce3e7bdc9f3e89e898ed650deb32be3e5086e1f1f1f3d728684ca2dc5326953b3e2c73ac67c046d804db3a296b8b8596e2982e47c7c0e6f94a9,0x15d5d31ccfe67cf3cfcd2af3c0f9f570c37c37c0f9e7f5e07eefaf72ce4a9f39e7913c28703f74b540777254f9faccbeb907cf39b9e79e7e783b0cfe73a23b9c3,0x13969d34e176c562bb2d3dc6030be5a310b15d5d5d31b9676c562bba5c9ca72d32576017602a66274e5d5d316aeae985d7661758a6174c67a313a72eae985d,0x1b75f54f972fe9bdb6a516447b6d9b976680802d3ec6030be5a316cbe576d5d5d3185f2d18a80982d1876c530c5e6ed8bcdd96a00b462432ba72ae98396663329,0x1b32cb66dd00c7541daa9330208c473021fafa835afa83e77e12fc207cef82b2f6bb4b2aca5b753599dd9ad7dccd5197cc90b9b54ff78b6d5814c663b88e8f834,0xeacaf127dba3ed387dbb5b5fcfb69f4fb132f9e753adc2efafaadb32f98eaa337994c67be0e3360941a0eada873661ecdba00e80f790a65f09bc2e553fbd9b7,0xcf3eafedd7b65f79ab787eaedbb7957beafed1997edb6db4cd13a95daa8ccbf767e7f7bcb4bcdb6da66acffb])) (by decide +kernel)) (f8 n41d8_1 (G 884 n41g (Y n41j 491 1024 [0x12e72ea2d2e35c417373080458613fcb1012f8b1d2e102cbbe973238be1a5ce5d45f635c417373080458706962e0d2f704d6171041c1c5ddb1c5d704402bebfcb,0x24478428398d1c69c72b22156a42b77cd042b8cd6642e6e65009d88501d2e102efa5885f4b0e0d2c5c1a5ee09ac2e2083838bbb638bae088162032cb991c5f0d,0xce3ee2e2723e3abe7bab123edb4bfa4bfa52a799d6e7999c18f34c6911111117334e387068e43242ac4853a90b99d5aad2fe9579810c066c335b1ac0ecad0f33,0x19c7dc5c5bde3e3abbcdd591b76d8bb8a30dfa012292eddbb77ec61ac97ddc3ee1eb132fe85b5977135911eab4ee2e0c407bb76d326078c7cffbf8cf7e8daff,0x19b8e4d17bab5b94728d771957acc9f977167bff4024925dbb76e97f42dacbb89ac88f55a771706203ddbbf73de159370f5910afbba64ccf79f3fefe37ec8f64,0x4b0c21f16ef72f133932f9b99fc22e5fd0bb62e2d9bec03c7a4b2ae1e41abe4af6033784ae135848baba559966f0559bd2fb012fb0015e27f0e0e78b76b6b6b,0x42e852a337623c545f4bd4da70725e900215f5a91efa2e0d2c3834bbe9752e72612b8ef355a4c2fe2020cbaf884fe5965b584fe117206966c6971ac3c84ecb7f,0x4697346962027f96f0be2dd65a8b8d61042e6e6be972fe85d4847a8ced931dae9623994f1e000e042b0710b3b5269583ac1f47a182beee0ac9b56a4204f434d,0x7887e21f6adc8498de31f5ad0a5dc7e253fdd37beb6b894e9bb93c9b9381c02beb723df45c1a58723964aa096d63bcd56101065d7e6c84a1165d90bcf1afa584,0x1ab4eedc3ee1ec53ba44c8ef9939b3ff7f732774749cb4fcfcfcf960ef2feaefeac3bc3e7ddb846eed3a4bfa0fb3e0fb35994f1e0f2ed49c560eb07d1de3057d,0x19fdfcada795b18d5a7740a679f57f699193f97c77eafe9fabb6ede55ef33567fdcc9d30fbb2fdd1e7f76e1cb6e1eaed07f2b7933f678efd5db767e7f7bcb4bc,0x53bb915aa28635c6068b7e6befd143100c3101f6da79f57f69b767db51dfab6413f56d377cad5ef31f033c77eaa64dbb3f3fbf95b4f2b1dfab6393f5536edd9f,0x32271a78e3738d3c74fbb38ede71cec33c71e3912fcf1c18ea70f0c70738ec07621a9cc8429cc430e1e8745b25f65fd2561ad819b911e2f6c62751578145e45,0x2bc9ddc8ad51431a877f7e1880618808109f5bb290a252290a2521f81ffb1f3c78f1e52144a43f03cb161c003a78d1d926379e2f80e9c76e3b71c3a3b783a9c,0x6aef37560764eaf2f2744115aa286350efefc3b14ee45db136b8322821a9c10100c10a7010d508b579d84357f7503d40f3a2ee1819bde3e3abbc10abcec9d5e,0x3629dc8a1880f76edb57f73a2db759b6d73ba3f418e47c757cf7562479f1e1dae8237089f722867c1bf43377efc1ab03b6ed5fdce8a3da647b48ee1819bde3e3,0x5fdada25e5ed10640c709219bb56ad675c6e5c35b86ac558ab57fad0b59143110dfa8ab636edc19bbf510c8bb5b06b13b6e4eaf2f2744115aa286350efefc3,0x16bb8d6e026b052fe9bc0e7103ba67a8933d8ffb911e2dac9d5e5e4ea2ec8b4c1b8dc576fa3cbf0efc30e6833397f10fe1bfd166e1fdac78df4d437f11b9715a1,0x6d735b11f61d1a2304311d2d323da4471389c248e100c76191eb63b274145e3c5ec62763de8bb22d326e3715e3de797e1df861cd0427f10106ff93f9e47bdab5,0x3b552766a65bf0e7ddaed3e346d8c3880fb5b07bebbeac97d97f4101c42561ad9851dc7007359365e1d3bb54e766a38e0cb7e1cfbb5dada8a23e82b1843b4207,0x2e82020204075e1d3a3ecf83ecd4cb7e1cfbb5dadae07d04e3066c1838656e47db57f7b8e18ac474dc70c3d588da0cdee2e1c9c0e015f5b91f60517b6c62747,0x1db76f2af7993eaa332f464f88080fb8f563de4ca7272a36a855d936ecfcfef7969795c1101c4071099ab3fee64ee8e93969f9f9f9f2c1de5fd5dfd587787cfda,0x10f75d1ae4ec6c5ac6d533261b3e71f3c899651ab2b4d6baf768f5fa39d473a8cb061eefeaefeac30f7651b2487b01ec5a26d027cf3cfabfb4665e546d5a70fd5,0x720fea1e5be915e7647cffb9f57c56d5946ace3f543dd5ee87b0f7bcc9f565129b6136ed1a68f628f70f7681ee64e9eca264e9934f47bd1d1cea39d47b87bb4,0x3a4ca7113cacccbbf286ce48ae5a8b516a2cb499199e5a4fae5f5cbebf59991b3e71133f29132cccbbcfcad820db91e8aef907f51196fa40f2bf333bfc83d23b,0x67bf3c3e7641fd9c33c7d073cfcf02ef22644cbbc89e9089e935169351692cccbbf493889e90ccf48667a4d269349a4fa913227f5fafd7ebf5d9f5d2693ebf5,0x10aa993369b4447933ad365ea199fccf9e79f9b90ffdcf855e0e4721f3cffb81fba59c969ce79e24cf9f9e1761e7b96725a73fd32fe9f3cf3cf3b6a76d4e1f3,0x3631dc1cfb765fb94f0fc18e697c6cbfa4fcf853e3ed2f9ebb08d1d57cd57563c7a5fd077e8977511f27c6e380399f131cd2f8d9cb9f0a35cdcd7db60cbfa055,0xa07e85b0608f2a95bb7d3b99d8de46f03bee680130af0eeaecee1f70fbb74c086cffd9a239132c1821ef2daa0d6edf7d3a7233aef3bef83e77e12fc207cd36e,0x215391c0c01affa8b5e2a209853e99e0e3242027cc2e6e638402be88085af13a9d0e8d29a2f2db789b5e5b0631fecde6531998cc6941a0eada8f3bb70fb9007,0xfa41354130c03d4e0d1c78f1e3d2fe988e993e04088f4c08d9f503457226540d1588b4414bea88271a9f8d4540f809861225fd40ebf09d875038561cf821010,0xc6941334cc31f3afee830912feab23afc2761dd04746834cd20c2a9bafba9db8e149c721c214b88b9fbaf09d7f7556ab2661267754ced9299cde5fc297f497,0x85721b689e2b97f497f4a6cbafee9d7bafee8a4cf1db1a38f1e3c7a5fd1294ca6699a499a5925dd111e9811b3ced8d15c8985263457149b62831397875dea65c,0x27a6046cf7cc8d15c89865034f7f8554cf0ecf75c6acd66782c1857e3afc20c7558420e5b0c2b98dca427c8c70ca068ac2aa65f2615d9acd661f55aad6210a5b,0xd586f67fdfae72636ac3a7675bdd2e95e8f5b41eb5e97c1df077cab0bdd8f63a8d8ed12f47ca200288dbf15b46507af72348888888888a236d34b67ec96f722,0x1573fb6cab88577690696ed67cffb9f57c5cbc98dabebfda332f7a3d47abd993eaa332f46695f1f077a3d58e3d666acffb993ba3a4fda747c7bbbd0c7adfbdbf,0x2ae964d5d5d26b495d26b9891e979e94c054f4ad8a8da91fc41a4ff93574b76b0d2bf093bf4836b579c902b392f4be08c0af143c6fc3c47f936b6b0930936b57,0x7d378b0e22770dadb1ff7223c59e3b7b56ad771adc045bf84fe0aa5e9782a97b5a5ed7936bc9b5c118156b9c97b5849b5849b5b5b5b5b5a497a4ae94a855d5d2,0x2190f9bf48635dcb87fb86ad4ca9956b5f17f6b35b76a1bfbb7f10ffa23c5e3c5e76fd13b7864c06ff2194e1b8dcdcb876f3c32ad4cab57f9a884d609ff27f97,0xb532ad4cab56ad5ab57f5e5e7f6b359adc3fb59ab56b3599a23d78f5e99a23c32d8acdb7f13c3036aaf70d6dda86d6fccadf9950dabfcd45ff4478bcbcedfa2,0x2388c47307ed2948cda8123edbcfb9dfed3e29a82680be3304c474b2fcf2702365f4031edb5b847103edda46689797b44bcd579ad3a6e1adc5c3576fd1353c5e,0x3b2ca3edbcfb9dfed3e29a82680ba3304d957511cc8d3d1c0c991900c75f91f6d919dad840f3a9d0e8d29e23ba3a5e18ef26e0a40402bc28f88a74db62be7acc,0x28cdb2fd9b111eed3c0764bee88e495c3457b2f930ae7c7d56ab1e2bbedf769d4e8746988e97863bc9b8290100af0bb295b52076db0db098388c47307ed2948c,0x1d7edb2dbaee8d351d1ef3a8e751d1ee8063b04ed6f197f497f44665f787af068e3c78f1e9811b460d15c89838d0dffb3c083f2fbecfec3e9f057e3afa18e97f4,0x1cef09baa56e84de68534dd777529775f567798e74de65319df840f9df840d01c8801ef04a0d07954aa7c7ed5026803dabe8df276a48d1ed47ba00e81382e7784,0x840f9bdc07ae0941a623a76b77b4f8f477c7c1df1ea00e81eb0a980137880aa7f7b30bd9db1d46c739ee95ee97123a57a80637cd9f2753a9810d9f3a688e44c,0x14bd9bc15e2884e1078842bbb4834b76b48ff133936b6b728e51ad5d5cfee32af3a9d4c082311cc7a7ebea0d3ddc2bddd4a7b6a9300c7eb9bcca633bf7a1f3bf,0x5ad2f6bc9b5e4dae6e2ff9366f055aec04bdadca35b946bbf7281a57e906d6d6d6d6d6925e92ba52d15757495c3495d20d2573f5757495dad25749ac15b012f,0x5ab5837f6b356b359ab56b35d14e5e5e6fad10644470a219bb50dfddbf887f6b3ae1fee1ab562ac55ab59ac0aa5e9782b3123d2f3d2980a9e95b2e1b523f892f,0x18d689797b4533447af1ebd33447865b2e9b70b27862f355e6ab2dc35b8b86b395ee1beb44d672f3562ad58ab5bf62a1b5bf62a1b56ad5ab57f5e5e7f6b3583,0x3cd567f2f0423977f92e3459658f8b3634b9034ba30a68d2c20d5f16f0ff2dd845a8b4c2b5942b316ec7cbaba1598779aadcd567f2f0323977e92cb2e3459766,0x86fe31e0e0c71e1e6f53dc7000e9b1a3a40d1d1191db961db8e9cef777b8e1d1d0230e3c08d8d2e40d2e8c29a34b08357c5bfde27e34b285665d5d0acc3bcd56,0xbbb54a9fb6ecd66df0c36d94851293fc61c6cf3634f1d213b2069e3b9cc2798edd52144a4a80ee59def3aa66dd8f9e3cec70639d8e0c71e3ca428949b9e011b7,0xab136db0c02851d59c6d52965b67d4ab6d9ed9edc9815fb6206953a5294a0a16cd6a952bb35aa561860535283b54ac300a143b54ac4c452b6db0c02851d4ad4a,0x42876a9588a5626db618050a3a116a952ba8b54a2f53d9c3c97ae7815fb6206953a5294a0a1445a22d52834a67b5295861814d4a0ed29a95860142876a9588a,0x850d4a74529d1d2933b6d8601428ea56a508b54abacda389f0e20471861619db6c40d2a74a5294142d4c6da94daa53bb75fa7cdaa561860535283b4a6a561805,0x8e0c75e73eb3c7cfedde7dbdc7000ecd1a3b098de678ee63badceec3cc737a1db8e1d1dfb63af2d0d2a74a5294142acb6a95afa9438b70c3029a941daa561805,0x19ae4eb75b7c3acf1b90b16c30bcfb7f6ef398e367f31bcc7489bcc6a90a25273eb290a252554701dcc7393acf1d29cc7f98e0c7731c18e3c78f1e52144a40f0,0x46db1a7fbc4fbc5987d56ab592c9d63f9f5a6f5bad875ab423e67f3c3adcf7a530c0378fac1f3eb3c7cf0c2b4230f9f58378f7c3acf1b93edeff6f7c300b3e13,0x8e81382e77845d52ed1aece9c8063b08ed71178372b1af120c8365fd2d54bfa5b665294333dcc68ee639e1e031c78f1e3d2fe81daf0f188a56cd8700734d8e04,0x1ef4d336d3ef46fbd2277a44b34c4a7153769373b1426fffff444469f7aef4d3b4c869382e77845d52ee7798e74de6531998cc6941a0f2c1560076a088f7d940,0x6a126f1626d11111110da2221bef4d3])) (by decide +kernel)))
  have e8:118 = n41d8.length:=by decide +kernel
  have f9:=S n41cfg (nx:=n41x8) q8 e8 rfl
  have q9:L n41T 9 n41d9:=(f9 n41d9 (G 884 n41g (Y n41j 491 1024 [0x7fe886e2ab4e2ab4cdb4e2a9b8aa89157fef697acbe05ee26e73de4dffe8be89ff69c558aad3bd4ddea6cd9b366ef5ffa21b980a25ea886ef537154dfffffff,0x2fd980cd1a018dfe3b3fe644d3769b9b22de7b814da7577009a39d6cbe6513039808bbb5df3afab5139bbb64e2388b440efc9b53264cf6136f893689ff44ff9b,0x11e4630697dcdb239838bf26d9d4e87468fe94d6c0c6d4c5f463810cde615f29857c666331a50683bf455001d9fc23d1a00e80f590a5f41130554d029b5326a3,0x14db412540710803a034c2e60044cfd1541853696083081d2a018e0b220710388ffc8cc09a6edbd4db4e6c8b542d77a57d4db29183cbbb5df344b5139bbb4426,0x1870c8906cd9b37224269d3a74b067269c759c75a9d7d2a2445455392cce10ae215e74e77539d4e874690514d6c226d4d9806369cde6531998cc6941a280e22d,0x136ecdbb3abb3abb223487738dbb544ed513ba9d4d5cd9b90af041579f770d13aab9d6a6a895ddc89c6cd911a44fbf661d33eeceaee71d5dd4d512a2770d95757,0x61a2753a9d6a73ea7d3b505087c88ffc82afc8366ef536d337224269f7d4be865931114d3e2142a6893e9127d3ba9d4e43310185cc2864831099d0c1906cdc8,0x5f1d72114ceb924a675c8366e41b766ddc3c4eaecea757655f90eda66ddcfa773e9dd4ea620d9b50824a8283b10ed41dd4d41dc8699b3655f913efe188ccfbb,0xeec3c4eaf875dddda3b98f619e98daafe94c99d675dceb1393aeeeed1dc485f1f2253ff90eb367dea6dd720fa99e754dbffdda676eb44444d56ecf928a610788,0x5f632d18c8a68acbbc9c2e61532998c0bbc9bb0e225db44bb6ec38222d2a0a13cfabfbf17c5f1536eecfa636ac4c4fd57757bacc6a9b31b7993eac14533e26,0x10e5db0e5db0e08505082ca82828282828071a62e0b85ef0e4585fe31998b8e4e1b3189c9872edddb0e0850508b488ffc82f7870d8b97a9b698b920389a2f2fb9,0x321d66cfbd4dbae41e99d6ef775cfeeecfffbb4d56eb44444d56ecf904a6107881075f3da64c1c1705c0e0705c17039121c9c687265ef0e071a61c0e5db0e5db,0x510d7bbc6088b4a8284f3eafef75b5546d58e09fab69bb92757bcc9f553086ecf886e216992731ed33d51a6260aa993264dbb3f3fbe49da649c5844042373ff,0x150c634c1405090d8c8dcbfe63f31d9b8870c7a6e3186bcd7e322d2a0a0a123186c14360a48c6268e4bf25f832d98f8a68e8bbb89d0c9950c785ddc3bc657d1af,0x1767bbab75a255bb3e3631a94c9841ea09b73acbe9326c60280a633180a0298c894dc4806e090d8cc634f198c35f8c35f8c35f8c35f8c10a0a0a0a10f9505050,0x6443fb75d588cd57bb12757bcc9f560c29b726dd9fddbeeb489398f719e48d31d699326914a6de7e7f7893b48938b8eedd1d99079b3cd9f20f4ceb77bbae7f7,0x1103ee3d58f7920f3679b3e41ea07bb1dd73e3bb3dd8eeb441dd9e2130f31a73c31b56003b26dd9f9fdef2d2f046c21d71511e5023bae79f57f69b767db5246d5,0x1934c985d9d5fea73ebfbb90f79366dfdf227e0332a99f7753a9ce3abb3ad4e7d9f5dc625ad1e99e7d5fda6464fe5f0c6d5699fabb6ede55efabfb107a61d436,0xffe43fbe4269f84cc2465e32b14d3e6dd9b771393abb3a9d5dce3a9d5fdf21dcae4dbb9f5dcfaed127da9a24fb53a9d4dfcd9b90ff0817f9f10ff0b9858887f,0x36bbe6531998cc6941a081df73688b64f3b2b688c8f66401d01f02179ec2264c99326814da9a4529acd0e9954d9900c7199da3f320d9b912245ea6df226cd9b,0x19fde75b2f1b67cb40c553e58ea75dd00c71a1da40322dbd4dbe6669bb7ff239ee6cea750292fab474691498a0bbb65e36bbb326526e7b31cb866f344e6eed44,0x19169b9a6ed9136753aa9db61774c9b74dbbbb533bdf18c63974cde689cddda896bbe65319b91df34a0d040efa9b445b3fb422553fb1d47dd007407c485c6304,0x1906cdc836ecdbb898bb974bbffffe47fddffddd4ea63e8d9b903e9a63e9a6eda63eaa7ff1f4ee4221b37ff911c1810cb86442ee74ae6a7ffffbb698fa1f4d3])) (by decide +kernel))
  have e9:15 = n41d9.length:=by decide +kernel
  have f10:=S n41cfg (nx:=n41x9) q9 e9 rfl
  have q10:L n41T 10 n41d10:=(f10 n41d10 (U 512 56 [0xf8047f011ce04021f90804066101984066101984016160584017ed05fd417ef0584416330584021eb0b05b3810f97b3eff408fbbec11080cc6610f882c17f3,0x80582c10080582c10]) (by decide +kernel))
  exact AF n41B q10 (by decide +kernel)
def U0:=0x109058811195588
theorem B0:baseOK U0 n41R [(0,2,3),(1,1,3),(2,19,23),(3,0,8),(4,0,16),(5,12,44)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n41R U0 11 :=
  Bq (show Ag true n41R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],false) from mkMap (m:=0xcb8743) n41B n41L (by decide +kernel))

def raw:Nat:=18372147122920663671
def wit:Circuit:=⟨[⟨.and,[1,0]⟩,⟨.and,[5,2]⟩,⟨.or,[3,2]⟩,⟨.and,[4,1]⟩,⟨.or,[9,7]⟩,⟨.or,[4,3]⟩,⟨.not,[11]⟩,⟨.or,[12,10]⟩,⟨.or,[13,0]⟩,⟨.and,[11,8]⟩,⟨.not,[6]⟩,⟨.or,[16,15]⟩,⟨.and,[17,14]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CI legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=U0) (V:=13) (p0:=0) (p1:=16) (p2:=17) (p3:=19)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_130311__k13

theorem PEqualNP.Outside.V_meta_130311__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18372147122920663671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18372147122920663671 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130311__k13.upper, PEqualNP.Outside.V_meta_130311__k13.lower⟩
