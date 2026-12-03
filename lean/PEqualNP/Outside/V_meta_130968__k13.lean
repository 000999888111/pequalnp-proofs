import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130968__k13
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
def AD {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,AD u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b=>b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ AD u bank a ∧
      AD u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive:∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two:∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:AD u bank a)
      (hb:AD u bank b),motive p bank h →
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
theorem AT {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AD u bank a):AD u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (AZ h))
  · exact Or.inl h
theorem Ba {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem Bc {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:AD u bank a) (hb:AD u bank b):AD u bank (combine op a b):=by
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
theorem AM {R u} {bank v} (w:Wire R) (h:AD u bank v):AD u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CK {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b) :
    ∃ q next,Reach u roots q next ∧ AD u next (combine op a b) ∧
      (∀ v,AD u bank v → AD u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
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
theorem Bb {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AD u bank a) (hb:AD u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AD u bank x ∧ AD u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AT hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AT hu ha,hb,cost_inv a,rfl⟩
theorem CD {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AD u bank a) (hb:AD u bank b) :
    ∃ q next,Reach u roots q next ∧ AD u next (comb d a b) ∧
      (∀ v,AD u bank v → AD u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bb hd ha hb
  rw [e,← cx,← cy]
  exact CK roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a:α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem BK {R u} {goal:Wire R} (nc:¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ AD u next goal ∧ q + mass ws ≤ p + s:=by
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
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AD u bank a) :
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
    (h:Reach u (roots.map observe) p bank) (hit:AD u bank (observe T)) :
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
  ∀ p bank,Reach u (roots.map observe) p bank → AD u bank (observe T) → L ≤ p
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
theorem AE {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def AF {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r=>a (rows r)
theorem Bi {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (AF rows) = kept k (AF rows a) (ws.map (AF rows)):=by cases k <;> rfl
theorem Au {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AF rows (comb d a b) = comb d (AF rows a) (AF rows b):=by unfold comb; split_ifs <;> rfl
theorem Br {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AF rows goal) s (ws.map (AF rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bi,Au] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AF rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AF rows)))
    (hl:∀ q bs,Reach u roots q bs → AD u bs (AF rows goal) → L ≤ q) :
    L + mass (ws.map (AF rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Br rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Ag (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,AD u (roots.map observe) (AF f (observe a))) ∧
    ¬Constant (AF f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AD u bank (AF f (observe (W T))) → s.2.1 ≤ p) ∧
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
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=AF f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,AD u bank (RF f v)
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
    (h:av u d P v = true):AD u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := AT hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AD u bank (RF f a)) (hb:AD u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AD u next (RF f (nb o a b)) ∧ ∀ v,AD u bank v → AD u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,Au]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bb (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AM _ (hP v hv),?_,fun v hv=>AM _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AD u bank (RF f (P.getD i 0)):=by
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
    AD u bank (RF f v):=by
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
      (∀ v ∈ l,AD u bank (RF f v)) ∧ acc + sumc d l = s0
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
    ((kidW rest a b z ka kb).map observe).map (AF f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (AF f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → AD u bank (AF f (observe (W T))) → c.2.1 ≤ p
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
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ AD u bank' (RF f (nb o a b)) ∧
        (∀ v,AD u bank v → AD u bank' v) ∧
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
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (AF f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb':∀ v ∈ kept kb (RF f b) (rest.map (RF f)),AD u bank' v:=by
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
theorem AC {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB:baseOK T R E = true) (ht:TabsP u R T t)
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
  have hs:∀ a ∈ rootsW R,AD true ((rootsW R').map observe) (AF f (observe a)):=by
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
      have av:AD true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e:AF f (observe (W (xN i))) = fun r=>bit r (W (xN j)) ^^ tbF c 0:=by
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
  have e:AF f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G):=by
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
      change AD true bank (inv (observe (W G))) at ha
      have hh:=AT rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem Bq {R T d k vs fl} (h:Ag true R T (d,k,vs,fl)) :
    LowN true R T k:=by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩:=h
  intro p bank hp ha
  have liftAvailable {src dst} (h:∀ a ∈ src,AD true dst (AF f a)) {a}
      (ha:AD true src a):AD true dst (AF f a):=by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi:=AT rfl (h (inv a) h1)
      change AD true dst (inv (inv (AF f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach:∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,AD true dst (AF f a):=by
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
      · have eq:AF f (combine op a b) = combine op (AF f a) (AF f b):=by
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
def Wd:PackedIx:=WX 357 18446744073709551616 32 [0x2a202a202a202a20222022202220222020202020202020200ff00ff0000000000ff002200ff002200ff000000ff000000fc00fc00fc00fc00fa00fa00fa00fa00f010f000f010f000f000f000f000f000eeeeee00eeeeee00ee00ee00ee00ee00ec00ec00ec00ec00cc00cc00cc00cc00b000b000b000b000ae00ae00ae00ae00aa00aa00aa00aa00a200a200a200a2003200320032003200300030003000300022002200220022000e000e000e000e0000ff000000ff000000eeee0000eeee0000eeee0000ee000000ee000000ee000000cccc0000cccc0000aaaa0000aaaa00000000fef0fef000000000f0f0f0f000000000eeeeeeee0000000000ee00ee,0x1111eeee1111eeee11111010111110101111000011ff000011110000111100001100ff001100ff00110011001100110010f010f010f010f010101010f0f0f0f01010101010f010f00f4c0f4c0f4c0f4c0f3c0f3c0f3c0f3c0f2e0f2e0f2e0f2e0f2a0f2a0f2a0f2a0f0f00000f0f00000f0e0f0e0f0e0f0e0f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f040f040f040f040f000f000f000f000eee0eee0eee0eee0e0e0e0e0e0e0e0e0e000e000e000e000ccc0ccc0ccc0ccc0cae0cae0cae0cae0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0808080808080808030c030c030c030c,0x3322332233223322332222223322222233203320332033203300330033003300330000003300000032fa32fa32fa32fa323232323232323230fc30fc30fc30fc30f030f030f030f030c030c030c030c030ba30ba30ba30ba30b030b030b030b0303230323032303230303030303030302f222f222f222f222e2e2e2e2e2e2e2e2a2a2a2a2a2a2a2a22f222f222f222f222ee22ee22ee22ee22aa22aa22aa22aa2222aaaa2222aaaa22223322222233222222222222222222220033002200330011ffeeee11ffeeee11ff11ff1100110011ff11ff0000000011ff10f011ff10f011ff00ff0000000011ff00ee11ff00ee11ff000011ff000011f110f011f110f0,0x66006600660066005f4c5f4c5f4c5f4c5f005f005f005f005d0c5d0c5d0c5d0c55ff00ee55ff00ee55f500f055f500f05566556655665566555500005555000055445544554455445504550455045504550055005500550054fc54fc54fc54fc5454545454545454544454445444544450505050505050504f444f444f444f444c4c4c4c4c4c4c4c44f444f444f444f444cc44cc44cc44cc44444444444444443f2a3f2a3f2a3f2a3f0c3f0c3f0c3f0c3c3c3c3c3c3c3c3c33ff00ff3300000033ff00ee33ff00ee33f300f033f300f033cc33cc33cc33cc33a233a233a233a23333303033333030333322223333222233330000333300003330333033303330,0xaaeeaaeeaaeeaaeeaaaaffaaaaaaffaaaaaaaaaaaaaaaaaaaaaa0000aaaa0000aa88aa88aa88aa88aa22aa22aa22aa22aa08aa08aa08aa08aa00ff00aa00ff00aa00bb00aa00bb00aa00aa00aa00aa00a8fca8fca8fca8fca8a8a8a8a8a8a8a8a888a888a888a888a222a222a222a222a0eca0eca0eca0eca0a2a0a2a0a2a0a2a0a0a0a0a0a0a0a08f888f888f888f888a8a8a8a8a8a8a8a88f888f888f888f888cc88cc88cc88cc88aa88aa88aa88aa8888cccc8888cccc888888888888888880808080808080807777000077770000777077707770777077447744774477447733550077335500753075307530753074747474747474747272727272727272,0xcc44cc44cc44cc44cc0ccc0ccc0ccc0ccc00ff00cc00ff00cc00cc00cc00cc00c8fac8fac8fac8fac8c8c8c8c8c8c8c8c0eac0eac0eac0eac0ccc0ccc0ccc0ccc0c8c0c8c0c8c0c8c0c4c0c4c0c4c0c4c0c0c0c0c0c0c0c0bcbcbcbcbcbcbcbcbbbbbababbbbbababbbbaaaabbbbaaaabbbb0000bbbb0000bbb0bbb0bbb0bbb0bbaabbaabbaabbaabbaaaaaabbaaaaaabbaa0000bbaa0000bb88bb88bb88bb88bb00aa00bb00aa00bababababababababa30ba30ba30ba30b3a0b3a0b3a0b3a0b0b0b0b0b0b0b0b0afaeafaeafaeafaeafaaafaaafaaafaaaeeeaeeeaeeeaeeeaeaeaeaeaeaeaeaeae0cae0cae0cae0caaffaaaaaaffaaaaaaff0000aaff0000,0xee0eee0eee0eee0eee00ff00ee00ff00ee00ee00fef0fef0ee00ee00eeeeeeeeee00ee00ee00ee00ee000000fef0f0f0ee000000ee000000ecececececececececa0eca0eca0eca0eaeaeaeaeaeaeaeaeac0eac0eac0eac0e0eee0eee0eee0eee0e0f0f0e0e0f0f0ddddccccddddccccdddd0000dddd0000ddd0ddd0ddd0ddd0ddccddccddccddccd5c0d5c0d5c0d5c0d0d0d0d0d0d0d0d0cfcecfcecfcecfcecfcccfcccfcccfcccfc0cfc0cfc0cfc0cf8acf8acf8acf8accff0000ccff0000ccfeccfeccfeccfeccfcccfcccfcccfccceecceecceecceeccccffccccccffcccccccccccccccccccccc0000cccc0000ccc0ccc0ccc0ccc0cc88cc88cc88cc88,0xf0f0f0f000000000f0d0f0d0f0d0f0d0f0c4f0c4f0c4f0c4f0c0f0c0f0c0f0c0f0a0f0a0f0a0f0a0f080f080f080f080f050f050f050f050f040f040f040f040f030f030f030f030f000f000f0f0f0f0f000f000f000f000eeffaaaaeeffaaaaeeff0000eeff0000eeeeffffee00ff00eeeeffff00000000eeeeffeeeeeeffeeeeeeffeeee00ff00eeeeeeeeeeeeeeeeeeeeeeeeee00ee00eeeeeeee0e0e0e0eeeeeeeee00000000eeeee0e0eeeee0e0eeeeaaaaeeeeaaaaeeee00eeeeee00eeeeee0000eeee0000eeee0000ee000000eee0eee0eee0eee0eee0eee0ee00ee00eecceecceecceecceeaaffaaeeaaffaaeeaaeeaaeeaaeeaaee22ee22ee22ee22,0xfe00fe00fef0fef0fe00fe00fe00fe00fcfcfcfcfcfcfcfcfcf4fcf4fcf4fcf4fcf0fcf0fcf0fcf0fcecfcecfcecfcecfcdcfcdcfcdcfcdcfcccfcccfcccfcccfca8fca8fca8fca8fc54fc54fc54fc54fc30fc30fc30fc30fc0cfc0cfc0cfc0cfafafafafafafafafac8fac8fac8fac8fa32fa32fa32fa32f8f8f8f8f8f8f8f8f888f888f888f888f500f500f500f500f4f4f4f4f4f4f4f4f444f444f444f444f3c0f3c0f3c0f3c0f3a2f3a2f3a2f3a2f2f2f2f2f2f2f2f2f222f222f222f222f1f1f0f0f1f1f0f0f1f10000f1f10000f0fcf0fcf0fcf0fcf0faf0faf0faf0faf0f0fefef0f0fef0f0f0fef0f0f0fef0f0f0f0f0f0f0f0f0f0f0f0f0f000f000,0xffaaaaaaffaaaaaaffa2ffa2ffa2ffa2ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff4cff4cff4cff4cff44ff44ff44ff44ff33ff00ff33ff00ff32ff32ff32ff32ff30ff30ff30ff30ff22ff22ff22ff22ff11ff00ff11ff00ff11ee00ff11ee00ff0eff0eff0eff0eff0cff0cff0cff0cff0aff0aff0aff0aff00ff00fff0fff0ff00ff00ff00ff00ff00ee00ff00ee00ff00aa00ff00aa00ff001100ff001100ff000000ff000000fefefefefefefefefefefefefef0fef0fef0fff0ee00ff00fef0fef0fef0fef0fef0fef0fe00fe00fef0fef0ee00ee00fef0fef000000000fef0f0f0ee000000feeefeeefeeefeeefeaefeaefeaefeaefe10fe10fef0fef0,0xffffffff00000000ffffff22ffffff22fffff0f0fffff0f0ffffeeeeffffeeeeffffeeeeffffee00ffffeeeeff00ee00ffffee00ffffee00ffffccccffffccccffffaaaaffffaaaaffff8888ffff8888ffff4444ffff4444ffff2222ffff2222ffff0e0effff0e0effff000effff000effff0000ffff0000fffcfffcfffcfffcfff4fff4fff4fff4fff0fff0fff0fff0fff0fff0ff00ff00fff0f0f0fff0f0f0ffeeffeeffeeffeeffeeffeeff00ff00ffeeeeeeffeeeeeeffecffecffecffecffccffccffccffccffccccccffccccccffc8ffc8ffc8ffc8ffc4ffc4ffc4ffc4ffc0ffc0ffc0ffc0ffaeffaeffaeffaeffaaffaaffaaffaaffaaeeaaffaaeeaa,0xffffffffff00ff00ffffffffff00ee00ffffffffee00ff00ffffffffee00ee00ffffffff11110000]
def n0T:=0x1a1a1a1a1a1a1a1a
def n0R:List Nat:=[0,1,2]
def n0E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem n0B:Bp n0T n0R n0E:=by decide +kernel
def n0Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok:AA n0R n0T n0Z :=
  zNil
def n0C:=(BC [])
def n0X:=cutIndex n0Z n0C
def n0t:Tabs:=((Index.flatten n0C).map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp:TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=AC n0B n0tp (AB _ _) (by decide +kernel)
def n0w:Code:=K 23 0x7c9868 512 455 [0x6b30d6aa73614aeb01b2d99dc9d]
def n0d1:=F Wd 357 (Y n0w 373 512 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 357 (Y n0w 373 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 357 ((U 512 56 [0x405869d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L:Lo n0R n0T 4:=by
  have f1:=S n0cfg (nx:=B []) (nl:=0) (Z n0T 0) rfl rfl
  have q1:L n0T 1 n0d1:=(f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n0d1.length:=by decide +kernel
  have f2:=S n0cfg (nx:=n0x1) q1 e1 rfl
  have q2:L n0T 2 n0d2:=(f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:4 = n0d2.length:=by decide +kernel
  have f3:=S n0cfg (nx:=n0x2) q2 e2 rfl
  have q3:L n0T 3 n0d3:=(f3 n0d3 (U 4 256 [0x27]) (by decide +kernel))
  exact AE n0B q3 (by decide +kernel)
def n1T:=0x2e2e2e2e2e2e2e2e
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 4 n1X:=AC n1B n1tp (AB _ _) (by decide +kernel)
def n1w:Code:=K 7 0x64 512 455 [0xbac05869d]
def n1d2:=F Wd 357 (Y n1w 373 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 3:=by
  have f2:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 1) rfl rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 []) (by decide +kernel))
  exact AE n1B q2 (by decide +kernel)
def n2T:=0x8e8e8e8e8e8e8e8e
def n2R:List Nat:=[0,1,2]
def n2E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  zNil
def n2C:=(BC [])
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 0 4 4 n2X:=AC n2B n2tp (AB _ _) (by decide +kernel)
def n2w:Code:=K 7 0x64 512 455 [0xbac05869d]
def n2d3:=F Wd 357 (Y n2w 373 512 [0x58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 4:=by
  have f3:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 2) rfl rfl
  have q3:L n2T 3 n2d3:=(f3 n2d3 (U 2 512 []) (by decide +kernel))
  exact AE n2B q3 (by decide +kernel)
def n3T:=0xaee0aee0aee0aee
def n3R:List Nat:=[0,1,2,3]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 8 8 n3X:=AC n3B n3tp (AB _ _) (by decide +kernel)
def n3w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n3d3:=F Wd 357 (Y n3w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f3:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 2) rfl rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 2 512 []) (by decide +kernel))
  exact AE n3B q3 (by decide +kernel)
def n4T:=0x1e1e1e1e1e1e1e1e
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 4 4 n4X:=AC n4B n4tp (AB _ _) (by decide +kernel)
def n4w:Code:=K 13 0x1b18 512 455 [0x406ea49b2b0d3aee]
def n4d1:=F Wd 357 ((U 512 56 [0x202ee]).take 2)
def n4x1:=(B n4d1)
def n4d2:=F Wd 357 (Y n4w 373 512 [0x70e23e5])
def n4x2:=(B n4d2)
def n4d3:=F Wd 357 ((U 512 56 [0x405869d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AE n4B q3 (by decide +kernel)
def n5T:=0x3ee03ee03ee03ee
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n5C:=(BC (JC 16 5 0x4714412312110))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 5 8 8 n5X:=AC n5B n5tp (AB _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n5d4:=F Wd 357 (Y n5w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 5:=by
  have f4:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 3) rfl rfl
  have q4:L n5T 4 n5d4:=(f4 n5d4 (U 8 170 [0x8d1000]) (by decide +kernel))
  exact AE n5B q4 (by decide +kernel)
def n6T:=0x606060606060606
def n6R:List Nat:=[0,1,2]
def n6E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  zNil
def n6C:=(BC [])
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 0 2 6 n6X:=AC n6B n6tp (AB _ _) (by decide +kernel)
def n6w:Code:=K 17 0x1d264 512 455 [0x10189892cb1d61a744575]
def n6d1:=F Wd 357 (Y n6w 373 512 [0x26e9c])
def n6x1:=(B n6d1)
def n6d2:=F Wd 357 (Y n6w 373 512 [0x27abf4])
def n6x2:=(B n6d2)
def n6d3:=F Wd 357 ((U 512 56 [0x405869d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 4:=by
  have f1:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 0) rfl rfl
  have q1:L n6T 1 n6d1:=(f1 n6d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n6d1.length:=by decide +kernel
  have f2:=S n6cfg (nx:=n6x1) q1 e1 rfl
  have q2:L n6T 2 n6d2:=(f2 n6d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n6d2.length:=by decide +kernel
  have f3:=S n6cfg (nx:=n6x2) q2 e2 rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AE n6B q3 (by decide +kernel)
def n7T:=0x25e025e025e025e
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xaa55,4,[1,2,0],false),(0xcc33,4,[0,2,1],false)]
def n7Z:List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n6B n6L (by decide +kernel)) (zNil)))))))
def n7C:=(BC (JC 64 7 0x2821460408600))
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 7 6 10 n7X:=AC n7B n7tp (AB _ _) (by decide +kernel)
def n7w:Code:=K 21 0x1ce498 512 455 [0x4053b75b344c336511475872f]
def n7d3:=F Wd 357 (Y n7w 373 512 [0x4cc67765])
def n7x3:=(B n7d3)
def n7d4:=F Wd 357 (Y n7w 373 512 [0x137695e9c9d31])
def n7x4:=(B n7d4)
def n7d5:=F Wd 357 (Y n7w 373 512 [0x9d3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 6:=by
  have f3:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 2) rfl rfl
  have q3:L n7T 3 n7d3:=(f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n7d3.length:=by decide +kernel
  have f4:=S n7cfg (nx:=n7x3) q3 e3 rfl
  have q4:L n7T 4 n7d4:=(f4 n7d4 (U 16 128 [0x755500828]) (by decide +kernel))
  have e4:3 = n7d4.length:=by decide +kernel
  have f5:=S n7cfg (nx:=n7x4) q4 e4 rfl
  have q5:L n7T 5 n7d5:=(f5 n7d5 (U 16 128 [0x33336600000900443327821100]) (by decide +kernel))
  exact AE n7B q5 (by decide +kernel)
def n8T:=0x2ee02ee02ee02ee
def n8R:List Nat:=[0,1,2,3]
def n8E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  zNil
def n8C:=(BC [])
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 0 7 9 n8X:=AC n8B n8tp (AB _ _) (by decide +kernel)
def n8w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n8d3:=F Wd 357 (Y n8w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 4:=by
  have f3:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 2) rfl rfl
  have q3:L n8T 3 n8d3:=(f3 n8d3 (U 2 512 []) (by decide +kernel))
  exact AE n8B q3 (by decide +kernel)
def n9T:=0x2e002e002e002e
def n9R:List Nat:=[0,1,2,3]
def n9E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 4 12 n9X:=AC n9B n9tp (AB _ _) (by decide +kernel)
def n9w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n9d3:=F Wd 357 (Y n9w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 4:=by
  have f3:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 2) rfl rfl
  have q3:L n9T 3 n9d3:=(f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact AE n9B q3 (by decide +kernel)
def n10T:=0x2ce02ce02ce02ce
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10z0:List SliceD:=[(0xaa55,4,[1,2,0],false)]
def n10Z:List SliceD:=n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  (show AA n10R n10T n10z0 from zCons (mkMap (m:=0x6426) n0B n0L (by decide +kernel)) (zNil))
def n10C:=(BC (JC 16 1 0x471))
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 1 6 10 n10X:=AC n10B n10tp (AB _ _) (by decide +kernel)
def n10w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n10d3:=F Wd 357 (Y n10w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n10B q3 (by decide +kernel)
def n11T:=0x25a025a025a025a
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n6B n6L (by decide +kernel)) (zNil))))))
def n11C:=(BC (JC 64 11 0x11c14626045251012105049418008))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 11 5 11 n11X:=AC n11B n11tp (AB _ _) (by decide +kernel)
def n11w:Code:=K 43 0x73e2646e4c8 512 455 [0x202c30c058e222bada6d167a7276cb4189bd52c8f3e8b0472f]
def n11h:Code:=K 23 0x7592e0 16 1024 [0xb2a976154830]
def n11d3:=F Wd 357 (Y n11w 373 512 [0xf652c76161bb6eecfd])
def n11x3:=(B n11d3)
def n11d4:=F Wd 357 (Y n11w 373 512 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n11x4:=(B n11d4)
def n11d5:=F Wd 357 (Y n11w 373 512 [0x9d9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 6:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 2 512 []) (by decide +kernel))
  have e3:4 = n11d3.length:=by decide +kernel
  have f4:=S n11cfg (nx:=n11x3) q3 e3 rfl
  have q4:L n11T 4 n11d4:=(f4 n11d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4:10 = n11d4.length:=by decide +kernel
  have f5:=S n11cfg (nx:=n11x4) q4 e4 rfl
  have q5:L n11T 5 n11d5:=(f5 n11d5 (Y n11h 11 32 [0x16f5fa78f0a50bb9f877767977f0a]) (by decide +kernel))
  exact AE n11B q5 (by decide +kernel)
def n12T:=0x1616161616161616
def n12R:List Nat:=[0,1,2]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 3 5 n12X:=AC n12B n12tp (AB _ _) (by decide +kernel)
def n12w:Code:=K 63 0x7694ad19b9327898 512 455 [0x80bb9acb58ea209ec3b308aeb2a89d953b6766ad1468f46a1ce24915076d0d84a1a44310]
def n12d1:=F Wd 357 (Y n12w 373 512 [0xcebcd16c03])
def n12x1:=(B n12d1)
def n12d2:=F Wd 357 (Y n12w 373 512 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n12x2:=(B n12d2)
def n12d3:=F Wd 357 (Y n12w 373 512 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n12x3:=(B n12d3)
def n12d4:=F Wd 357 (Y n12w 373 512 [0x7eeadea8f7ab1])
def n12x4:=(B n12d4)
def n12d5:=F Wd 357 ((U 512 56 [0x405869d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 6:=by
  have f1:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 0) rfl rfl
  have q1:L n12T 1 n12d1:=(f1 n12d1 (U 2 512 []) (by decide +kernel))
  have e1:3 = n12d1.length:=by decide +kernel
  have f2:=S n12cfg (nx:=n12x1) q1 e1 rfl
  have q2:L n12T 2 n12d2:=(f2 n12d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2:17 = n12d2.length:=by decide +kernel
  have f3:=S n12cfg (nx:=n12x2) q2 e2 rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3:25 = n12d3.length:=by decide +kernel
  have f4:=S n12cfg (nx:=n12x3) q3 e3 rfl
  have q4:L n12T 4 n12d4:=(f4 n12d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4:3 = n12d4.length:=by decide +kernel
  have f5:=S n12cfg (nx:=n12x4) q4 e4 rfl
  have q5:L n12T 5 n12d5:=(f5 n12d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact AE n12B q5 (by decide +kernel)
def n13T:=0x35a035a035a035a
def n13R:List Nat:=[0,1,2,3]
def n13E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13z0:List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n13Z:List SliceD:=n13z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  (show AA n13R n13T n13z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6422) n12B n12L (by decide +kernel)) (zNil))))))
def n13C:=(BC (JC 64 7 0x11e14585841061008))
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 7 6 10 n13X:=AC n13B n13tp (AB _ _) (by decide +kernel)
def n13w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n13h:Code:=K 15 0x6e48 8 1365 [0x3f5518]
def n13d5:=F Wd 357 (Y n13w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 6:=by
  have f5:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 4) rfl rfl
  have q5:L n13T 5 n13d5:=(f5 n13d5 (Y n13h 7 8 [0xb66b220027e5fff0]) (by decide +kernel))
  exact AE n13B q5 (by decide +kernel)
def n14T:=0x36e036e036e036e
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0x9999,4,[0,3,2],false),(0xa5a5,6,[0,1,3],false)]
def n14z1:List SliceD:=[(0xc3c3,4,[0,3,1],false),(0xff0,4,[0,2,1],false)]
def n14Z:List SliceD:=(n14z0 ++ n14z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (zAppend (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4271) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4622) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6242) n12B n12L (by decide +kernel)) (zNil))))))))) (show AA n14R n14T n14z1 from zCons (mkMap (m:=0x4662) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4562) n4B n4L (by decide +kernel)) (zNil))))
def n14C:=(IC 32 (IC 16 (BC (JC 128 16 0x44028a65190c0208a858182332848505090995080008)) (BC (JC 64 16 0x6345e917942e512942c519922e5a48ba47a48796144088c1e084141c51c1))) (IC 16 (BC (JC 128 16 0x454174ca86e90dcb5112a624754430519ca0913a22528a82899509d11c9205282e5851dd23b9)) (BC (JC 128 8 0x654074c08ae911ca03946424445050515134919a))))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 56 7 9 n14X:=AC n14B n14tp (AB _ _) (by decide +kernel)
def n14w:Code:=K 129 0x1df9310f6907794e4c7191ad939325e48 512 455 [0x12f9ebd58060178497efc77506cd1d4444ceb187dd1eeb014ecdd1e5c633055e9645194580f3617c934e1850ca42461d96d16a994721b0a7cb617c773789c3214b3cf26cbc0b3156b69]
def n14h:Code:=K 113 0x1d7d62c84df24175dc90bf2631928 64 682 [0x4f55bc6975f65644d1093089a29ce4a32860b81477afb286b7d945cbd74c2eae5b60632aa4873713403]
def n14d2:=F Wd 357 ((U 512 56 [0x505f8bfb2cbcbe36b2becbe13]).take 11)
def n14x2:=(B n14d2)
def n14d3_0:=F Wd 357 (Y n14w 373 512 [0x4f66776d8d7631a76cb013166163a826b9c484d76d1f1de63e5086bf4c1778dea43f631edd039c2985db82c9547ec63db3b35ac63ea4827b83cd0b1a16ed7696,0x1cf41151717d0d973ae1aae75c345c5f4335c6cf951ae2b636511688cb5bbc6f284ce680997398e3bcc255c5c56102e78a2a0fae2c75195d68267ee9e0519e,0x5716526befd558d591b63564ef1652e573db4a65c6fefd3709d86c5549fb740dc2da3f6cefb3d8aab6728f2b96d715b394645c6f8f1a51d3e709cd8b8ac565])
def n14d3_1:=F Wd 357 (Y n14w 373 512 [0xb7890e232fd3f2158a2a])
def n14d3:=(n14d3_0 ++ n14d3_1)
def n14x3:=(I 64 (B n14d3_0) (B n14d3_1))
def n14d4_0:=F Wd 357 (Y n14w 373 512 [0x27d6ecf94843e50994dbcc2cd3f11031f2a087fda2ca303e5010ffa639a10980d02ca8e4ee39065da5b349ca072e72b81ab9d76303173db5c7ca221f5d8c0b5,0x4f95443e52e94f94b953e52dd4f9a11fda7822d1654727640fd8d3db5c7ca3d9f2b98f945953e51554fa8e8eca8a7ca29a9f342137a2ca8e4ee18da0ea3aec6,0x3ed44604e941ec0d27a2fda78cad3c594c341edc26fc48e66c8f94363e55ecdbcc75223b])
def n14d4_1:=F Wd 357 (Y n14w 373 512 [0x1f69e2aa63962473368e684341edae3fef3b1f3c7b35f31cf7319eb6663683aec635f51d76ecd7c831aca8fef182ef394105c6ff49b79a07d491e490980d59496,0x55581b3ce9e0f2e2e8be51b40b2b8cae2e995d6d04c5ff51b7fb0e0571afadd98626034ae3e53b1f2b74caeb632bb2c04ce5704d717fd26d5985f1d46be6f66d,0x795c2b5ce4dc72a45e3e7924a7cf330a173947cae4262f985f1d4255c6af935f1d47caeb1b7db8e5c6b1cb3d78f9])
def n14d4_2:=F Wd 357 (Y n14w 373 512 [0x5a05fa7b74e6d4355871f5c9b536f49053ebb74fae221f5c2c7d73363635745cc57c2fb3151afa5b29afa206deb8d7d436ef3c3ae172e7815c7cda763ebb0996,0x18e5c2a8f95d63e68472770d361c7caab43672b8a2b9cae282e72b89cb9cae26ae7f4a3e54313173ce98f1b5a7b6b8fae2bab3637ae18ae340be8dbd2994e96a0,0x7937c7cf0b1ef1abe4fd391d47cabd9b79e3e53b1f2b779b395c5d5ce528d4fc929fb07b01c0ae3e4deedb672b8b4b9cae2c2e736b8aeb9cae2aae265f])
def n14d4_3:=F Wd 357 (Y n14w 373 512 [0x13f2e72b8f8b9edae2262315c5dce571d173ce9e392e72b8e0b8be51b79ec2672b8dcb9fd3c6d5cf3a63db5c2d8be51f2b8d6b9cae352e3405715b17ca36f3c7b,0x4ae4aae79d3c935ce57245717fd46dfec765aae76ce572397395c8c5cfe9e45ae7f4a3e510ab67f49b3f3a63db5dbb9cae42ae72b908b9cae412e72b902b9cae,0x18e4d8d8dbcdecdbc9d9b79a21b49b86db5607ca5da9f2972a6dfec7f4dc73423b2d5103e52c14f94ac53e52a54f94a853e52897b296bca3f6d726d73d8ae6b67,0x79682c72ce58eca58e592b1cb1d51b79])
def n14d4_4:=F Wd 357 (Y n14w 373 512 [0x1f165a78aad3c4969e22b4f0f5a7862d3c2d69c494f08530defe58a828296a06817edc7877d2c3817dc78dad3db371cb95639702c72df58e5aeb1cb556396a2ae,0xcec37c2d49b7fb0df3b6cfce9367fd2e3536f2c43fe967a9b799b1b79a068c0fdff63c5161be4908cba37f744de146fb51ae14a42828aa09da8270be9e2eb4,0xaf96629af964a9af99b1af98e7894162f9436c6af9bde2f98e6823bc5f2a898be52d9717fd4433fa51f28875b1bca532e3794a35cf225])
def n14d4_5:=F Wd 357 (Y n14w 373 512 [0x5abfe9c4cda232e119745f8517ed45b85284a05e93c2fc69617e2eb0b0712136817ed9b57e17fd85f8d28e9fec1e1c9b3fe970a9af9622])
def n14d4:=((n14d4_0 ++ (n14d4_1 ++ n14d4_2)) ++ (n14d4_3 ++ (n14d4_4 ++ n14d4_5)))
def n14x4:=(I 192 (I 64 (B n14d4_0) (I 64 (B n14d4_1) (B n14d4_2))) (I 64 (B n14d4_3) (I 64 (B n14d4_4) (B n14d4_5))))
def n14d5_0:=F Wd 357 (Y n14w 373 512 [0x5301a0583d3fb4f5da782298e7891c9b8e6823e51d9f2881a6c8de0fe951ca21c7ca163e5472ba18f951cae063e5472b8c0f951cae5da5b1bcae062e3795c0b5,0x1edd3e570b1f2b998c3395c04c5f28ffa61a04d91b9179383fa0f5d0782a9a72f75a726d47293ebc7cae4d29f2b9d8caeb63e57431f2b998f9e063e57182ef174,0x3cae6b1f2b8ba7caeb63e573303672846b9cae82672b830b8be51ff68dc8be69c9b5c7ca])
def n14d5_1:=F Wd 357 (Y n14w 373 512 [0x151cab08e510e3e575b1f2ba199b1a0f46f2bb1b17e17ca3ebb779c9b51d10e3eb9d8f95dba7cae163e573365b398e570a1717ca36f30dc8be69df74e4dae06,0x18e510e3e573b1f2bb74f95c2d6d9cae2cae75c575c5f28d37a3722f9a726d472ac38f95cd63e576e9f2b8ba7cae163e575b43672898b8be51a6c8de0fe9a72fb,0xff4d397daeddc6f2b8899fd2a394438bb9caec2672b8dab89b23783fa69cbed70b672b8f78be51f2bb9b3fa0f5d34e4da])
def n14d5_2:=F Wd 357 (Y n14w 373 512 [0xb41fd07ae9a726d581f2974a7ca5c29ff68dc8be69c9b443b1bcae4dae7f4a8e510e6b62f98e4da3fed1bca8e55873b672b916b9caab62f98e4da34d91bcaedd,0x14d91ab07ec1e009d283d80e00d27a3722ffb4f3b46fae98683d1bcdb84d91bc1fd34e5f66e3971ac72c48e59eb1cb2d6399b473411f286c7cabd9f28ecf95443,0x3ca52ae72946b8dfec79d27e36b1e491505c89b252d723408c0])
def n14d5_3:=F Wd 357 (Y n14w 373 512 [0x5301a05f85ff49afc2f91d3e5c2ab17cabde2f9443395d6])
def n14d5:=((n14d5_0 ++ n14d5_1) ++ (n14d5_2 ++ n14d5_3))
def n14x5:=(I 128 (I 64 (B n14d5_0) (B n14d5_1)) (I 64 (B n14d5_2) (B n14d5_3)))
def n14d6:=F Wd 357 (Y n14w 373 512 [0x2be56260340bf4fed3d74c72fb8e4da3e5581f2887672b9ad9cae76ce576ee72b8bb9cae16ce575b672ba1b395ccd9caecb672b81b395c619cae5de728f95c96])
def n14x6:=(B n14d6)
def n14d7:=F Wd 357 ((U 512 56 [0x97c05869d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 8:=by
  have f2:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 1) rfl rfl
  have q2:L n14T 2 n14d2:=(f2 n14d2 (U 64 85 [0x26]) (by decide +kernel))
  have e2:3 = n14d2.length:=by decide +kernel
  have f3:=S n14cfg (nx:=n14x2) q2 e2 rfl
  have q3:L n14T 3 n14d3:=(A (f3 n14d3_0 (U 64 85 [0xb26ea692354aeb9e3916a9a6c95145e05ad7cb1eb3cba]) (by decide +kernel)) (f3 n14d3_1 (U 64 85 [0x9aa]) (by decide +kernel)))
  have e3:67 = n14d3.length:=by decide +kernel
  have f4:=S n14cfg (nx:=n14x3) q3 e3 rfl
  have q4:L n14T 4 n14d4:=(A (A (f4 n14d4_0 (U 128 73 [0x420d1031402701c00019fb90ee4b857a1833d709c3060000306b21995a24042970c00033660c0bb661dc8300e1d01000de00660c3c70c3c005180b0ed27bb560,0x33660003f881c2000c1807702043770cc838482fa190481808912fa2f4281c309e6c00b228079860200041d9b9d8774041c20e00a070e10a14c61b187]) (by decide +kernel)) (A (f4 n14d4_1 (U 128 73 [0x170404350013804da53e889133c04d01301c692001c83000000de377811925dba90e813970e0bca09182c62e00007070c00179143060a4800002012017b04074,0x1a1a3da0c18000001ac05015d080549bd26420108002000892a2b80c1416a05020010202169838c5c403]) (by decide +kernel)) (f4 n14d4_2 (U 128 73 [0x905bc1eb200000102541f0003051cda301170879e8626882850bca71318f47821429b729c5eede6c2811f4fd82860c11727b8153db18082901e200cd004011f,0x2802059c003919ebe61e602a10002c050a00000ca09080002400900900eb133c4880220a013890a02]) (by decide +kernel)))) (A (f4 n14d4_3 (Y n14h 56 128 [0x6244f024fc655eb7d92bd2dd347ceb0e25ad9e77fe5faab15bcc9ade66bc6f9ccfb50e6ade71f24f4f55e72d24fb9e7f55d0d3b4ffe6fddb4d5ac97]) (by decide +kernel)) (A (f4 n14d4_4 (Y n14h 56 128 [0x2ac6a86758c38c7fbaf187129e63535e35a8c19ba30655bc443bbbde35dffb63c864b0aff87bc53be0fe6afea943fcb3e43c3608827ce0c7e69fcf85f3ba7e79,0x4f278127f8b923f196f259949d64f9c74874f98ef7a2e9f13eccf13cda4a703ca21aa19d550e244]) (by decide +kernel)) (f4 n14d4_5 (U 128 73 [0x1c08042840e04c060c143000b30280080428500150800c142ab0a8657a541648539043df081024938a820f01882674616a230a025a3cc1000ea42c709a2005cc,0x2034c102754c0409c096c2044c9bc84]) (by decide +kernel)))))
  have e4:342 = n14d4.length:=by decide +kernel
  have f5:=S n14cfg (nx:=n14x4) q4 e4 rfl
  have q5:L n14T 5 n14d5:=(A (A (f5 n14d5_0 (Y n14h 56 512 [0x4a5b2c33d61b2b1323565cf96e7646affbd3cfb0428004180fa2240835852d8002043f8877b22d60815ff7446de3f63b83356a8757e1c43a87347eab51ae657a,0x1b2cb2c295329c9898528ab59659aca7262602f57fd94c6fce083b72519460fa25c53214a0a738a52d85e12a24c52d96d65149b14955fe5d26d631052d9611e,0x130c5f8c759665af97d9e6e7de927c5dbdfb3c5e3f72fabd1cae5f65b5a7c4d9b5305efde9a49edb955639d6f73b3f3d45fefff1c7eec2a453216c02cb0ef1d2,0x7dfe75bf74b045b8b0a5b0871f22ac63aeee95dcebb7d76faeeec7f1a62945f873ac0b158578a7b8a68acbbb857776faedf5c4b2c294c50b0ed5965852a660ac,0x9123ec5b0a5298ae1ca38452d96d7dcf8e52d5f99affd94a5b9fb2e65294ad14a648a61b965b294b761b62fb9d97649acb0991c6b13b2d96ca5bb9dc8b71cbec,0x120c0a11462d853746fac0010600971f63ad7ec1e234c7c89d72ff73f6023479816efcd5020478827ce5dc2bba565b0b60005852d9ffb296eeeeca488a08f14a5,0x7db6666307d2060cd9b366cd9b3568ce8cd9b367acc1fe4054475a43277fffffff29c4a8e5182f7eeeeeeeecb614a5282972294d710a0548b732fbe1e636c5,0x1001064a41050f343d42057fddff6050336600a693a05ff69199d29d1da65fd19b367a6940ce9a6797bbf4a5f455447da6fdd2375a1aa500003ea146675cd21a,0x12744763ffef91620410724e40411124a0129040c95b0f7f612927ce2603307f99b3664492b33454aa46669099b367442c8c80a246e00089a8cc85693ba50922e,0x1e269dba4eeb2641fe4fc748f28226b71da6eedada9d09f886765d57e3a468ff77fdceeff7de9bd8b57a7ec0ae13d7b8f5b546979392624ddc8b7ffa6ae99bfd,0x176cfcb3cefb6e2e9740034a5dbbbf65b296eeeec950ca4945122534a59471249203d17fd93ee7ffe7f249a0f299d4fffbf7323562764c7389a0209a827aff7c,0x1a2aa2dfb3218d15372ff30ab90d5544acb64]) (by decide +kernel)) (f5 n14d5_1 (Y n14h 56 512 [0xf349ce606c15cfff383985b9ce27ca335550d572aa8c25caeacd2a1555555521d15a4dccb447495522fcdffc2460c0f43d0c60cdd232b769d2f93e649a425f,0x127e64c623ff20842ea2097ecc5e3a6ff305b8269bf196e459eb3d0000359b3d0033d66cf569516b5000359b3d028b396d5080749dddbfec95178adb831032ba,0x3cbff393f389db9755e5ce2fafc4f8f5e7f6db977b975414bdaebc9d7fffff9249249fffe9781d5cd38bf37f6213122020269326a6b692410d41173021aae204,0x1674c88a3346da1ccb95558f33e188499b0c185089f342664318930e654c6892492492491dc5972aaeaaaf32d37275fffeea839855d79c9eebc60dc5fdc605c,0x1c3d69f397ffb9bc4c6c39a978fc7e3155bc76a1cf9f1e959cd6be77c502d3b1d1e8da7356bf3cbdc221a8f874de3f1a647c33cf8d0b2121830621618c998b0e2,0x35989cd2fc3bfec86753fc77dbd696bce2a9d69b047ab0e4746532134a7c386df4c320cb7670c1d510c86000000d7a8d8a9777eeeeeeeeeefdfe9cf96678fd8b,0x2496aff9ff81e5518124ffffe000000051a7396a6eeeeeeeeeee94eb179269b8ee69389ddafd309e224d34f9c3a43298549c74d63a34921b7a2190c55a54e94e,0x3de50bc3c13e713fd0f3c62ddfbc2ffbbe11d8d243ffbbefffea186921e956295ae95df8be9883a2bfe3be43a4d13ad5075c76fd89151d1d15f925b23b28fc3a,0x49bfe840a406b177c0fa4edddff6f6a925b9fa5893fea47e49732b55039c269a402bfa77d2ae899f1125c9f33da7bc03d04924dff1f2ddfbd2ef3bfef29113d6,0x62543236b488d7cfcf6e975b1684c39bda8a11db9fa62b582e0845be6d74d716d2076ed36e095ddd2c52a50ff49a7bb]) (by decide +kernel))) (A (f5 n14d5_2 (Y n14h 56 512 [0x26f8b9d560522b0ffd817a4effffe000000dd95145289d777eeeeeee38eefdfeefbfb1789ad3e72ff4cddd152912bc777a8eb71f8ff87c4d8abda58d4428fc3a,0x3b739aecf679fcd53785d38d5ec5bd6ff825778ad731d5357e7f3ac73f777bbff74b26a8aa3314cb58d5c9f6b1ced6b91b5a5a9276335f85d1d52b158a07586d,0x1a5f2452a70249fccd7ffffc02740d249240f7ecc4a4a621ed760c86498ab6549456b6a769299f92a75fb7fa2b3182f7ee5136ef6c8a3f4720bc1e26f4c06b145,0xcbe6fd41f8dda1269b77770aee97eeee9ec66d25d6ed341237749a6ee99eb75ee97e9ed934b201bd51f53ee0050525b00e6b4b36c5799cf7e34df96ce5a7f366,0x12751d57e0f430cd95d6f1fb1f80c9d46d5e9c149e8e3bba4b92e3f1fbbb8e3bbb31293283248dd043249249aeb95498defdd2610bb1a4efe6abf8fffe3ffff4,0x1deb7beadab1c75bfc0e193a02aab151c763c7ee3b096aa90e4f47d6183d8e3bbc5cf31dc605864e80a9ac17e3ffffe0860692493268024c9a240318bc7ec1203,0x68947e37d80b7776222ea1d1030c3ddd886e8bb5fea15137775ff3529f51099707458aaeb2ca8e7cf64e41ef4c6f6caa7d78fda6e12dbdf3ececa2f71ce251,0x9d5240ea4656531fea128e074e57e7be46a201d0190ceee800061861aa1abbba078fdcccd804d6ac7446e3cbd363a8c917166ccba244888ca24b255d64a130ea,0xfff9d6ffc7c30ce9ddd2087555699b3f7ecef1d22f588a3d4719d3a9ea8171c3a6aadeefe1ef777787ad64b8ec924923092460d1b4a067d8f6bf86bd9cec2c43,0x798f1a610f7ecf15d9a9e7ef35dddd7754aa5475d58b6b97e1ef5e6eedeb7ce5deebb2bb8e9da0dabaaaf0e3d29ee3f89bdddde26bbbd5f9d3a2c5d29eceb7,0x5f14ca5719469b9a57319d51278de4150166c433b43b401401557c7ec0dd88433bbb1377410694d555aedefdc223b58bb15566e7d9d527e7b3cde3f6cca852f6,0x15553ed8d958cca8015dd0ae86a86aee800010694f59e8e5b331557749240000249000009268d5a7f50925d952b5509279eafffffffff0d493363459f1064e9d,0x1249000249f7ffffffffff924bb6a5a2a124f3f5ffffffffe9199aaae855554055556cb2a9f95]) (by decide +kernel)) (f5 n14d5_3 (Y n14h 56 512 [0x1007bffffff0007154bcd4fffe6abf795ffe92ae377942f1304f9c4ff30562fa4e2269f396c9fd7e9809a78bb15269a69f38000000e19595aeb55efffffffffff,0x1ff07714d296e700e72fb282e73895b1b713e7396cbdcff3939aa6f54de97fff3549d7e8d5357d7c93f61c9f9ff354dea9fe72dea9fef3ba6adafb269ac2c2498,0x3f9debc4cf3179ce3d79c520e3e6e72e50c64e3b9efe264a40f10684d1b89f2ff6024d855fa18c807ad718252002bac6deffffffc4f89fff80027ce26728bc]) (by decide +kernel))))
  have e5:202 = n14d5.length:=by decide +kernel
  have f6:=S n14cfg (nx:=n14x5) q5 e5 rfl
  have q6:L n14T 6 n14d6:=(f6 n14d6 (Y n14h 56 512 [0x94a007714604187f13a23cff8a714225d64cac915926b03c88d003a88b02043e88910e1f94e285fdddcfdd936f7642bdd92af77ffdb366eeda35ddb52bbbbbb,0x26b893bbad0b775ab6eedefdfb7a0a919200b1032c63802bc55a8668c1500ee1d4678c501e63ccbf166a15a2e54774658c769763425eb6800b2d5e9cb75d00f6,0xf2492493cc4eb156a1f23dd42192493b43f87d1f63d47789268748f150125cb12493a4c2593cbdae4920927741523743749be3a07b0f23846d8693a6a8d31b2,0x51b15a4948f9191d248c8ebdda52f69cfdfbb8fffeec5dc6e6aee3db319bb8fff776092490002494244000024941c50320242c82b4924b2a24b5a24c2593cbde,0xa9e52400d0411a1dd00bcac0e1f1702c1dd4fc752d15e4f49b88649dd4c4418812824ec9ab53993ba979192724cc374373dba1eee926f787f6c340469927242,0x4ffd7b7fdaf7fdff7fd031aa584ad947515f512f515d5390affffff8fffff1ff745ff84dfff7947ffeffff80002c400012d1d654ca680000d9364544a5947236,0x22eedd55ddffd655ddb62bbb24a0a35cb996d292a2e2a266a2dea7bb5ddefdfbfeed757e2eedd35dded9b3777ffbbb0000004c4769692ce1ffffffffffdffbff,0x58f30ed27688e98d53edefdbd0000004d47798930efeec7fefdfbf7ffdb366eed635ddb66bbb27d776838e9dd52c5997f2fadd2c08efbb615eff24ffeed837b,0x7f0000000cf826ea33aa0014368043ce206830c000001f93f23365f5447ccca9c256161f70e2c2123a7754d5191537492c988ddd76dbbbbba4959c478873e6,0xeee9fed3f5af4b5c56ee80001af909ddfa73b6f6137edeab6484da96d216364dd9b57e68bfe3fe7ffbd4f1726e4cc9391e26dcc6bdfe4abfffffd837fffffaea,0x2ce8e92492c98ad2274449fd38e625c93cd924960455d2466dcb7bf38dff1c9279ea88bf38666ca2bfffb2ee493c9b7fffffffcffffe4ee82493bba001a7989d,0xafe57c929b92e2f7d0d73fffe13ef06d9d90555fffda570629d704ec7a9c731efffe538a17e3ffdebff615ff4a5ff5ddc939449049be24924aa6334609eb392,0x1235019d90249584939bb2e632c618c722a45c51368e62f19bf382d6f40dd3c200000cb18e0cf827a3e47b9eb392645d6b58e2eefad8b028c45a013ae1cce6386,0x129c4f8a122243dfbf67e40e14060abbf7d40cf4020a08fb3fa7cc7492492412ac8924b4e20c93c209f8924f24f36414a]) (by decide +kernel))
  have e6:24 = n14d6.length:=by decide +kernel
  have f7:=S n14cfg (nx:=n14x6) q6 e6 rfl
  have q7:L n14T 7 n14d7:=(f7 n14d7 (U 128 73 [0x1ebb9d2603a9b1dfbc971a139713e645264e54482fa443]) (by decide +kernel))
  exact AE n14B q7 (by decide +kernel)
def n15T:=0x3ce03ce03ce03ce
def n15R:List Nat:=[0,1,2,3]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n15Z:List SliceD:=n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  (show AA n15R n15T n15z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zNil))
def n15C:=(BC (JC 16 3 0x2312110))
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 3 7 9 n15X:=AC n15B n15tp (AB _ _) (by decide +kernel)
def n15w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n15d4:=F Wd 357 (Y n15w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 5:=by
  have f4:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 3) rfl rfl
  have q4:L n15T 4 n15d4:=(f4 n15d4 (U 4 256 [0x9000]) (by decide +kernel))
  exact AE n15B q4 (by decide +kernel)
def n16T:=0x3dc03dc03dc03dc
def n16R:List Nat:=[0,1,2,3]
def n16E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n16B:Bp n16T n16R n16E:=by decide +kernel
def n16z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xaa55,4,[1,2,0],false)]
def n16Z:List SliceD:=n16z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok:AA n16R n16T n16Z :=
  (show AA n16R n16T n16z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n4B n4L (by decide +kernel)) (zNil)))))
def n16C:=(BC (JC 32 7 0x23a585114889c4100))
def n16X:=cutIndex n16Z n16C
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 7 7 9 n16X:=AC n16B n16tp (AB _ _) (by decide +kernel)
def n16w:Code:=K 23 0x7c8e44 512 455 [0xb2dd6cf4e4ec61ea2c0b30e5f01]
def n16h:Code:=K 15 0x7990 8 1365 [0xe5eb10]
def n16d3:=F Wd 357 ((U 512 56 [0x97c62029d]).take 4)
def n16x3:=(B n16d3)
def n16d4:=F Wd 357 (Y n16w 373 512 [0x278bc34bfc175fc165])
def n16x4:=(B n16d4)
def n16d5:=F Wd 357 (Y n16w 373 512 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 6:=by
  have f3:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 2) rfl rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 8 170 [0x5]) (by decide +kernel))
  have e3:1 = n16d3.length:=by decide +kernel
  have f4:=S n16cfg (nx:=n16x3) q3 e3 rfl
  have q4:L n16T 4 n16d4:=(f4 n16d4 (U 8 170 [0x21781e0c8]) (by decide +kernel))
  have e4:4 = n16d4.length:=by decide +kernel
  have f5:=S n16cfg (nx:=n16x4) q4 e4 rfl
  have q5:L n16T 5 n16d5:=(f5 n16d5 (Y n16h 7 16 [0xc7bfd7cfaaaaa871c01c]) (by decide +kernel))
  exact AE n16B q5 (by decide +kernel)
def n17T:=0x7f207f207f207f2
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6246) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n4B n4L (by decide +kernel)) (zNil)))))))
def n17C:=(BC (JC 64 13 0x2844458518a2345a88d2808510184118945248))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 13 8 8 n17X:=AC n17B n17tp (AB _ _) (by decide +kernel)
def n17w:Code:=K 29 0x1dc926c8 512 455 [0x30e63134b0b21c2297a76cb75b459a9d01]
def n17d3:=F Wd 357 (Y n17w 373 512 [0x6673bb54ce3])
def n17x3:=(B n17d3)
def n17d4:=F Wd 357 (Y n17w 373 512 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n17x4:=(B n17d4)
def n17d5:=F Wd 357 (Y n17w 373 512 [0xd39])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 6:=by
  have f3:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 2) rfl rfl
  have q3:L n17T 3 n17d3:=(f3 n17d3 (U 16 128 [0x8a8]) (by decide +kernel))
  have e3:3 = n17d3.length:=by decide +kernel
  have f4:=S n17cfg (nx:=n17x3) q3 e3 rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 16 128 [0x526116b29de1592592f730]) (by decide +kernel))
  have e4:6 = n17d4.length:=by decide +kernel
  have f5:=S n17cfg (nx:=n17x4) q4 e4 rfl
  have q5:L n17T 5 n17d5:=(f5 n17d5 (U 32 102 [0x1e48918c0000000c0039cb02b9b22900300000]) (by decide +kernel))
  exact AE n17B q5 (by decide +kernel)
def n18T:=0xf72fa000f72fa
def n18R:List Nat:=[0,1,2,3,4]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0x11111111,4,[2,3,4],false),(0xcccccccc,6,[2,0,4,3],false),(0x330033,4,[4,0,2],true),(0xa5a5a5a5,6,[0,1,4,3],false),(0xaa55aa55,6,[2,1,4,0],false),(0xc3c3c3c3,8,[0,1,3,4],false),(0xf00ff00f,6,[1,4,0,2],true)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x64200) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68214) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x20704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x68242) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x68248) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x49936) n16B n16L (by decide +kernel)) (zNil))))))))
def n18C:=(IC 16 (BC (JC 64 16 0x64a7045a5066a512963a58a961a50696086900829808)) (BC (JC 64 4 0x6ba5a6967a5969)))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,3,4,5,6,7,9,12,13,14,16,17,18,19],[0,2,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 20 14 18 n18X:=AC n18B n18tp (AB _ _) (by decide +kernel)
def n18w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n18h:Code:=K 41 0x1f932724e30 32 819 [0x139460f6a9283104e59ca30d180]
def n18d7:=F Wd 357 (Y n18w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 8:=by
  have f7:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 6) rfl rfl
  have q7:L n18T 7 n18d7:=(f7 n18d7 (Y n18h 20 32 [0x3f8be378cfde735c43009c03f6bdeae72dab5b5a816]) (by decide +kernel))
  exact AE n18B q7 (by decide +kernel)
def n19T:=0xfeeee000feeee
def n19R:List Nat:=[0,1,2,3,4]
def n19E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19z0:List SliceD:=[(0xa5a5a5a5,5,[1,0,3,4],false)]
def n19Z:List SliceD:=n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  (show AA n19R n19T n19z0 from zCons (mkMap (m:=0x86424) n5B n5L (by decide +kernel)) (zNil))
def n19C:=(BC (JC 16 2 0x451211))
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19],[0,4,8,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 2 16 16 n19X:=AC n19B n19tp (AB _ _) (by decide +kernel)
def n19w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n19d4:=F Wd 357 (Y n19w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 5:=by
  have f4:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 3) rfl rfl
  have q4:L n19T 4 n19d4:=(f4 n19d4 (U 2 512 [0x2]) (by decide +kernel))
  exact AE n19B q4 (by decide +kernel)
def n20T:=0x2d602d602d602d6
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0xaaaa,4,[1,3,2],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,3,1],false),(0xff,6,[0,1,2],true)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x4631) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x643) n12B n12L (by decide +kernel)) (zNil)))))
def n20C:=(BC (JC 32 7 0x22e7085922cc100))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,2,4,6,7,9],[0,3,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 7 6 10 n20X:=AC n20B n20tp (AB _ _) (by decide +kernel)
def n20w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n20d6:=F Wd 357 (Y n20w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 7:=by
  have f6:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 5) rfl rfl
  have q6:L n20T 6 n20d6:=(f6 n20d6 (U 8 170 [0xaaaa694711451020c1]) (by decide +kernel))
  exact AE n20B q6 (by decide +kernel)
def n21T:=0x676067606760676
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xff,4,[1,2,0],true),(0xff00,4,[0,1,2],false),(0xa5a5,4,[1,3,0],false),(0xaa55,4,[1,2,0],false),(0xc3c3,4,[0,3,1],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x427) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4662) n0B n0L (by decide +kernel)) (zNil))))))))
def n21C:=(BC (JC 64 8 0x43082845448018))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[],[0]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 8 7 9 n21X:=AC n21B n21tp (AB _ _) (by decide +kernel)
def n21w:Code:=K 15 0x7924 512 455 [0xbad9e26ee61a765f01]
def n21d4:=F Wd 357 (Y n21w 373 512 [0x6b1e0e9])
def n21x4:=(B n21d4)
def n21d5:=F Wd 357 (Y n21w 373 512 [0x629])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 6:=by
  have f4:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 3) rfl rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 8 170 [0x119]) (by decide +kernel))
  have e4:2 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (U 16 128 [0x70000066b2000055912181]) (by decide +kernel))
  exact AE n21B q5 (by decide +kernel)
def n22T:=0x6000600060006
def n22R:List Nat:=[0,1,2,3]
def n22E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0xf0f,4,[0,1,3],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x6042) n6B n6L (by decide +kernel)) (zNil))
def n22C:=(BC (JC 16 5 0x4614514214110))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 5 2 14 n22X:=AC n22B n22tp (AB _ _) (by decide +kernel)
def n22w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n22d4:=F Wd 357 (Y n22w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 5:=by
  have f4:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 3) rfl rfl
  have q4:L n22T 4 n22d4:=(f4 n22d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AE n22B q4 (by decide +kernel)
def n23T:=0x1818181818181818
def n23R:List Nat:=[0,1,2]
def n23E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  zNil
def n23C:=(BC [])
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 0 2 6 n23X:=AC n23B n23tp (AB _ _) (by decide +kernel)
def n23w:Code:=K 41 0x1cb9327c4c8 512 455 [0xc3b2a7612d853a511e712c9489e49b33b91022bad9e2701]
def n23d2:=F Wd 357 (Y n23w 373 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n23x2:=(B n23d2)
def n23d3:=F Wd 357 (Y n23w 373 512 [0x11122deb3dc59e999e82cf5e67ba])
def n23x3:=(B n23d3)
def n23d4:=F Wd 357 ((U 512 56 [0x405869d]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 5:=by
  have f2:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 1) rfl rfl
  have q2:L n23T 2 n23d2:=(f2 n23d2 (U 2 512 []) (by decide +kernel))
  have e2:8 = n23d2.length:=by decide +kernel
  have f3:=S n23cfg (nx:=n23x2) q2 e2 rfl
  have q3:L n23T 3 n23d3:=(f3 n23d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3:7 = n23d3.length:=by decide +kernel
  have f4:=S n23cfg (nx:=n23x3) q3 e3 rfl
  have q4:L n23T 4 n23d4:=(f4 n23d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact AE n23B q4 (by decide +kernel)
def n24T:=0x246024602460246
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0xf0f,4,[0,3,1],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x4062) n0B n0L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 5 0x4714412312110))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 5 4 12 n24X:=AC n24B n24tp (AB _ _) (by decide +kernel)
def n24w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n24d4:=F Wd 357 (Y n24w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 5:=by
  have f4:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 3) rfl rfl
  have q4:L n24T 4 n24d4:=(f4 n24d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact AE n24B q4 (by decide +kernel)
def n25T:=0x24e024e024e024e
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x624) n1B n1L (by decide +kernel)) (zNil)))
def n25C:=(BC (JC 16 2 0x80))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 2 5 11 n25X:=AC n25B n25tp (AB _ _) (by decide +kernel)
def n25w:Code:=K 11 0x724 512 455 [0x13b759784a02c3]
def n25d3:=F Wd 357 (Y n25w 373 512 [0x639])
def n25x3:=(B n25d3)
def n25d4:=F Wd 357 (Y n25w 373 512 [0x6c7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 5:=by
  have f3:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 2) rfl rfl
  have q3:L n25T 3 n25d3:=(f3 n25d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n25d3.length:=by decide +kernel
  have f4:=S n25cfg (nx:=n25x3) q3 e3 rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact AE n25B q4 (by decide +kernel)
def n26T:=0x1ae01ae01ae01ae
def n26R:List Nat:=[0,1,2,3]
def n26E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x4620) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n4B n4L (by decide +kernel)) (zNil))))
def n26C:=(BC (JC 32 3 0x2200))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 3 6 10 n26X:=AC n26B n26tp (AB _ _) (by decide +kernel)
def n26w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n26d5:=F Wd 357 (Y n26w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 6:=by
  have f5:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 4) rfl rfl
  have q5:L n26T 5 n26d5:=(f5 n26d5 (U 4 256 [0x55aa55500000000]) (by decide +kernel))
  exact AE n26B q5 (by decide +kernel)
def n27T:=0x662066206620662
def n27R:List Nat:=[0,1,2,3]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27z0:List SliceD:=[(0x5555,4,[2,3,1],false),(0xcccc,4,[2,3,0],false),(0xf0f,4,[0,3,1],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],false),(0xff00,4,[0,1,2],false),(0xa5a5,5,[1,3,0],false),(0xaa55,5,[1,2,0],false)]
def n27Z:List SliceD:=n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  (show AA n27R n27T n27z0 from zCons (mkMap (m:=0x4270) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4216) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x5062) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6142) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x562) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4626) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x6426) n23B n23L (by decide +kernel)) (zNil)))))))))
def n27C:=(BC (JC 64 8 0x810a18238c00))
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[[]],[1,5,6,9,10],[0,2,3,4,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 8 5 11 n27X:=AC n27B n27tp (AB _ _) (by decide +kernel)
def n27w:Code:=K 11 0x724 512 455 [0x1869dba9b25f01]
def n27d5:=F Wd 357 (Y n27w 373 512 [0x31d9])
def n27x5:=(B n27d5)
def n27d6:=F Wd 357 (Y n27w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 7:=by
  have f5:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 4) rfl rfl
  have q5:L n27T 5 n27d5:=(f5 n27d5 (U 8 170 [0x1856a321003]) (by decide +kernel))
  have e5:1 = n27d5.length:=by decide +kernel
  have f6:=S n27cfg (nx:=n27x5) q5 e5 rfl
  have q6:L n27T 6 n27d6:=(f6 n27d6 (U 16 128 [0x454635373436225011408030]) (by decide +kernel))
  exact AE n27B q6 (by decide +kernel)
def n28T:=0x6707600067076
def n28R:List Nat:=[0,1,2,3,4]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,4,20)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28z0:List SliceD:=[(0xff00ff,6,[0,1,2,4],false),(0xaaaa5555,6,[2,1,3,0],false),(0xcccc3333,6,[2,0,3,1],false),(0xffff00,7,[3,2,0,1],false)]
def n28Z:List SliceD:=n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  (show AA n28R n28T n28z0 from zCons (mkMap (m:=0x80642) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86248) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x86284) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x32586) n27B n27L (by decide +kernel)) (zNil)))))
def n28C:=(IC 16 (BC (JC 32 16 0x823851828a1440a00861420a08500246122090848030241a)) (BC (JC 16 4 0x6b16a1691681)))
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,4,5,6,12,13,14,17,18],[0,3,7,8,9,10,11,15,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 20 10 22 n28X:=AC n28B n28tp (AB _ _) (by decide +kernel)
def n28w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n28h:Code:=K 41 0x1b327932724 32 819 [0x97a8149c5cd62d073148310650]
def n28d6:=F Wd 357 (Y n28w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 7:=by
  have f6:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 5) rfl rfl
  have q6:L n28T 6 n28d6:=(f6 n28d6 (Y n28h 20 32 [0x1fce6310100fffddddfff3ac65555ffd2a42e3284]) (by decide +kernel))
  exact AE n28B q6 (by decide +kernel)
def n29T:=0x8ae08ae08ae08ae
def n29R:List Nat:=[0,1,2,3]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0xcccc,4,[2,3,0],true)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x4216) n2B n2L (by decide +kernel)) (zNil))
def n29C:=(BC (JC 16 1 0x0))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[],[1,2,3,5,7,11],[0,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 1 6 10 n29X:=AC n29B n29tp (AB _ _) (by decide +kernel)
def n29w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n29d4:=F Wd 357 (Y n29w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 5:=by
  have f4:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 3) rfl rfl
  have q4:L n29T 4 n29d4:=(f4 n29d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n29B q4 (by decide +kernel)
def n30T:=0xaccee000accee
def n30R:List Nat:=[0,1,2,3,4]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0xaaaaaaaa,4,[3,1,2,4],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x83641) n3B n3L (by decide +kernel)) (zNil))
def n30C:=(BC (JC 16 1 0x0))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,2,3,5,6,7,10,11,14,15,17,19],[0,4,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 1 12 20 n30X:=AC n30B n30tp (AB _ _) (by decide +kernel)
def n30w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n30d4:=F Wd 357 (Y n30w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 5:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n30B q4 (by decide +kernel)
def n31T:=0x13c013c013c013c
def n31R:List Nat:=[0,1,2,3]
def n31E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x6420) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6024) n0B n0L (by decide +kernel)) (zNil)))))
def n31C:=(BC (JC 32 9 0x8e1450a18504242106208))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 9 5 11 n31X:=AC n31B n31tp (AB _ _) (by decide +kernel)
def n31w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n31h:Code:=K 19 0x6b268 16 1024 [0x3176542980]
def n31d6:=F Wd 357 (Y n31w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 7:=by
  have f6:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 5) rfl rfl
  have q6:L n31T 6 n31d6:=(f6 n31d6 (Y n31h 9 16 [0x96ce4d8dd43733cfcc7e5]) (by decide +kernel))
  exact AE n31B q6 (by decide +kernel)
def n32T:=0x2fe02fe02fe02fe
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xaa55,4,[1,2,0],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x6426) n4B n4L (by decide +kernel)) (zNil))
def n32C:=(BC (JC 16 1 0x211))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 1 8 8 n32X:=AC n32B n32tp (AB _ _) (by decide +kernel)
def n32w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n32d3:=F Wd 357 (Y n32w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 4:=by
  have f3:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 2) rfl rfl
  have q3:L n32T 3 n32d3:=(f3 n32d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n32B q3 (by decide +kernel)
def n33T:=0x256025602560256
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0xff,4,[1,2,0],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x426) n4B n4L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 4 0x2312210211))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 4 5 11 n33X:=AC n33B n33tp (AB _ _) (by decide +kernel)
def n33w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n33d4:=F Wd 357 (Y n33w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 4 256 [0x3805]) (by decide +kernel))
  exact AE n33B q4 (by decide +kernel)
def n34T:=0xabbba000abbba
def n34R:List Nat:=[0,1,2,3,4]
def n34E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,0,8),(4,4,20)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0xaaaa5555,5,[0,2,3,1],false)]
def n34Z:List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x26482) n33B n33L (by decide +kernel)) (zNil))
def n34C:=(BC (JC 16 1 0x451))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[],[1,3,4,5,7,8,9,11,12,13,15,17,19],[0,2,6,10,14,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 1 13 19 n34X:=AC n34B n34tp (AB _ _) (by decide +kernel)
def n34w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n34d4:=F Wd 357 (Y n34w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 5:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4:L n34T 4 n34d4:=(f4 n34d4 (U 2 512 [0x0]) (by decide +kernel))
  exact AE n34B q4 (by decide +kernel)
def n35T:=0x7f007f007f007f0
def n35R:List Nat:=[0,1,2,3]
def n35E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n35Z:List SliceD:=n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x6241) n0B n0L (by decide +kernel)) (zNil))
def n35C:=(BC (JC 16 5 0x4714412312110))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 5 7 9 n35X:=AC n35B n35tp (AB _ _) (by decide +kernel)
def n35w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n35d4:=F Wd 357 (Y n35w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 5:=by
  have f4:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 3) rfl rfl
  have q4:L n35T 4 n35d4:=(f4 n35d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AE n35B q4 (by decide +kernel)
def n36T:=0x7f7f2a007f7f2a
def n36R:List Nat:=[0,1,2,3,4]
def n36E:List (Nat × Nat × Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem n36B:Bp n36T n36R n36E:=by decide +kernel
def n36z0:List SliceD:=[(0xcccccccc,6,[3,4,0,2],false)]
def n36Z:List SliceD:=n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok:AA n36R n36T n36Z :=
  (show AA n36R n36T n36z0 from zCons (mkMap (m:=0x42816) n21B n21L (by decide +kernel)) (zNil))
def n36C:=(IC 16 (BC (JC 16 16 0x6316116014614714514414214314114016b16916a16810)) (BC (JC 16 9 0x231221211201661671651641621)))
def n36X:=cutIndex n36Z n36C
def n36t:Tabs:=((Index.flatten n36C).map (mkCut true n36Z),[],[],[1,3,5,8,9,10,11,12,13,14,16,17,18,19,20,21,22],[0,2,4,6,7,15,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp:TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg:Cf n36R n36T n36E n36t 25 17 15 n36X:=AC n36B n36tp (AB _ _) (by decide +kernel)
def n36w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n36h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x2939460f7358b525073148310738bdaa0]
def n36d6:=F Wd 357 (Y n36w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L:Lo n36R n36T 7:=by
  have f6:=S n36cfg (nx:=B []) (nl:=0) (Z n36T 5) rfl rfl
  have q6:L n36T 6 n36d6:=(f6 n36d6 (Y n36h 25 32 [0xe5310fefde7eebce380003b6eb2f34e30fd6b5dad40]) (by decide +kernel))
  exact AE n36B q6 (by decide +kernel)
def n37T:=0x2de02de02de02de
def n37R:List Nat:=[0,1,2,3]
def n37E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n37B:Bp n37T n37R n37E:=by decide +kernel
def n37z0:List SliceD:=[(0xaaaa,3,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[0,2,1],true)]
def n37Z:List SliceD:=n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok:AA n37R n37T n37Z :=
  (show AA n37R n37T n37z0 from zCons (mkMap (m:=0x6341) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x463) n6B n6L (by decide +kernel)) (zNil)))))
def n37C:=(BC (JC 32 4 0xc0208))
def n37X:=cutIndex n37Z n37C
def n37t:Tabs:=((Index.flatten n37C).map (mkCut true n37Z),[],[[]],[1,2,3,4,6,7,9],[0,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp:TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg:Cf n37R n37T n37E n37t 4 7 9 n37X:=AC n37B n37tp (AB _ _) (by decide +kernel)
def n37w:Code:=K 11 0x724 512 455 [0x1869dba88a5f01]
def n37h:Code:=K 9 0x1a8 8 1365 [0x50b]
def n37d4:=F Wd 357 (Y n37w 373 512 [0x31d9])
def n37x4:=(B n37d4)
def n37d5:=F Wd 357 (Y n37w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L:Lo n37R n37T 6:=by
  have f4:=S n37cfg (nx:=B []) (nl:=0) (Z n37T 3) rfl rfl
  have q4:L n37T 4 n37d4:=(f4 n37d4 (U 4 256 [0x2]) (by decide +kernel))
  have e4:1 = n37d4.length:=by decide +kernel
  have f5:=S n37cfg (nx:=n37x4) q4 e4 rfl
  have q5:L n37T 5 n37d5:=(f5 n37d5 (Y n37h 4 8 [0x201ffe164d1fff]) (by decide +kernel))
  exact AE n37B q5 (by decide +kernel)
def n38T:=0x6f606f606f606f6
def n38R:List Nat:=[0,1,2,3]
def n38E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n38B:Bp n38T n38R n38E:=by decide +kernel
def n38z0:List SliceD:=[(0x5555,3,[1,2,3],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xcccc,3,[0,2,3],false),(0xff,4,[0,1,2],true),(0xff00,4,[0,1,2],false)]
def n38Z:List SliceD:=n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok:AA n38R n38T n38Z :=
  (show AA n38R n38T n38z0 from zCons (mkMap (m:=0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x6413) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x643) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zNil)))))))
def n38C:=(BC (JC 64 15 0x2861190aa42a516941150a24541a8802046851614285061))
def n38X:=cutIndex n38Z n38C
def n38t:Tabs:=((Index.flatten n38C).map (mkCut true n38Z),[],[[],[0]],[1,2,4,5,6,7,9,10],[0,3,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp:TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg:Cf n38R n38T n38E n38t 15 8 8 n38X:=AC n38B n38tp (AB _ _) (by decide +kernel)
def n38w:Code:=K 21 0x1f24c4 512 455 [0x5d6cd1312595869d114765f01]
def n38h:Code:=K 31 0x7c871c98 16 1024 [0xba21f4695ec8730d]
def n38d3:=F Wd 357 (Y n38w 373 512 [0x31b9711f075])
def n38x3:=(B n38d3)
def n38d4:=F Wd 357 (Y n38w 373 512 [0xc4db835])
def n38x4:=(B n38d4)
def n38d5:=F Wd 357 ((U 512 56 [0x97c05869d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L:Lo n38R n38T 6:=by
  have f3:=S n38cfg (nx:=B []) (nl:=0) (Z n38T 2) rfl rfl
  have q3:L n38T 3 n38d3:=(f3 n38d3 (U 16 128 [0x78c]) (by decide +kernel))
  have e3:3 = n38d3.length:=by decide +kernel
  have f4:=S n38cfg (nx:=n38x3) q3 e3 rfl
  have q4:L n38T 4 n38d4:=(f4 n38d4 (U 32 102 [0x5094248e11585f00ac05]) (by decide +kernel))
  have e4:2 = n38d4.length:=by decide +kernel
  have f5:=S n38cfg (nx:=n38x4) q4 e4 rfl
  have q5:L n38T 5 n38d5:=(f5 n38d5 (Y n38h 15 32 [0xbc555508b6830655e7b527cb972]) (by decide +kernel))
  exact AE n38B q5 (by decide +kernel)
def n39T:=0x16001600160016
def n39R:List Nat:=[0,1,2,3]
def n39E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n39B:Bp n39T n39R n39E:=by decide +kernel
def n39z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,6,[0,1,2],false)]
def n39Z:List SliceD:=n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok:AA n39R n39T n39Z :=
  (show AA n39R n39T n39z0 from zCons (mkMap (m:=0x6420) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6402) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zNil)))))
def n39C:=(BC (JC 32 7 0x22e507243982300))
def n39X:=cutIndex n39Z n39C
def n39t:Tabs:=((Index.flatten n39C).map (mkCut true n39Z),[],[],[1,2,4],[0,3,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp:TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg:Cf n39R n39T n39E n39t 7 3 13 n39X:=AC n39B n39tp (AB _ _) (by decide +kernel)
def n39w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n39d6:=F Wd 357 (Y n39w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L:Lo n39R n39T 7:=by
  have f6:=S n39cfg (nx:=B []) (nl:=0) (Z n39T 5) rfl rfl
  have q6:L n39T 6 n39d6:=(f6 n39d6 (U 8 170 [0x964b25129ac89048628420]) (by decide +kernel))
  exact AE n39B q6 (by decide +kernel)
def n40T:=0x6f806f806f806f8
def n40R:List Nat:=[0,1,2,3]
def n40E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n40B:Bp n40T n40R n40E:=by decide +kernel
def n40z0:List SliceD:=[(0x5555,4,[2,1,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xcccc,4,[0,2,3],false),(0xf0f,6,[0,1,3],false),(0xff00,4,[0,1,2],false)]
def n40Z:List SliceD:=n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok:AA n40R n40T n40Z :=
  (show AA n40R n40T n40z0 from zCons (mkMap (m:=0x6250) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6205) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x7053) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n6B n6L (by decide +kernel)) (zNil)))))))
def n40C:=(BC (JC 64 6 0x828418008))
def n40X:=cutIndex n40Z n40C
def n40t:Tabs:=((Index.flatten n40C).map (mkCut true n40Z),[],[],[3,4,5,6,7,9,10],[0,1,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp:TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg:Cf n40R n40T n40E n40t 6 7 9 n40X:=AC n40B n40tp (AB _ _) (by decide +kernel)
def n40w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n40d6:=F Wd 357 (Y n40w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L:Lo n40R n40T 7:=by
  have f6:=S n40cfg (nx:=B []) (nl:=0) (Z n40T 5) rfl rfl
  have q6:L n40T 6 n40d6:=(f6 n40d6 (U 8 170 [0xb2551355d4c4045341081]) (by decide +kernel))
  exact AE n40B q6 (by decide +kernel)
def n41T:=0x6f1e60006f1e6
def n41R:List Nat:=[0,1,2,3,4]
def n41E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,0,8),(4,5,21)]
theorem n41B:Bp n41T n41R n41E:=by decide +kernel
def n41z0:List SliceD:=[(0x55555555,6,[3,2,1,4],false),(0xaaaaaaaa,4,[1,2,3,4],false),(0x33333333,6,[3,2,0,4],false),(0xcccccccc,4,[0,2,3,4],false),(0xf0f0f0f,7,[4,0,1,3],false),(0xff00ff,6,[0,1,2,4],false),(0xffff,7,[0,1,3,2],true),(0xffff0000,5,[0,1,2,3],false)]
def n41z1:List SliceD:=[(0x22222222,3,[3,2,4],false),(0xa5a5a5a5,6,[1,0,3,4],false),(0xaa00aa,3,[1,2,4],false),(0xc3c3c3c3,6,[0,1,3,4],false),(0xf0f,6,[0,1,3],false)]
def n41Z:List SliceD:=(n41z0 ++ n41z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok:AA n41R n41T n41Z :=
  (zAppend (show AA n41R n41T n41z0 from zCons (mkMap (m:=0x83470) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86431) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x83407) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x86413) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x28064) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x80653) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6843) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n22B n22L (by decide +kernel)) (zNil))))))))) (show AA n41R n41T n41z1 from zCons (mkMap (m:=0x63401) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x60431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86442) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n12B n12L (by decide +kernel)) (zNil)))))))
def n41C:=(IC 32 (IC 16 (BC (JC 64 16 0x4769888694006b85aa168859e166859616486047851a14585121)) (BC (JC 128 16 0x2162428aca2591123916a4544828e08851714590aa4569446104ca86561748225040b4a2a2))) (IC 16 (BC (JC 128 16 0x611242ca3d15145b2a28769451a8a8a351c94122a2229245668088f21651a8e0a051512381)) (IC 16 (BC (JC 128 16 0x656944d6ca891505940676944d2ca89048a0b1432286062c85947a3228966451e8e8a15a9138)) (BC (JC 64 7 0x8a942061d0728d468a39162856b8a35122)))))
def n41X:=cutIndex n41Z n41C
def n41t:Tabs:=((Index.flatten n41C).map (mkCut true n41Z),[],[[],[0]],[1,2,5,6,7,8,12,13,14,15,17,18],[0,3,4,9,10,11,16,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp:TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg:Cf n41R n41T n41E n41t 71 12 20 n41X:=AC n41B n41tp (AB _ _) (by decide +kernel)
def n41w:Code:=K 49 0x1f8531bc99158 512 455 [0x167053ba8ec31559acb01a8cbed352a5c18be3117852a69da0cceeb68]
def n41h:Code:=K 143 0x7b69913bc9939327c98c9c98f249d49f8918 128 585 [0x8e909c28301f3b6ee008c3ed99b262c15a9509d3213a68c951e2c5080a0c0468b11fb44a88f1b121deb96a5891c22350141cb56040c0a1bc5c5dd10466152f]
def n41d3:=F Wd 357 (Y n41w 373 512 [0x49e06f06a7a4f1f])
def n41x3:=(B n41d3)
def n41d4:=F Wd 357 (Y n41w 373 512 [0x4b0d734babe5697819785193efdd6b93d2d7065e4df])
def n41x4:=(B n41d4)
def n41d5:=F Wd 357 (Y n41w 373 512 [0x12f0afd3ae2ad2fbf2f470c02cfb93d3ae4df])
def n41x5:=(B n41d5)
def n41d6:=F Wd 357 (Y n41w 373 512 [0x4be578cbc00dacb734e5b9ab4e01cfb93d396e0a])
def n41x6:=(B n41d6)
def n41d7:=F Wd 357 (Y n41w 373 512 [0x4c65fce57dc])
def n41x7:=(B n41d7)
def n41d8:=F Wd 357 (Y n41w 373 512 [0x272dc])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L:Lo n41R n41T 9:=by
  have f3:=S n41cfg (nx:=B []) (nl:=0) (Z n41T 2) rfl rfl
  have q3:L n41T 3 n41d3:=(f3 n41d3 (U 2 512 []) (by decide +kernel))
  have e3:3 = n41d3.length:=by decide +kernel
  have f4:=S n41cfg (nx:=n41x3) q3 e3 rfl
  have q4:L n41T 4 n41d4:=(f4 n41d4 (U 128 73 [0x91249c98f1e547]) (by decide +kernel))
  have e4:8 = n41d4.length:=by decide +kernel
  have f5:=S n41cfg (nx:=n41x4) q4 e4 rfl
  have q5:L n41T 5 n41d5:=(f5 n41d5 (U 128 73 [0x3460c2232a959a489932830a0e2834a0e992c9122470d983130c1a332a398532915246a244e9c890c79f211c9]) (by decide +kernel))
  have e5:7 = n41d5.length:=by decide +kernel
  have f6:=S n41cfg (nx:=n41x5) q5 e5 rfl
  have q6:L n41T 6 n41d6:=(f6 n41d6 (Y n41h 71 128 [0x2980869787010d8511257a2623fc9fc5f36eed9b7688898e5df14d90843bd21a421085247d5d86e9b72e6c179a6b7b66981cb9046f534d58a2aed7a9d6da6d45,0x10af0c93e8bd96124cdff2486b6e6f7002e6f34cfdd148a45211b8c846ead420618d4d461b57541555431455f3eb430d48dd6b572bfe22222222629a65fd38444,0xc494c30c3296978c9bd6eb3d697e72c9c3964cc93b5a6fd8930c8836279724ecb25654285e4bbc8f98d9605]) (by decide +kernel))
  have e6:7 = n41d6.length:=by decide +kernel
  have f7:=S n41cfg (nx:=n41x6) q6 e6 rfl
  have q7:L n41T 7 n41d7:=(f7 n41d7 (Y n41h 71 128 [0x3c7dddc44444466753ccfbdef6eeeeeeec3bdef7a1deb47fe597fbf5aae4fdc8fbbbaabbef7bdb46337e36bbbbbb3fc3ef7bdb19d4f3b5dddddc76a713333333,0x81ce739c0e739ce68bc444445444544444444739cf2bde47ccbfde3e7bba67f711111ce739cfd75ee]) (by decide +kernel))
  have e7:2 = n41d7.length:=by decide +kernel
  have f8:=S n41cfg (nx:=n41x7) q7 e7 rfl
  have q8:L n41T 8 n41d8:=(f8 n41d8 (Y n41h 71 128 [0x800055555555000074657f5555000071c8feaaaa89c7f3]) (by decide +kernel))
  exact AE n41B q8 (by decide +kernel)
def n42T:=0x3d603d603d603d6
def n42R:List Nat:=[0,1,2,3]
def n42E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n42B:Bp n42T n42R n42E:=by decide +kernel
def n42z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,3,2],false),(0x3333,4,[0,3,2],false),(0xf0f,4,[0,3,1],false),(0xff,6,[0,1,2],true)]
def n42Z:List SliceD:=n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok:AA n42R n42T n42Z :=
  (show AA n42R n42T n42z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4631) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x643) n12B n12L (by decide +kernel)) (zNil))))))
def n42C:=(BC (JC 64 6 0x45860610200))
def n42X:=cutIndex n42Z n42C
def n42t:Tabs:=((Index.flatten n42C).map (mkCut true n42Z),[],[],[1,2,4,6,7,8,9],[0,3,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp:TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg:Cf n42R n42T n42E n42t 6 7 9 n42X:=AC n42B n42tp (AB _ _) (by decide +kernel)
def n42w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n42d6:=F Wd 357 (Y n42w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L:Lo n42R n42T 7:=by
  have f6:=S n42cfg (nx:=B []) (nl:=0) (Z n42T 5) rfl rfl
  have q6:L n42T 6 n42d6:=(f6 n42d6 (U 8 170 [0x238e289aa8c108608408]) (by decide +kernel))
  exact AE n42B q6 (by decide +kernel)
def n43T:=0xef33e000ef33e
def n43R:List Nat:=[0,1,2,3,4]
def n43E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
theorem n43B:Bp n43T n43R n43E:=by decide +kernel
def n43z0:List SliceD:=[(0x55555555,7,[1,2,3,4],false)]
def n43Z:List SliceD:=n43z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok:AA n43R n43T n43Z :=
  (show AA n43R n43T n43z0 from zCons (mkMap (m:=0x86420) n20B n20L (by decide +kernel)) (zNil))
def n43C:=(IC 16 (BC (JC 16 16 0x4614514416316216116014314214114012312212112010)) (BC (JC 16 9 0x6b16a1691681671661651641471)))
def n43X:=cutIndex n43Z n43C
def n43t:Tabs:=((Index.flatten n43C).map (mkCut true n43Z),[],[],[1,2,3,4,5,8,9,12,13,14,15,17,18,19],[0,6,7,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp:TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg:Cf n43R n43T n43E n43t 25 14 18 n43X:=AC n43B n43tp (AB _ _) (by decide +kernel)
def n43w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n43h:Code:=K 51 0x7e4c9c993c4c8 32 819 [0x25183dcd62d4941cc520c41ce2f6ad260]
def n43d7:=F Wd 357 (Y n43w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L:Lo n43R n43T 8:=by
  have f7:=S n43cfg (nx:=B []) (nl:=0) (Z n43T 6) rfl rfl
  have q7:L n43T 7 n43d7:=(f7 n43d7 (Y n43h 25 32 [0x1a9729887f7ef3f75e71fb6eb2f34e30fd7400000]) (by decide +kernel))
  exact AE n43B q7 (by decide +kernel)
def n44T:=0x7b607b607b607b6
def n44R:List Nat:=[0,1,2,3]
def n44E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
theorem n44B:Bp n44T n44R n44E:=by decide +kernel
def n44z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[0,3,2],false),(0xf0f,4,[1,3,0],true),(0xff,6,[0,1,2],true),(0xaa55,6,[0,1,2],false),(0xcc33,4,[0,2,1],false)]
def n44z1:List SliceD:=[(0xf00f,4,[0,1,2],false)]
def n44Z:List SliceD:=(n44z0 ++ n44z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok:AA n44R n44T n44Z :=
  (zAppend (show AA n44R n44T n44z0 from zCons (mkMap (m:=0x4620) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6431) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4613) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4027) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x652) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x6462) n4B n4L (by decide +kernel)) (zNil))))))))) (show AA n44R n44T n44z1 from zCons (mkMap (m:=0x6642) n6B n6L (by decide +kernel)) (zNil)))
def n44C:=(IC 32 (IC 16 (BC (JC 128 16 0x6b2154428ca8420902a2041548a44814b4902a5082a4c4040e0800)) (BC (JC 64 16 0x2345a9148f22342a88f14223a9048ea2341a889921048e96923a88a96922a8869464585192))) (IC 16 (BC (JC 64 16 0x6146a98d16a44a58512a43a59906a46a51b16345c916945c7042a51d940a5148ea)) (BC (JC 64 4 0x47a5851ea6146c8861))))
def n44X:=cutIndex n44Z n44C
def n44t:Tabs:=((Index.flatten n44C).map (mkCut true n44Z),[],[[]],[1,2,4,5,7,8,9,10],[0,3,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp:TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg:Cf n44R n44T n44E n44t 52 8 8 n44X:=AC n44B n44tp (AB _ _) (by decide +kernel)
def n44w:Code:=K 89 0x1d9a89f645c993e4c9938a4 512 455 [0x101b344e6424a7d0a752f619b2210d84be2d11d6c35974b54ca3d1a803b1c4de59291245a1199bb954a3441cece22155d6ca9d]
def n44h:Code:=K 105 0x1eb53896c9c91b3b932793264e0 64 682 [0x334626260f314233d17cadae14d2102a660051ca8f1beaa279647de75c6da64e2eeb20430556441]
def n44d3:=F Wd 357 (Y n44w 373 512 [0x11d97e0ede2])
def n44x3:=(B n44d3)
def n44d4:=F Wd 357 (Y n44w 373 512 [0x46be60edf726376a709e6ecd7d21f1e2267c8c6957c834cf91f52d97fe83e44d4d5c88507ceef22b79f2377965bb6ff4507c81a])
def n44x4:=(B n44d4)
def n44d5:=F Wd 357 (Y n44w 373 512 [0x1bcca97f36c6ecdd6cb75de755e759ee95ecc7757cd36ef32b7791425e61a55f3ca5e432978ba957ceedb8fa55f20ea5e44297aa4aaf914e5b723779fb77914e2])
def n44x5:=(B n44d5)
def n44d6:=F Wd 357 (Y n44w 373 512 [0x36ceabe95ea8eef24c25e4234bc8e52f21ea5e47d2f236a5e42d4bc8a72f222])
def n44x6:=(B n44d6)
def n44d7:=F Wd 357 ((U 512 56 [0x97c05869d]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L:Lo n44R n44T 8:=by
  have f3:=S n44cfg (nx:=B []) (nl:=0) (Z n44T 2) rfl rfl
  have q3:L n44T 3 n44d3:=(f3 n44d3 (U 2 512 []) (by decide +kernel))
  have e3:2 = n44d3.length:=by decide +kernel
  have f4:=S n44cfg (nx:=n44x3) q3 e3 rfl
  have q4:L n44T 4 n44d4:=(f4 n44d4 (U 64 85 [0x175cd28ad410575f4d504220410973410b5143111d175ca5d75ea8a7d1e5d85d8]) (by decide +kernel))
  have e4:19 = n44d4.length:=by decide +kernel
  have f5:=S n44cfg (nx:=n44x4) q4 e4 rfl
  have q5:L n44T 5 n44d5:=(f5 n44d5 (Y n44h 52 128 [0x916c3231e62fae3fb5ee105ad71f8f0ef8eeae8f6144194b6f00c6170acf06d32ddb5ad6c1a6439304d6c209cdba41784ab691a4a9509090b937b5c5c32c8c39,0x103ffff0582c16095555558ec75531d4a4527d6faa72576d77db57c95d05d9dbfffd555f50000055d4aeb75294a796a546b5495bd4a57fa94a508944b396b6f2c,0x2a4380030eaaab46c4c5a01106262ce6f7a3e3e3d71f1af1ec63655552b7495f5971e8892bff8017ca53fafa77d0a3b37d3be9ffffab656d76cafa76451c5dc,0x157ffab657fffedb6db2aaaaabbb69712e0591e60045b0be627ceee6f38d77cccf333ce1f149f888c8c001edf650adfdf137b837c40039c5df797470f0fa8787,0x3ffff9595bd5b2afa77d3]) (by decide +kernel))
  have e5:25 = n44d5.length:=by decide +kernel
  have f6:=S n44cfg (nx:=n44x5) q5 e5 rfl
  have q6:L n44T 6 n44d6:=(f6 n44d6 (Y n44h 52 128 [0x154555d2a8eafab16d5caac3f87e0430f000870e1c3f696defc07161ad0049b860180040836272fe5fcb972e5ed2db5fabc97d555adaabad2ac65c9573a8ae555,0x7fd12244880007761744a2bb76b6bcbba282eb4012ad1007811ac05707fffe31e1b003838383ffff9b1adb03ed80db40b76da65c2bd9c8e8e8e8f91cd8c6155,0x22627fffeaaabeaaba544d5f57b62acbbcaaad3d3d3d3814e000ad3aaafed5545d2b4eafab1ed5155ffff93939393ffffbb77d7fd6eddd7ffc9fffaa7efde7e7,0x1877edee45fdf3b9eefffffafabcbbb77f6b1b1b1b1ecc7b6d6d9cdedbf6319c59b0addbb76e800a2ffff8000786805303000a6a6a6a7fffe000912c4ffff1313,0x1d81edb581f83f03033636db07803060c1bebced9dedae45fbbb36c6af9f3e7beb3e7fcfeae7cf9f3e7565f5c]) (by decide +kernel))
  have e6:12 = n44d6.length:=by decide +kernel
  have f7:=S n44cfg (nx:=n44x6) q6 e6 rfl
  have q7:L n44T 7 n44d7:=(f7 n44d7 (U 64 85 [0x1c71c71c71c7df5ffc1c71c7e74fbbe36f7a]) (by decide +kernel))
  exact AE n44B q7 (by decide +kernel)
def n45T:=0x3ae03ae03ae03ae
def n45R:List Nat:=[0,1,2,3]
def n45E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n45B:Bp n45T n45R n45E:=by decide +kernel
def n45z0:List SliceD:=[(0x5555,4,[1,3,2],false),(0x3333,3,[0,3,2],false),(0xf0f,4,[3,0,1],true),(0xaa55,4,[0,1,2],false)]
def n45Z:List SliceD:=n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok:AA n45R n45T n45Z :=
  (show AA n45R n45T n45z0 from zCons (mkMap (m:=0x4620) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2074) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2642) n6B n6L (by decide +kernel)) (zNil)))))
def n45C:=(BC (JC 32 5 0x184408620))
def n45X:=cutIndex n45Z n45C
def n45t:Tabs:=((Index.flatten n45C).map (mkCut true n45Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp:TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg:Cf n45R n45T n45E n45t 5 7 9 n45X:=AC n45B n45tp (AB _ _) (by decide +kernel)
def n45w:Code:=K 19 0x7c8a4 512 455 [0x28f412e0c2029db2dd65ec3]
def n45d3:=F Wd 357 ((U 512 56 [0x97b0d3a30]).take 4)
def n45x3:=(B n45d3)
def n45d4:=F Wd 357 (Y n45w 373 512 [0x5f327f32cccb7])
def n45x4:=(B n45d4)
def n45d5:=F Wd 357 (Y n45w 373 512 [0x665])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L:Lo n45R n45T 6:=by
  have f3:=S n45cfg (nx:=B []) (nl:=0) (Z n45T 2) rfl rfl
  have q3:L n45T 3 n45d3:=(f3 n45d3 (U 2 512 []) (by decide +kernel))
  have e3:1 = n45d3.length:=by decide +kernel
  have f4:=S n45cfg (nx:=n45x3) q3 e3 rfl
  have q4:L n45T 4 n45d4:=(f4 n45d4 (U 8 170 [0x9a84]) (by decide +kernel))
  have e4:3 = n45d4.length:=by decide +kernel
  have f5:=S n45cfg (nx:=n45x4) q4 e4 rfl
  have q5:L n45T 5 n45d5:=(f5 n45d5 (U 8 170 [0x492af34924801c0000000]) (by decide +kernel))
  exact AE n45B q5 (by decide +kernel)
def n46T:=0x3d403d403d403d4
def n46R:List Nat:=[0,1,2,3]
def n46E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,0,8)]
theorem n46B:Bp n46T n46R n46E:=by decide +kernel
def n46z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,5,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xf0f,4,[3,0,1],false),(0xff,4,[1,2,0],false)]
def n46Z:List SliceD:=n46z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok:AA n46R n46T n46Z :=
  (show AA n46R n46T n46z0 from zCons (mkMap (m:=0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x426) n2B n2L (by decide +kernel)) (zNil))))))
def n46C:=(BC (JC 64 16 0x654029844450808d96a23488d1010c94225049232488921248))
def n46X:=cutIndex n46Z n46C
def n46t:Tabs:=((Index.flatten n46C).map (mkCut true n46Z),[],[[],[1]],[2,4,6,7,8,9],[0,1,3,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp:TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg:Cf n46R n46T n46E n46t 16 6 10 n46X:=AC n46B n46tp (AB _ _) (by decide +kernel)
def n46w:Code:=K 33 0x1cf264e14 512 455 [0x10161dd6d167a853a8f164a0c0320f8ecbeca9d]
def n46h:Code:=K 33 0x1de4c8a98 32 819 [0xb7b549314620c1c8230e0]
def n46d3:=F Wd 357 ((U 512 56 [0x97c5a02c3]).take 4)
def n46x3:=(B n46d3)
def n46d4:=F Wd 357 (Y n46w 373 512 [0x1d61b4dbb121ec5976399761990f69])
def n46x4:=(B n46d4)
def n46d5:=F Wd 357 (Y n46w 373 512 [0x2acec3d89769])
def n46x5:=(B n46d5)
def n46d6:=F Wd 357 (Y n46w 373 512 [0xdd8])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L:Lo n46R n46T 7:=by
  have f3:=S n46cfg (nx:=B []) (nl:=0) (Z n46T 2) rfl rfl
  have q3:L n46T 3 n46d3:=(f3 n46d3 (U 16 128 [0x9]) (by decide +kernel))
  have e3:1 = n46d3.length:=by decide +kernel
  have f4:=S n46cfg (nx:=n46x3) q3 e3 rfl
  have q4:L n46T 4 n46d4:=(f4 n46d4 (U 32 102 [0x3d803b4003a207]) (by decide +kernel))
  have e4:6 = n46d4.length:=by decide +kernel
  have f5:=S n46cfg (nx:=n46x4) q4 e4 rfl
  have q5:L n46T 5 n46d5:=(f5 n46d5 (Y n46h 16 32 [0xe572b34b3f5fdfedd020787c6d2f9adc2f6eccb9db68530c314e99999ffffffdb8c2c40492492]) (by decide +kernel))
  have e5:3 = n46d5.length:=by decide +kernel
  have f6:=S n46cfg (nx:=n46x5) q5 e5 rfl
  have q6:L n46T 6 n46d6:=(f6 n46d6 (Y n46h 16 32 [0xf9adff4af9d1b885000000]) (by decide +kernel))
  exact AE n46B q6 (by decide +kernel)
def n47T:=0xf7370000f7370
def n47R:List Nat:=[0,1,2,3,4]
def n47E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n47B:Bp n47T n47R n47E:=by decide +kernel
def n47z0:List SliceD:=[(0x55555555,6,[1,2,3,4],false),(0xaa55aa55,6,[2,1,4,0],false),(0x55aa55aa,7,[1,0,2,4],false),(0xc3c3c3c3,6,[3,0,4,1],false)]
def n47Z:List SliceD:=n47z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47Z_ok:AA n47R n47T n47Z :=
  (show AA n47R n47T n47z0 from zCons (mkMap (m:=0x86420) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x68248) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x84625) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x62884) n13B n13L (by decide +kernel)) (zNil)))))
def n47C:=(IC 16 (BC (JC 32 16 0x470a305142881630b105842c01430a105042801c22108640)) (BC (JC 16 8 0x6b16a1691681671661651641)))
def n47X:=cutIndex n47Z n47C
def n47t:Tabs:=((Index.flatten n47C).map (mkCut true n47Z),[],[],[4,5,6,8,9,12,13,14,16,17,18,19],[0,1,2,3,7,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47tp:TabsP true n47R n47T n47t :=
  mkTabsP (cutsGood n47Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47cfg:Cf n47R n47T n47E n47t 24 12 20 n47X:=AC n47B n47tp (AB _ _) (by decide +kernel)
def n47w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n47h:Code:=K 49 0x1f9327264f130 32 819 [0x1c5ed5a4e518398b41cc523daa48860]
def n47d6:=F Wd 357 (Y n47w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n47L:Lo n47R n47T 7:=by
  have f6:=S n47cfg (nx:=B []) (nl:=0) (Z n47T 5) rfl rfl
  have q6:L n47T 6 n47d6:=(f6 n47d6 (Y n47h 24 32 [0x1bcfdd79c7edb6b6bad4bcca5ce538c3f5d11110129fff000]) (by decide +kernel))
  exact AE n47B q6 (by decide +kernel)
def n48T:=0xf66ee000f66ee
def n48R:List Nat:=[0,1,2,3,4]
def n48E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,3,11),(4,0,16)]
theorem n48B:Bp n48T n48R n48E:=by decide +kernel
def n48z0:List SliceD:=[(0xf0f0f0f,6,[0,4,1,3],true),(0xf000f00,4,[0,1,4],false),(0xf0f,4,[0,3,1],true),(0xa5a5a5a5,8,[1,0,3,4],false),(0xaa55aa55,6,[1,2,0,4],false),(0xcc33cc33,6,[0,2,1,4],false)]
def n48Z:List SliceD:=n48z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48Z_ok:AA n48R n48T n48Z :=
  (show AA n48R n48T n48z0 from zCons (mkMap (m:=0x49063) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x5063) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86424) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86462) n13B n13L (by decide +kernel)) (zNil)))))))
def n48C:=(IC 16 (BC (JC 64 16 0x4565899616501966659594084464899236485920668800)) (BC (JC 32 2 0x1ab2cf9)))
def n48X:=cutIndex n48Z n48C
def n48t:Tabs:=((Index.flatten n48C).map (mkCut true n48Z),[],[],[1,2,3,5,6,7,9,10,13,14,16,17,18,19],[0,4,8,11,12,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48tp:TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48cfg:Cf n48R n48T n48E n48t 18 14 18 n48X:=AC n48B n48tp (AB _ _) (by decide +kernel)
def n48w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n48h:Code:=K 37 0x1ec9c93928 32 819 [0x260f61cc520dcd5a84144a20]
def n48d7:=F Wd 357 (Y n48w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n48L:Lo n48R n48T 8:=by
  have f7:=S n48cfg (nx:=B []) (nl:=0) (Z n48T 6) rfl rfl
  have q7:L n48T 7 n48d7:=(f7 n48d7 (Y n48h 18 32 [0xc867f7005cf9cc63fad6670fef5adf296470edbacb]) (by decide +kernel))
  exact AE n48B q7 (by decide +kernel)
def n49T:=0x7ae07ae07ae07ae
def n49R:List Nat:=[0,1,2,3]
def n49E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n49B:Bp n49T n49R n49E:=by decide +kernel
def n49z0:List SliceD:=[(0xf0f,5,[1,3,0],true)]
def n49Z:List SliceD:=n49z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49Z_ok:AA n49R n49T n49Z :=
  (show AA n49R n49T n49z0 from zCons (mkMap (m:=0x4027) n23B n23L (by decide +kernel)) (zNil))
def n49C:=(BC (JC 16 13 0x2312212112014614714514414214314114010))
def n49X:=cutIndex n49Z n49C
def n49t:Tabs:=((Index.flatten n49C).map (mkCut true n49Z),[],[],[1,2,3,5,7,8,9,10],[0,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49tp:TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49cfg:Cf n49R n49T n49E n49t 13 8 8 n49X:=AC n49B n49tp (AB _ _) (by decide +kernel)
def n49w:Code:=K 9 0x1c4 512 455 [0xc34edd65f01]
def n49d5:=F Wd 357 (Y n49w 373 512 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n49L:Lo n49R n49T 6:=by
  have f5:=S n49cfg (nx:=B []) (nl:=0) (Z n49T 4) rfl rfl
  have q5:L n49T 5 n49d5:=(f5 n49d5 (U 16 128 [0xcba9000000876500004321]) (by decide +kernel))
  exact AE n49B q5 (by decide +kernel)
def n50T:=0x2fccee002fccee
def n50R:List Nat:=[0,1,2,3,4]
def n50E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n50B:Bp n50T n50R n50E:=by decide +kernel
def n50z0:List SliceD:=[(0xa5a5a5a5,6,[1,0,3,4],false)]
def n50Z:List SliceD:=n50z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50Z_ok:AA n50R n50T n50Z :=
  (show AA n50R n50T n50z0 from zCons (mkMap (m:=0x86424) n49B n49L (by decide +kernel)) (zNil))
def n50C:=(BC (JC 16 6 0x671641461451231211))
def n50X:=cutIndex n50Z n50C
def n50t:Tabs:=((Index.flatten n50C).map (mkCut true n50Z),[],[],[1,2,3,5,6,7,10,11,14,15,16,17,18,19,21],[0,4,8,9,12,13,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50tp:TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50cfg:Cf n50R n50T n50E n50t 6 15 17 n50X:=AC n50B n50tp (AB _ _) (by decide +kernel)
def n50w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n50d5:=F Wd 357 (Y n50w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n50L:Lo n50R n50T 6:=by
  have f5:=S n50cfg (nx:=B []) (nl:=0) (Z n50T 4) rfl rfl
  have q5:L n50T 5 n50d5:=(f5 n50d5 (U 8 170 [0xb1a688]) (by decide +kernel))
  exact AE n50B q5 (by decide +kernel)
def n51T:=0x16ee160016ee16
def n51R:List Nat:=[0,1,2,3,4]
def n51E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,3,11),(4,9,25)]
theorem n51B:Bp n51T n51R n51E:=by decide +kernel
def n51z0:List SliceD:=[(0x55555555,6,[2,4,1,3],false),(0xaaaaaaaa,4,[1,3,2,4],false),(0x33333333,6,[2,4,0,3],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff,6,[0,1,2],false),(0xffff,7,[2,0,1,3],true),(0xffff0000,7,[0,1,2,3],false)]
def n51z1:List SliceD:=[(0x50505050,4,[1,4,3],false),(0xaa55aa55,6,[1,2,0,4],false),(0x30303030,4,[0,4,3],false),(0xf00ff00f,6,[0,1,2,4],false)]
def n51Z:List SliceD:=(n51z0 ++ n51z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51Z_ok:AA n51R n51T n51Z :=
  (zAppend (show AA n51R n51T n51z0 from zCons (mkMap (m:=0x48370) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x84631) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x48307) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x86053) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x83164) n33B n33L (by decide +kernel)) (zCons (mkMap (m:=0x642) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x8364) n42B n42L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n39B n39L (by decide +kernel)) (zNil))))))))) (show AA n51R n51T n51z1 from zCons (mkMap (m:=0x46130) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x46103) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x86653) n21B n21L (by decide +kernel)) (zNil))))))
def n51C:=(IC 16 (BC (JC 128 16 0x4020c10998042a68100044c48d890b147628cc5158b0)) (BC (JC 128 8 0x417361054a0917042e6428)))
def n51X:=cutIndex n51Z n51C
def n51t:Tabs:=((Index.flatten n51C).map (mkCut true n51Z),[],[[],[0]],[1,2,4,9,10,11,13,14,15,17,18,20],[0,3,5,6,7,8,12,16,19,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51tp:TabsP true n51R n51T n51t :=
  mkTabsP (cutsGood n51Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51cfg:Cf n51R n51T n51E n51t 24 12 20 n51X:=AC n51B n51tp (AB _ _) (by decide +kernel)
def n51w:Code:=K 17 0x1cc98 512 455 [0x12f80dd6cf137730d3b51]
def n51h:Code:=K 49 0x1e764e498d868 32 819 [0x426f6ac4c518a7262d4dc3a8123e07]
def n51d7:=F Wd 357 (Y n51w 373 512 [0x4f2d4ec72])
def n51x7:=(B n51d7)
def n51d8:=F Wd 357 (Y n51w 373 512 [0x4ef2])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n51L:Lo n51R n51T 9:=by
  have f7:=S n51cfg (nx:=B []) (nl:=0) (Z n51T 6) rfl rfl
  have q7:L n51T 7 n51d7:=(f7 n51d7 (Y n51h 24 32 [0xedb765ecbdd396a9cbba5ad2edb006f59a000076045924924a63cc69e7e6591649ff246d518c6a90f73a4e95dcc925ddc6eeeee9bb856124803003b07ab1c000,0x3b6f6dbf6db7e5ba9baaa2adb6dddadd1ac]) (by decide +kernel))
  have e7:2 = n51d7.length:=by decide +kernel
  have f8:=S n51cfg (nx:=n51x7) q7 e7 rfl
  have q8:L n51T 8 n51d8:=(f8 n51d8 (U 32 102 [0x4c0000000002106c20d00000822086a3680000081e0769f2741f07]) (by decide +kernel))
  exact AE n51B q8 (by decide +kernel)
def n52T:=0x2fdd66002fdd66
def n52R:List Nat:=[0,1,2,3,4]
def n52E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
theorem n52B:Bp n52T n52R n52E:=by decide +kernel
def n52z0:List SliceD:=[(0x55555555,5,[1,3,2,4],false),(0xaaaaaaaa,6,[2,1,4,3],false),(0x33333333,6,[2,0,4,3],false),(0xcccccccc,5,[0,3,2,4],false),(0xf0f0f0f,7,[0,1,4,3],true),(0xf0f0f0f0,7,[0,1,3,4],false),(0xff00ff,6,[0,1,4,2],true),(0xf0f,6,[0,1,3],true)]
def n52z1:List SliceD:=[(0x11111111,4,[3,2,4],false),(0x550055,3,[1,4,2],false),(0xaaaa5555,6,[2,3,1,0],true),(0xcccc3333,6,[0,2,3,1],false),(0xaa0055,4,[0,2,1],true),(0xf00000f,4,[0,1,3],false)]
def n52Z:List SliceD:=(n52z0 ++ n52z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52Z_ok:AA n52R n52T n52Z :=
  (zAppend (show AA n52R n52T n52z0 from zCons (mkMap (m:=0x84620) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x68251) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x68204) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x84613) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x69052) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x60952) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x6043) n12B n12L (by decide +kernel)) (zNil))))))))) (show AA n52R n52T n52z1 from zCons (mkMap (m:=0x62400) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x40620) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x94369) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x30563) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x66042) n6B n6L (by decide +kernel)) (zNil))))))))
def n52C:=(IC 32 (IC 16 (BC (JC 64 16 0xa08a921067859a1658592163858a16185821228486120860)) (BC (JC 128 16 0xc0d244ea44791228d22451244a8c43b0a28d2144ca463c81141332266120181131))) (IC 16 (BC (JC 128 16 0x651284a6021396622e2846912a4522c36624899449122461244e6c68)) (BC (JC 64 2 0x45e5169))))
def n52X:=cutIndex n52Z n52C
def n52t:Tabs:=((Index.flatten n52C).map (mkCut true n52Z),[],[[]],[1,2,5,6,8,10,11,12,14,15,16,17,18,19,21],[0,3,4,7,9,13,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52tp:TabsP true n52R n52T n52t :=
  mkTabsP (cutsGood n52Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52cfg:Cf n52R n52T n52E n52t 50 15 17 n52X:=AC n52B n52tp (AB _ _) (by decide +kernel)
def n52w:Code:=K 29 0x1c9c7264 512 455 [0x4be02c34ed96a951bada6bd479b124360f]
def n52h:Code:=K 101 0x1fd9393279264f1315c4c9d868 64 682 [0x1bb207de75c6175542c81c4081c2ea668564cab6ba273f201917189a392303246be58d192a40d]
def n52d5:=F Wd 357 (Y n52w 373 512 [0x68ddd3cddd30])
def n52x5:=(B n52d5)
def n52d6:=F Wd 357 (Y n52w 373 512 [0x2cc58ee9])
def n52x6:=(B n52d6)
def n52d7:=F Wd 357 (Y n52w 373 512 [0x144ee9e5dd28e5dd20])
def n52x7:=(B n52d7)
def n52d8:=F Wd 357 (Y n52w 373 512 [0xaee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n52L:Lo n52R n52T 9:=by
  have f5:=S n52cfg (nx:=B []) (nl:=0) (Z n52T 4) rfl rfl
  have q5:L n52T 5 n52d5:=(f5 n52d5 (U 64 85 [0xa24a24]) (by decide +kernel))
  have e5:2 = n52d5.length:=by decide +kernel
  have f6:=S n52cfg (nx:=n52x5) q5 e5 rfl
  have q6:L n52T 6 n52d6:=(f6 n52d6 (U 64 85 [0xca5ce5a249249249249289248e68e79679d99e59249248e68e39528e38e59249248e48e381f79d49c69b6c06c03da6c06da59960a5c84164931d51544d0]) (by decide +kernel))
  have e6:2 = n52d6.length:=by decide +kernel
  have f7:=S n52cfg (nx:=n52x6) q6 e6 rfl
  have q7:L n52T 7 n52d7:=(f7 n52d7 (Y n52h 50 64 [0x3b98e8f763f5137721f512ee66653c839b9b7806f509245fdddddddc5fdcdebb7ae925dddc3400124125dddc340029b9fbbfddde30afbbbbaf96beecf56bbbd2,0x111b111b1111af115559aaa8fa495248444766fb371b6cc6db34921111da6bb2aa3223203999999990732aab35522acd493332340009a0024ccc80000a294ddcf,0x31f3639ce749a492bbaaf11111]) (by decide +kernel))
  have e7:3 = n52d7.length:=by decide +kernel
  have f8:=S n52cfg (nx:=n52x7) q7 e7 rfl
  have q8:L n52T 8 n52d8:=(f8 n52d8 (Y n52h 50 64 [0x345449eeeeeeeed3ddd168a9741d5ddd8a0a2c870aeeec66385]) (by decide +kernel))
  exact AE n52B q8 (by decide +kernel)
def n53T:=0x2f6666002f6666
def n53R:List Nat:=[0,1,2,3,4]
def n53E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,16,20),(3,16,24),(4,0,16)]
theorem n53B:Bp n53T n53R n53E:=by decide +kernel
def n53z0:List SliceD:=[(0x55555555,4,[2,4,3,1],false),(0xaaaaaaaa,4,[3,4,2,1],false),(0x33333333,4,[3,4,2,0],false),(0xcccccccc,4,[2,4,3,0],false),(0xf0f0f0f,6,[0,1,4,3],false),(0xf0f0f0f0,6,[0,3,1,4],false),(0xff00ff,6,[0,1,4,2],true),(0xf000f00,4,[0,1,4],false)]
def n53z1:List SliceD:=[(0xa5a5a5a5,6,[0,1,4,3],false),(0xaa55aa55,6,[1,2,0,4],false),(0xaaaa5555,5,[2,0,3,1],false),(0xc3c3c3c3,6,[0,3,1,4],false),(0xcc33cc33,6,[2,0,4,1],false),(0xcccc3333,4,[2,1,3,0],false)]
def n53Z:List SliceD:=(n53z0 ++ n53z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53Z_ok:AA n53R n53T n53Z :=
  (zAppend (show AA n53R n53T n53z0 from zCons (mkMap (m:=0x56390) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x53681) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x53609) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x56318) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x68042) n38B n38L (by decide +kernel)) (zCons (mkMap (m:=0x84162) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x60952) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x61042) n6B n6L (by decide +kernel)) (zNil))))))))) (show AA n53R n53T n53z1 from zCons (mkMap (m:=0x68242) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86426) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x56395) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x84662) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x68284) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x56359) n10B n10L (by decide +kernel)) (zNil))))))))
def n53C:=(IC 48 (IC 16 (BC (JC 128 16 0x46628ac5118b0b086c5098a0b14063208d89131216240c5ae4b449)) (IC 16 (BC (JC 128 16 0x511882aa0511910a11080a4810908e40550c86ca835d98d405480023b1)) (BC (JC 128 16 0x2322444644c8888d12121aa8a22650a86ca09119449132438244860212941531e82a9c3459)))) (IC 16 (BC (JC 128 16 0x6152d325060a0a1605280850d491a16ac281059ecb5416ab26186ca1a12a)) (IC 16 (BC (JC 128 16 0x82444504d0aa05a1540a22263528686298d54321a28963550a8689a90b54942828485894b3a9)) (BC (JC 128 11 0xd6a51d0e04642d4a5a54b4d94542d0a5110e8)))))
def n53X:=cutIndex n53Z n53C
def n53t:Tabs:=((Index.flatten n53C).map (mkCut true n53Z),[],[[]],[1,2,5,6,9,10,13,14,16,17,18,19,21],[0,3,4,7,8,11,12,15,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53tp:TabsP true n53R n53T n53t :=
  mkTabsP (cutsGood n53Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53cfg:Cf n53R n53T n53E n53t 91 13 19 n53X:=AC n53B n53tp (AB _ _) (by decide +kernel)
def n53w:Code:=K 71 0x77930ba91be264e4c4 512 455 [0x80d5cd8ee612711049b2d44344bbad52cf58b330da2b1b455aaae973b4912863c1841005025aa5e9d]
def n53h:Code:=K 183 0x7f9324a8e5927d64b9325e4c9c993f24c9c993919e2658 128 585 [0xaf425425c80e01643c90ea6f2d9b1619ab40e10615100ac54a5450cd992e4c8890df257aedd3970d98b05eb562b508d11e3464b93ad567ce8f1a0bf6ecd3a6485202a527e2913074b101a284850602d59]
def n53d4:=F Wd 357 (Y n53w 373 512 [0x9367b266ace59dfab0df2a9b5dd75580de050fc390dfac8deecbe4fe1c92])
def n53x4:=(B n53d4)
def n53d5:=F Wd 357 (Y n53w 373 512 [0x1fb59d9c0a326ce159d9f0e4767d64fdd9f0d9dd966485eef757dbd4df8d81bf0d637e0ac6fc190df83b1bf0a437e05f2767c091d9c1637e1ce23b3dbc37e1ca2,0x1b3eac7679436823410cd9e9b3aaa6cff5849b39b1b3e7a07eec])
def n53x5:=(B n53d5)
def n53d6:=F Wd 357 (Y n53w 373 512 [0x1242f767a6cf6f0d9f1b0767c359d9f056767c191d9f076767c291d9f02cefc393b3e188ecf822])
def n53x6:=(B n53d6)
def n53d7:=F Wd 357 (Y n53w 373 512 [0xd9f0])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53L:Lo n53R n53T 8:=by
  have f4:=S n53cfg (nx:=B []) (nl:=0) (Z n53T 3) rfl rfl
  have q4:L n53T 4 n53d4:=(f4 n53d4 (U 2 512 []) (by decide +kernel))
  have e4:11 = n53d4.length:=by decide +kernel
  have f5:=S n53cfg (nx:=n53x4) q4 e4 rfl
  have q5:L n53T 5 n53d5:=(f5 n53d5 (U 128 73 [0x2b4e81529a194adf2d264162d78b96baa674f52a4c659f38db1b8b982f5cb8de45ab0d9180d47c0681ade0bb8ef61bf8ae5c6ad2da2008501f666e2b51d15a08,0x18cecd9874ee2551e32a551e3152a0466128489b70051b6402314274180f1d]) (by decide +kernel))
  have e5:31 = n53d5.length:=by decide +kernel
  have f6:=S n53cfg (nx:=n53x5) q5 e5 rfl
  have q6:L n53T 6 n53d6:=(f6 n53d6 (Y n53h 91 128 [0xdd7555d75c3f759f75fe79efe88879e55ff79a4e93279f9e3d26f7ff6b5b757a133bd1b6f0ea3fc30111147610e3fcb8fe199c2b5a8cdee7f6b5baae8378c51,0x806cf7e0f73030b1494142de77e6b7a9a6667363d5e4d6b2d6a55ad68a6c197b39084210b0bbaf4bccf2e510b1bb6f43cad2a510b13c0f3bc8e6645c84210ae,0x1c9ad66ed6dd0c0b98d914ebf20811118a35208adafefedbda08f87788fc389a066d32086a699dce2fbd98d5042b66b6d7b20ee16c20006187f4bd28496189680,0x1ab67e7db816e3ef50ee2666744783d45089c9a3093451376b6e7a0ec699e5a7732b8ae6b3458a23c1e10335acded6ba65f980e477bf4fabd79373cc4cdac7bb,0x4ea3b63b63b4ea3cf3dec5e9c9a4f3a7a3f47b97ee6385ddfabf57eae87f126a0f60f60f66a0ff7d7f7a82408f0780efbcc1f5bee77021a7e0806fbef475820,0xa1f75f3ccf33ce97392]) (by decide +kernel))
  have e6:13 = n53d6.length:=by decide +kernel
  have f7:=S n53cfg (nx:=n53x6) q6 e6 rfl
  have q7:L n53T 7 n53d7:=(f7 n53d7 (U 128 73 [0x2e8c183060c3e48912244860c183060cbf733e4183060c162c912c36f3630c1860c4a94912c17b2e2]) (by decide +kernel))
  exact AE n53B q7 (by decide +kernel)
def n54T:=0x354fc000354fc
def n54R:List Nat:=[0,1,2,3,4]
def n54E:List (Nat × Nat × Nat):=[(0,10,11),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem n54B:Bp n54T n54R n54E:=by decide +kernel
def n54z0:List SliceD:=[(0x33333333,6,[2,0,4,3],false),(0xcc33cc33,6,[2,0,4,1],false),(0xf00ff00f,6,[1,0,4,2],false)]
def n54Z:List SliceD:=n54z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54Z_ok:AA n54R n54T n54Z :=
  (show AA n54R n54T n54z0 from zCons (mkMap (m:=0x68204) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x68284) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x68824) n13B n13L (by decide +kernel)) (zNil))))
def n54C:=(IC 16 (BC (JC 32 16 0x400c108e1460a285102ce1660b28590244123090848020)) (BC (JC 16 7 0x6a16b1691681431421411)))
def n54X:=cutIndex n54Z n54C
def n54t:Tabs:=((Index.flatten n54C).map (mkCut true n54Z),[],[],[2,3,4,5,6,7,10,12,14,16,17],[0,1,8,9,11,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54tp:TabsP true n54R n54T n54t :=
  mkTabsP (cutsGood n54Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54cfg:Cf n54R n54T n54E n54t 23 11 21 n54X:=AC n54B n54tp (AB _ _) (by decide +kernel)
def n54w:Code:=K 11 0x724 512 455 [0x25f0161a76eb51]
def n54h:Code:=K 47 0x6f1279327264 32 819 [0x82b521cd2ded5a4e5183d8939883]
def n54d6:=F Wd 357 (Y n54w 373 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n54L:Lo n54R n54T 7:=by
  have f6:=S n54cfg (nx:=B []) (nl:=0) (Z n54T 5) rfl rfl
  have q6:L n54T 6 n54d6:=(f6 n54d6 (Y n54h 23 32 [0x1b1b4a90b8c9999ff1111ffffe8d6d6a429708f7a00f5dff]) (by decide +kernel))
  exact AE n54B q6 (by decide +kernel)
def n55T:=0x13cfd54013cfd54
def n55R:List Nat:=[0,1,2,3,4]
def n55E:List (Nat × Nat × Nat):=[(0,2,3),(1,0,2),(2,0,4),(3,0,8),(4,3,19)]
theorem n55B:Bp n55T n55R n55E:=by decide +kernel
def n55z0:List SliceD:=[(0x55555555,7,[1,2,3,4],true),(0xaaaaaaaa,7,[3,4,1,2],false),(0x33333333,8,[4,3,0,2],false),(0xf0f0f0f,8,[4,3,0,1],false),(0xff00ff,6,[1,2,4,0],false),(0xff00ff00,4,[0,1,2,4],false),(0xffff,5,[0,1,2,3],true),(0xffff0000,7,[0,1,2,3],false)]
def n55z1:List SliceD:=[(0x55550000,6,[1,2,3],false),(0xcccc3333,7,[0,2,3,1],false),(0x3333,4,[2,3,0],false),(0xf0f00f0f,7,[0,1,3,2],false),(0xf0f,4,[1,3,0],false)]
def n55Z:List SliceD:=(n55z0 ++ n55z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55Z_ok:AA n55R n55T n55Z :=
  (zAppend (show AA n55R n55T n55z0 from zCons (mkMap (m:=0x96430) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x42971) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x35906) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x35096) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x70538) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x81643) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x8652) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n31B n31L (by decide +kernel)) (zNil))))))))) (show AA n55R n55T n55z1 from zCons (mkMap (m:=0x16420) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x86482) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x4206) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86842) n46B n46L (by decide +kernel)) (zCons (mkMap (m:=0x4026) n2B n2L (by decide +kernel)) (zNil)))))))
def n55C:=(IC 16 (BC (JC 128 16 0x23136080cc8c04046810093021c2020d605a0080)) (BC (JC 128 7 0x4464888c050d2858dcb0)))
def n55X:=cutIndex n55Z n55C
def n55t:Tabs:=((Index.flatten n55C).map (mkCut true n55Z),[],[[]],[2,4,6,8,10,11,12,13,14,15,18,19,20,21,24],[0,1,3,5,7,9,16,17,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55tp:TabsP true n55R n55T n55t :=
  mkTabsP (cutsGood n55Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55cfg:Cf n55R n55T n55E n55t 23 15 17 n55X:=AC n55B n55tp (AB _ _) (by decide +kernel)
def n55w:Code:=K 19 0x72698 512 455 [0x2a32f80b0d3b75b2cad421a]
def n55h:Code:=K 47 0x76a93e427c24 32 819 [0x29a55a3427b398a441e29dd6048c91]
def n55d7:=F Wd 357 (Y n55w 373 512 [0xf74a0])
def n55x7:=(B n55d7)
def n55d8:=F Wd 357 (Y n55w 373 512 [0x3de538bba70])
def n55x8:=(B n55d8)
def n55d9:=F Wd 357 (Y n55w 373 512 [0xf74e])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n55L:Lo n55R n55T 10:=by
  have f7:=S n55cfg (nx:=B []) (nl:=0) (Z n55T 6) rfl rfl
  have q7:L n55T 7 n55d7:=(f7 n55d7 (Y n55h 23 32 [0x20002b00015fdf560015fdf575554040000cccccccc8ac001caaae555a555a5556111]) (by decide +kernel))
  have e7:1 = n55d7.length:=by decide +kernel
  have f8:=S n55cfg (nx:=n55x7) q7 e7 rfl
  have q8:L n55T 8 n55d8:=(f8 n55d8 (Y n55h 23 32 [0x7ff24976143b24751daf3f36cdb3db5a7b6b4db36cdb36cffffcffff1df67ffca971d52eb8f1919191919191f3ffc6e7abf5c352abab2e8959a2c773bddde961,0x33fffff3fffffe491ec1c0b927]) (by decide +kernel))
  have e8:2 = n55d8.length:=by decide +kernel
  have f9:=S n55cfg (nx:=n55x8) q8 e8 rfl
  have q9:L n55T 9 n55d9:=(f9 n55d9 (U 32 102 [0xb94b8394a739ce7194a318c6318c63300a0300c0300c0300c0]) (by decide +kernel))
  exact AE n55B q9 (by decide +kernel)
def n56T:=0x9911fe1099f1fef0
def n56R:List Nat:=[0,1,2,3,4,5]
def n56E:List (Nat × Nat × Nat):=[(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,0,16),(5,5,37)]
theorem n56B:Bp n56T n56R n56E:=by decide +kernel
def n56z0:List SliceD:=[(0x5555555555555555,8,[3,5,4,2,1],true),(0xaaaaaaaaaaaaaaaa,5,[2,5,1,4,3],true),(0x3333333333333333,8,[3,5,4,2,0],true),(0xcccccccccccccccc,5,[2,5,0,4,3],true),(0xf0f0f0f,7,[4,0,1,3],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4,5],true),(0xff00ff00ff00ff,5,[0,5,4,1,2],false),(0xff00ff00,7,[2,0,1,4],true)]
def n56z1:List SliceD:=[(0xffff0000ffff,5,[2,5,0,1,3],true),(0xffff0000ffff0000,7,[3,2,5,0,1],true),(0xffffffff,9,[0,1,3,4,2],true),(0xffffffff00000000,8,[2,4,0,1,3],false),(0x2222222222222222,4,[2,3,5,4],false),(0x4444444444444444,4,[2,3,5,4],false),(0x5050505,4,[4,3,1],false),(0xa0a0a0a0a0a0a0a0,4,[4,3,1,5],true)]
def n56z2:List SliceD:=[(0xaa55aa55aa55aa55,7,[5,2,1,4,0],true),(0x55aa55aa55aa55aa,8,[1,4,5,2,0],false),(0x55005500550055,4,[2,4,5,1],false),(0x55005500,4,[4,2,1],true),(0xaaaa5555aaaa5555,6,[0,1,5,2,3],false),(0x555500005555,4,[3,1,5,2],true),(0xaaaa0000aaaa0000,4,[2,3,5,1],false),(0x55555555,6,[4,3,1,2],true)]
def n56z3:List SliceD:=[(0xaaaaaaaa,4,[4,3,1,2],true),(0x5555555500000000,5,[2,4,3,1],false),(0x3030303030303030,4,[5,3,4,0],true),(0xc0c0c0c0c0c0c0c0,4,[4,3,0,5],true),(0xcc33cc33cc33cc33,7,[5,2,0,4,1],true),(0x33cc33cc33cc33cc,8,[0,4,5,2,1],false),(0x33003300330033,4,[2,4,5,0],false),(0x33003300,4,[4,2,0],true)]
def n56z4:List SliceD:=[(0xcccc3333cccc3333,6,[1,0,5,2,3],false),(0x333300003333,4,[3,0,5,2],true),(0xcccc0000cccc0000,4,[2,3,5,0],false),(0x33333333,6,[4,3,0,2],true),(0xcccccccc,4,[4,3,0,2],true),(0xff00ff00ff00ff0,9,[0,1,4,2,5],true),(0xf000f00,6,[0,1,4],true),(0xf000f000,4,[0,1,4],true)]
def n56z5:List SliceD:=[(0xf0f00f0ff0f00f0f,9,[0,1,5,2,3],false),(0xf0f00000f0f00000,6,[0,1,3,5],true),(0xf0f0f0f0,5,[0,1,3,4],true),(0xf0f0f0f00000000,7,[4,0,1,3],false),(0xff0000ffff0000ff,8,[0,1,5,2,3],false),(0xffff0000ffff00,7,[5,0,1,2,3],true),(0xff00ff0000ff00ff,9,[0,1,3,4,2],true),(0xff00ff0000000000,7,[2,0,1,4],true)]
def n56z6:List SliceD:=[(0xffffffff0000,10,[2,0,1,4,3],true),(0xffff0000,6,[0,1,3,2],true),(0xffff00000000,4,[2,0,1,3],true),(0xf0f000000000000,4,[0,3,1],false),(0x2020202020202020,3,[5,3,4],true),(0x4040404040404040,3,[5,3,4],true),(0x22222222,3,[2,3,4],false),(0xa0a00000a0a00000,3,[5,3,1],true)]
def n56z7:List SliceD:=[(0xaaaa0000,3,[2,3,1],false),(0x555500000000,3,[2,1,3],true),(0x333300000000,3,[2,0,3],true),(0xf000f0000000000,6,[0,1,4],true),(0xf0f00000,4,[0,1,3],true),(0x2121212121212121,6,[3,5,0,4],false),(0xa5a50000a5a50000,6,[3,5,0,1],false),(0xa050a050a050a050,5,[0,1,4,5],true)]
def n56z8:List SliceD:=[(0xaa550000aa550000,5,[2,5,0,1],true),(0xaa55aa5500000000,6,[2,1,4,0],true),(0xa0a05050a0a05050,5,[1,3,0,5],true),(0xa0a0a0a050505050,6,[3,1,4,0],true),(0x4141414141414141,6,[3,5,1,4],false),(0xcc330000cc330000,5,[2,5,1,0],true),(0xcc33cc3300000000,6,[2,0,4,1],true),(0xc0c03030c0c03030,5,[0,3,1,5],true)]
def n56z9:List SliceD:=[(0xf00ff00f,6,[0,4,1,2],false),(0x5050050550500505,6,[5,1,3,2],false),(0xa0a00a0aa0a00a0a,5,[5,2,1,3],true),(0xc0c00c0cc0c00c0c,5,[5,2,0,3],true),(0xf0f00f0f,7,[0,1,3,2],true),(0xf0f00f0f00000000,7,[2,0,1,3],false),(0xf00000f0f00000f0,6,[0,1,3,5],true),(0x8421842184218421,6,[4,5,1,0],true)]
def n56z10:List SliceD:=[(0x8484848421212121,8,[4,0,1,3],false),(0xa0500a05a0500a05,6,[5,2,1,0],true),(0x2288228811441144,6,[2,4,1,0],false),(0xc0300c03c0300c03,6,[5,2,0,1],true)]
def n56Z:List SliceD:=(((n56z0 ++ n56z1) ++ (n56z2 ++ (n56z3 ++ n56z4))) ++ ((n56z5 ++ (n56z6 ++ n56z7)) ++ (n56z8 ++ (n56z9 ++ n56z10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56Z_ok:AA n56R n56T n56Z :=
  (zAppend (zAppend (zAppend (show AA n56R n56T n56z0 from zCons (mkMap (m:=0x5638b0) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x49a361) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x56380b) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x49a316) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x29064) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0xb97153) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x570b83) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x91264) n31B n31L (by decide +kernel)) (zNil))))))))) (show AA n56R n56T n56z1 from zCons (mkMap (m:=0x50a386) n34B n34L (by decide +kernel)) (zCons (mkMap (m:=0x7134b9) n36B n36L (by decide +kernel)) (zCons (mkMap (m:=0x97a42) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x14b286) n43B n43L (by decide +kernel)) (zCons (mkMap (m:=0x684201) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x684210) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x25060) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x925161) n10B n10L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n56R n56T n56z2 from zCons (mkMap (m:=0x39a46a) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x65b93a) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x640280) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x21470) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x63b943) n50B n50L (by decide +kernel)) (zCons (mkMap (m:=0x703850) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x614291) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x25870) n7B n7L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n56R n56T n56z3 from zCons (mkMap (m:=0x25861) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x147280) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x274109) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x925116) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x39a4a6) n47B n47L (by decide +kernel)) (zCons (mkMap (m:=0x65b9a3) n48B n48L (by decide +kernel)) (zCons (mkMap (m:=0x640208) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x21407) n0B n0L (by decide +kernel)) (zNil))))))))) (show AA n56R n56T n56z4 from zCons (mkMap (m:=0x63b934) n50B n50L (by decide +kernel)) (zCons (mkMap (m:=0x703805) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x614219) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x25807) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x25816) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0xb79842) n51B n51L (by decide +kernel)) (zCons (mkMap (m:=0x71042) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x71142) n6B n6L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show AA n56R n56T n56z5 from zCons (mkMap (m:=0x69b943) n52B n52L (by decide +kernel)) (zCons (mkMap (m:=0x917153) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x97142) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0x129064) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x6bb943) n53B n53L (by decide +kernel)) (zCons (mkMap (m:=0x3ba864) n54B n54L (by decide +kernel)) (zCons (mkMap (m:=0x797a42) n41B n41L (by decide +kernel)) (zCons (mkMap (m:=0x191264) n31B n31L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n56R n56T n56z6 from zCons (mkMap (m:=0x89a264) n55B n55L (by decide +kernel)) (zCons (mkMap (m:=0x17853) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x108364) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x115063) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x274101) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x274110) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x64201) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x214161) n1B n1L (by decide +kernel)) (zNil))))))))) (show AA n56R n56T n56z7 from zCons (mkMap (m:=0x14271) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x106340) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x106304) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x171042) n12B n12L (by decide +kernel)) (zCons (mkMap (m:=0x17142) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x493707) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x413787) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x972142) n24B n24L (by decide +kernel)) (zNil))))))))))) (zAppend (show AA n56R n56T n56z8 from zCons (mkMap (m:=0x516286) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x178248) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x975137) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x973159) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x493770) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x516268) n35B n35L (by decide +kernel)) (zCons (mkMap (m:=0x178284) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x975173) n25B n25L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n56R n56T n56z9 from zCons (mkMap (m:=0x59963) n37B n37L (by decide +kernel)) (zCons (mkMap (m:=0x297950) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x258561) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x258516) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x87853) n40B n40L (by decide +kernel)) (zCons (mkMap (m:=0x129264) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x977153) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x536868) n13B n13L (by decide +kernel)) (zNil))))))))) (show AA n56R n56T n56z10 from zCons (mkMap (m:=0x639565) n44B n44L (by decide +kernel)) (zCons (mkMap (m:=0x358568) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x847268) n45B n45L (by decide +kernel)) (zCons (mkMap (m:=0x358586) n16B n16L (by decide +kernel)) (zNil)))))))))
def n56C:=(IC 512 (IC 256 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x22a090d0482835d1f82ad8cc15630e0ab5af055cd582ad68c156b3e0ab99b0558cb82ad64c15646e0ab63b055ac182)) (BC (JC 512 16 0xac619543d061a83094167a0b35059682c94182a0c0d060282c74162a0b0d0582824741))) (IC 16 (BC (JC 512 16 0x6428a394514a28851283194588a2c2518328c114604a246512228909463e831d41)) (BC (JC 512 16 0x6c35a288a9508a438451cbe20802100035945a8a2d2516828d019ca2ca51)))) (IC 32 (IC 16 (BC (JC 1024 16 0x456b5e89042365951e326b06625ace26b89389a441456b0e900116b450eaaa0802a28a00acd0002442114a24e1)) (BC (JC 512 16 0x67451d22b38e9159ef500018a0891a394916f28e42524568bd514400ac1000516018800a2b40e90c2310))) (IC 16 (BC (JC 512 16 0x8908f4210c231b0420145004861e850704028008c04100aca09d50e434282800106115ac44428e52)) (BC (JC 512 16 0x21c4a2e4625ad0484016721a110d250914454ac452244692641c8542c0d042cf42))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x422104904841243474e9951e0a408a008f08a42009041167455e90001892060c11a28a048859c5221675c90a2802)) (BC (JC 1024 16 0xae8000908796b0250921a18a0088d9c52672114990845221434c91d111a2142008c08a46a4908c1832104a008412))) (IC 16 (BC (JC 1024 16 0x81472eaa60c02a58004a960002ae8004a0e28028a8004a82344a8a8000a00840221800088d1a426a4786a2c854a808300a20858a)) (BC (JC 512 16 0x6367a943c500a2a1025511a4a8408c20062a1005150612a38d25454180a9e0c05011402838a092223ae8860c050601)))) (IC 32 (IC 16 (BC (JC 512 16 0x6300d4b18098003150e12ab8d25438461c03150e02848a0150c2009ac8814d6441ac44610d2aba10055d0812)) (BC (JC 512 16 0x8a210145338491892ce116700c53380a859c04c91402f050b20099e280514c8124424b2045900314c802))) (IC 16 (BC (JC 512 16 0x4324918448c03144602218a0157118088e28055842028e448d47222eac084256042028a21092092484224201)) (BC (JC 512 16 0x8a8b01410462c231714028808c44500a2a200511060268451d2246511097509001288800110a3cc9150845144612)))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x44704484531a118d0088114428a855a66692d21046c504251480028d462535a2de9a598b51443f2)) (BC (JC 1024 16 0x882152ab6392a4047889011dea82455ea3e00028c4556a3d14228c4508a3a0002a8210aa360002214c6c884520a23801))) (IC 16 (BC (JC 1024 16 0x8d6704a359c0281450ea182202685a45aad4116acc845245566c484525213889210eac1a45aa82114ac08542)) (BC (JC 512 16 0x3c47846c084a5084252862129401094a3c03044252692cd990d0a823425411a028921bd473380a0516f51cce12)))) (IC 32 (IC 16 (BC (JC 512 16 0x8d445d42a06b600255b0002ab212923109490884a4804252af21a17e20d1475011e12808f01564000abe0005190002)) (BC (JC 512 16 0x404722dea391475550002a763a152b0d0ac10c056486028900c622de881188a3aa8800110dc6c90005544252))) (IC 16 (BC (JC 512 16 0x218009579094abc86e5068a22ab8001592080aca09155a4252ad21b940a288b8030ac21295610dca011445608202)) (BC (JC 1024 16 0x69214c9a8853282450ea35111a6e10221407a6a08572a08900a0d0002408000a31166aa76314a9d8d728b2208a35143a))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x808704a021c029c2022c12808b00a2e00129422200128b8000a35157aab215ca260002898004a208662b02158ac6016a)) (BC (JC 1024 16 0x6808819446a2e9a8446a4688e5144407a90111ea6832511157a6a44469a910ba45440e898441c61e0002))) (IC 16 (BC (JC 1024 16 0x437c5a085325c2c10012a68c50ac19142a28c50ac18142a7431498609a74014a950052a44314a851052806704a019c02)) (BC (JC 512 16 0x80420940210090a002485000240800935dc5a6e35ad72aad6895534750acd9285451d42b360a154c00090e0004830002)))) (IC 32 (IC 16 (BC (JC 1024 16 0x888304a2e0c02ab8300aa20c02838800a0e201267800499e0002698004a1d060a2147769a60002ab8004aa20012628c58a09)) (BC (JC 512 16 0x8e4511549094a04030211bc47a2dea0e2c050716128b830947a28eaac845513061289830141c480a0e242566d25a))) (IC 16 (BC (JC 1024 16 0x282b0842a898800ab884526621149888452602114a9e0d42a34714a88aa8204acd0c02b14300a950c52a14714a00)) (BC (JC 1024 16 0xaf8450a8a3d42af8050a9d8052a56014a918c52a164148862002804556aac8542888704a221c02a46916990842b08542))))))) (IC 256 (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x62895098225426b506219c12666b50991ad42886700989ad42606b5085822805a62012698800a8a20128d5069a3d42)) (BC (JC 1024 16 0x822788e2150ac50002a08904a108542b34004a008542aa8300a290012894000998895048620126689509922542))) (IC 16 (BC (JC 1024 16 0xb14200acd0802b34204a9da45a218b00a0d166a898b00a2e2812a18550a8a2c02454408a39064aad4516abd185a2189009ad89)) (BC (JC 1024 16 0x9a2ba2802a16750a958c52a16714a222402a56350a2a2402459a6248542892100a2484128c2150a2500128b2256a261c02)))) (IC 32 (IC 16 (BC (JC 1024 16 0xb28622a3141a36714a962812a58a0088c8181206b5912aae664aab5812aae624aa86281256130ae8a04a60)) (BC (JC 512 16 0xb069015231d0a859284c2394234b4b38488d9e84c84342a562a159b4809a422d201218a0958c5a2ac21515128402))) (IC 16 (BC (JC 512 16 0x8e212910b4969851474d2425a8d21291096634a2431a524230c49108a15084566d212b08145583484a9d82854ac142)) (BC (JC 1024 16 0x680a5802122681488da0526b2150a2c8572a02c99c12b26700885ad4245615e889ad4261455e88dad426967009a08542))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x6b21149a884526821148844996085a0526b214ca86105ab16814ab50002ad4004ac90012a9215caa2040284166c50012)) (BC (JC 512 16 0x454cc48a4863e850e59216a29350a58c4244d452236a29349094ac90825648402ab810158a080ac508254ad42a))) (IC 16 (BC (JC 1024 16 0xaf411699e3412a7615091821a78114889318b210e8e0882cc8852b12214a861c52834556a24855aaf4216a89a45a)) (BC (JC 512 16 0xa660a1523050aa20425544652856b1153a09491c72c2d74221bcb5b0d0a2e06e48259211ca35662c86f4cf1c02)))) (IC 32 (IC 16 (BC (JC 512 16 0xb067a1462108a95a0a50ad77a42b8a0dc6b58e550ad63a6b10a3de6861e851c8f7a8e471d55b05caa582e562c142)) (BC (JC 512 16 0x6bbcd4339499daef4ced63a6b671d35b8595aef4cad63a6b651d34b8608928f49ac4729572394aa99ca4d639))) (IC 16 (BC (JC 512 16 0x43a4c13388a15a2f50ad03aab61b950b4dcacd868562c342b143095791d0a9186855c8652ab632950b59490c034ed052)) (BC (JC 1024 16 0x615c51d8452655e6284461149842921085158452650e5917962126b10c52aa601499039ac4014aba0d42)))))) (IC 128 (IC 64 (IC 32 (IC 16 (BC (JC 512 16 0x42211132b0949811ca48ec65267bca2319498c524421456329338e58ee353040262472930a39491c52c68e52)) (BC (JC 512 16 0x6940a520b0129a59ef4d2ce3a40a4b01259da474ced37aaa80092044809a50285120261672930b3dcac10824cec342))) (IC 16 (BC (JC 512 16 0xae80a1534050a920284608b651d45908891598b443121266452d441080a2c84255300126167a110a10898d9ca4cec252)) (BC (JC 512 16 0x61682931b414abd14b56316ea6789a11044d088a268516cb7ab2867547a30e90224254ec252af2229569114a1da4750ed37a)))) (IC 32 (IC 16 (BC (JC 512 16 0xa1682934309499872d4c252618ca14630d090662c04222b34309309263d1c74d2ca3a6965bd22a0cc9069242c022)) (BC (JC 512 16 0xa2672940186268512c342452c90d66bd00a55a8052af43295830d0acd8e85590342a386a15240d0a30844550c252))) (IC 16 (BC (JC 512 16 0x22c491525999e84cacf426765a131339499c5284212067296c22628051c496763a152b1dc88e931e49)) (BC (JC 512 16 0x8f67a15933d0ac59e8540ce522389a13147d09863e851284128c471d314650a3d189440d74289670954b316ab88ca55b0142))))) (IC 64 (IC 32 (IC 16 (BC (JC 1024 16 0x8e4208a0049a967149a5ad7a696b0ea0449a58c509ada43aab6714aa98c52b24616a388822b26350998598e19d71)) (BC (JC 512 16 0xaf81a150b514ac998b51c855a21420920c012a319e848084124140093533949a59ca48cce5244672931b3dc9ad028949))) (IC 16 (BC (JC 512 16 0x60672933b1949918ca4cac652ae2029471156908840554c772434201202100a3e32851b19424240014647d090d1e655c8052)) (BC (JC 512 16 0x676829323414ab110a548d052ae462932b41499dae84d6cf428b67b93323169ad9ef4cf141246662d21110898d9e84448422)))) (IC 32 (IC 16 (BC (JC 512 16 0x656a2931a1089a0728f31616b1d30b5dea399e855c80126b611d5743509963284cf194242601135b3949a19ca4c08422)) (BC (JC 512 16 0xaf212d58b39499da4254f1a526845b08ea150ab4c28f322314d711d0ab6242512cf4242acb3b51499e3e8484c622))) (IC 16 (BC (JC 512 16 0xa18ca130b2deabe0e8560c74261651d42b008a8da0a5177161bcb450638a3171b7267690145b0de995ae8566ce52)) (IC 16 (BC (JC 1024 16 0x6b615eaba1d42a61a171ae6a4aab10452ab225caa48972a28550ac48942a76250ab48942626814909a052416814a89a052)) (BC (JC 512 10 0x2863e855e8252a1692942b188a259ef512ce3aae22a1593414a9e328562d172)))))))))
def n56X:=cutIndex n56Z n56C
def n56t:Tabs:=((Index.flatten n56C).map (mkCut true n56Z),[],[[],[0]],[4,5,6,7,9,10,11,12,13,14,15,16,20,21,22,23,24,27,28,31,36,41,42,43,44,45,46,47,48,52,56,59,60,63],[0,1,2,3,8,17,18,19,25,26,29,30,32,33,34,35,37,38,39,40,49,50,51,53,54,55,57,58,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56tp:TabsP true n56R n56T n56t :=
  mkTabsP (cutsGood n56Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56cfg:Cf n56R n56T n56E n56t 1034 34 30 n56X:=AC n56B n56tp (AB _ _) (by decide +kernel)
def n56w:Code:=K 129 0x1e9d68597263f926525e487b38a1ad930 512 455 [0x12f775d6d2ed0a4b226e7b45964e7895bc97a4522054134c9fbfda402b0d75ba411e4aa416ab259a0eec4f1edd66330d45b76b4c0e6b5296f566b09d80b0eced99716c1001abacab95f]
def n56h:Code:=K 2069 0x1fe3e264c9e4ac9b93279264f8aae4c99a64f1af264e4c9387ef9327264f264e4c9f9327264f264e4c9f264e4c9e4c9c993f9327264f264e4c9f264e4c9e4c9c993f264e4c9e4c9c993e4c9c993c993927f264e4c9e4c9c993e4c9c993c9939327e4c9c993c9939327c99393279327264ff264e4c9e4c9c993e4c9c4e4c9f264e4c9e4c9c993f264e4c9e4c993c9939323fe4c9932749538f263279474c4fd917264f932724e4c9e4c3b1a64e3ec264e49f9279d9138ae4c953fe4c9c993c9939327c99393279327264fc99393279327264f93264e4c9f9327264f264c9e4c9c4f18f263b507ec9c98e45534d592b9327bc9939327c993932793193e4c9c98e4c9f130 2048 372 [0x1281c4108127b8e79642a83e05842c92110c295af15f0c4b856e1772202803a1372c60e40b808811001942f946276ccf18f2b85589c9011184304ead02444441587706e418580027fcff5ec3d35be49c7d8f1080da08c83f79af29d93b1750e45c838e076118af09f718e21bf3736e2dc1b235d6acd55aa33b670c598ab0c608bf9782e8596b2961ab7560a5545a8a512a053aa6c4d097929a4a48a9011b21242083d009fb3f27acf51e83c8778ee9c7388700de9bc3626c0d71a833e670c999231862cc017f2ec5d0b91592b053ca71332584a88d914210414800ee1cc38c690c317e2ec598790f01c0330630a21041802f04808c0a81480cf9df13cc780efdd73a66c2d459eb35658c6d7a2ee5bab254f28d4f085cf01da3645689f1121f43444d86b0980a80f0077bef696f27f3d8618bf1041fa298490480740159f9d61125503f9644761cc92a8549c8b90689e10847c3000301501e02af21c810c29ae055e9dd26a132a02d84c00b008f48d69682b6178aa85c0447c90d92f0701e87007c2e2329e83aa730e04848c9700d39a231e604c01762cf0ceaed5c2ad536a513b25b47a89cfe1d93b0644c69752cc518a08ff1f23b4658c51822e8570a31342404406c0c21742c02003004007b656c0bf5672b452287cf29d02f64d09892e2163c8640a70da129432654a85e09911316e2b455855012d3d830ac09ca1ca6117,0x17a2e05a8b21622a4520a1138258498870d01943205a0920f41b03405a0b00e81c03406604c037f2fe1fbbf67eafd1f83e37acf55ea3c878ef11e1bbd778eeddd3b676ae8dcfb9c734e29c4b7c6eadb9b6b6c6d6d8dafb5c6a6d49a6b4b690d0d9d333664cc19732d64ec6588b0f61cc2582b015f4bd578aef5ceb8d66ac554ea9952aa4542a814fa9a524a413926d4ce98d2c2524a29252223f47c8e91ba3345089912a2343c8750d21842c81101a024007fcff1f53da78ceb9d23a273ce69cc396728e31c23826fcdf1ba3726e0db9b33566a8d49a3334664cc195320628c4183304604b51692ca520a2143284458838f71ea3d0778ec1ae34c680bc1722bc4b89111c234408690ae0f81482704c046023ef7d6ee1d63ab732e35c3b836feda5abb49680cc594b22640c51842d95a8ac5472885069cd30a4f4788e51a214418825041fd3f07d0f31d53a6724e41c33766b0b614527a4d4949242344086a8c21802644787d0f617c2681600cfa9eebb9766e6da3341634c2d6dad658eae5572994a07e8fb989309028a90f81e62d0510850a40356c2563e65b99a2ab1c40940005470ac4ca6883104b454020621a4290e2153b85ac941034d27849b0e50507bc23832036d40351205c86387583529643c3b00e796ec1d4b9d2e64fd952d7566a314226b4868e1191f63dc7a4ef9ce30e3f06f0aa0ea1b93524245e614ab951,0x4543783c002e59c235b5aa4ac7f04f03e5c06e88a062e0990ad334e10845b8f716dc98e0a85b4b31562a948c650a38df0ac12c228134e2888f895312a1412a8801b616c3f04401900a00bff7f8fedfd3f37e4bdc70b866569f8d096f24c48d2e25a0e40cc8c3f17dcfb5f63e97d0f99f2be47c2f81ef3db7b2f5de8bc13404b46d0dc2ba0b9e7bce792f19e2bc277ceddda3af75ae9dd2ba4744e85d039772ae51c9b926fadedbd3796f0dddbb3746deda9b3b666c4d69acb58698d29a3b45684cf99e33966ecd997b2664ac9191b1f63ac618bb12620c3585307606bfd7e2fb5f0bd979aed5d6ba974ae65cab89692c6588b0960ac057eaf95eabc574ad95aab2554a8d5129d538a614ba96526a3d4127d4f89ed3d2794e89c137a6e4cc991312604be9752ca5749892d242474828d51822d4588ad152294488851021942283905a0a40e814f39e23a8714db1b53686bcd31a5348688ce99b32e658be97c2f45e4b69672c4580a51492804f09d93a2704c08f11d2384387b0f01d43a4740e71b23606b0d419e338668cc18e318620be]
def n56j:Code:=K 2121 0x1fe54d93275793272647267e4c9c993c9939327c99393279327264ffc99393279327264f9327264f264e4c9f9327264f264e4c9f264e4c9e4c9c993f9327264f264e49e4c9c993e4c9c993c9939327f264e4c9e4c9c993e4c9c993c9939327e4c9c993c9939327c9939327932713f9327264f264e4c9f264e4c9e4c9c993e4c9c993c993925f8994e4a9c793193f92664f0b647b9327932724f264c9e4693f264c9bd84c9e48fac8a724eb9324cf9327264f264e4c9ffc99393279327264f9327264f264e4c9f93264e4c9e4c9c993f264c9c993c49ca67264f9b50d93931e493698d3e4c9c993c9939327fc99393278993c993927932713d4a4f26327aa64e27e4c9c98e4c725ae4c8 2048 372 [0x2bc27c4338c710df9b9b716e0d91aeb566aad519db3862cc55863045fcbc1742cb594b0d5bab052aa2d452895029d5362684bc94d252454808d90921041e804fd9f93d67a8f41e43bc774e39c43806f4de1b13606b8d419f33864cc918c316600bf9762e85c8ac95829e5389992c25446c8a10820a400770e61c6348618bf1762cc3c8780e0198318510820c0178240460540a4067cef89e63c077eeb9d33616a2cf59ab2c636bd1772dd592a7946a7842e780ed1b22b44f8890fa1a226c3584c05407803bdf7b4b793f9ec30c5f8820fd14c2482403a00acfceb0892a81fcb206a0708ec399250795deb7a8549c8b90689e10847c1586000602a03c055e439029ae055e9dd26a132a02d84c00b008f48d69682b6178f95652aa1e88b867ada86c978ca2e2424648397a0ea9cc381700d39a231e604c01762cf576ae156a9b5289d92da3d44e7f0ec9d8322634ba96628c5047f8f91da32c628c11742b85189a120220360610ba1601001802003db2b605fab395a29143e794e817b2684c49710b1e43205386d0955e2ba2864ca950bc1322262dc568ab0aad3d830ac09c02400b9650f5e6bb12122ae11adad52563f827d672e03744507c2ba0c40fb8f716e0990ad334e22c37842ac22a1b931c5b4b31562a948c650a38df0ac12c228134e2888f8953298254282552442003f0430b611006402802ffdfe3fb7f4fcdf9573,0x60ac057d2f55e2bbd73ae359ab1553aa654aa9150aa053ea69492904e49b533a634b094928a494888fd1f23a46e8cd1422644a88d0f21d4348610b204406809001ff3fc7d4f69e33ae748e89cf39a730e59ca38c708e09bf37c6e8dc9b836e6ccd59aa35268ccd199330654c818a31060cc11812d45a4b294828850ca111620e3dc7a8f41de3b06b8d31a02f05c8af12e2444708d1021a42b83e05209c13011808fbdf5bb8758eadccb8d70ee0dbfb696aed25a0331652c8990314610b656a2b151ca2141a734c293d1e239468851062094107f4fc1f43cc754e99c939070cdd9ac2d85149e9352524908d1021aa3086009911e1f43d85f09a058033ea7baee5d9b9b68cd058d30b5b6b5963ab955ca65281fa3ee624c21521f03cc5a0a210a14806ad84ad028f996e668aac710e104a0002a385accc4ca688210608968a8040c4348521c42a770b59282075c6b52693c24d8728db05006cf7847064482b93505c86387583529643c3b00e796ec1d4b9d2e64fd952d7566a314226b4868e1191f63dc7a4ef9ce30e3f06f0aa0ea1b93524245e614ab9511281c410812aeb5b9ee39e590aa0f816107616452d702be18ab635e5c2b70bb9101401d09bd632c61181b817011022003285f28c4ed99e31e570ab139202230860dc5a0274013fe7faf61e99061615ad6f9271f63c4203682324441fbcd794ec9d8ba8722e41c7564,0x562ac0bddc332b4fc170d096f24c48eb4a5c4b438039033230fc5f73ed7d8fa5f43e67caf91f0be07bcf6decbd77a21deb43c13404b46d02e79ef39e4bc678af09df3b7768ebdd6ba774ae91d13a1740e5dcab94726e49beb7b6f4de5bc3776ecdd1b7b6a6ced99b135a6b2d61a634a68ed15a133e678ce59bb3665ec9992b24646c7d8eb1862ec498830d614c1d81aff5f8bed7c2f65e6bb575aea5d2b9972ae25a4b19622c2582b015fabe57aaf15d2b656aac9552a3544a754e29852ea5949a8f5049f53e27b4f49e53a2704de9b9332644c49812fa5d4b295d2624b49091d20a354608b51622b4548a51222144086508a0e41682903a053ce788ea1c536c6d4da1af34c694d21a233a66ccb9962fa5f0bd1792da59cb1160294524a013c2764e89c13023c4748e10e1ec3c0750e91d039c6c8d81ac350678ce19a330638c61882f85e8b816a2c8588a91482844e09612621c340650c81682483d06c0d01682c03a0700d01981300dfcbf87eefd9fabf47e0f8deb3d57a8f21e3bc4786ef5de3bb774ed9daba373ee71cd38a712df1bab6e6dadb1b5b636bed71a9b5269ad2da4343674ccd9933065ccb593b19622c3d87309]
def n56g:Nat × PackedIx:=PX 512 26 262144 113 [0x3399cde6f23119c2e1aed75b8dc3b9dc562b1e0f223113e1f044226db6c864370382994c9148872391c0e10c861d8ec6e372e1722f1790c84d46a]
def n56d3:=F Wd 357 (Y n56w 373 512 [0x7772312cc3b91aa1df2316775d4f23146e7])
def n56x3:=(B n56d3)
def n56d4:=F Wd 357 (Y n56w 373 512 [0x1a2bdb5d5355ccb5f4eb74f4e43d15bf231667771883990ee32ece97c8c5e74fd91a9f75d4fefc8c51c1e7f75fdb4628dcf356d18b9b9fb23129f66ae6514007,0x487567bbb931a6cef57afa75edd53968afbbe431e655f76a5397c7f3cc2baea8573299cf30aeb8cc799ddf312cfd5bb2d4877cd5a69fba51d2d400f7])
def n56x4:=(B n56d4)
def n56d5_0:=F Wd 357 (Y n56w 373 512 [0x6615d70a163cc7f971aa17985c0e615d7502b99686abac2f2317373f56d85924fd5b6140e799efb26354f9896beaeb85a9f631067d9fabae1449357462e6c007,0x3436dbd575fdaa97c8c598f4b0bd8c473ccaddc6a9c78d41aecc1f63100f337d630fcf31f758bf918bce998e59f64c6a9f353ee8c5a9f632e8e0f338f1974387,0x342afbbe441e617b2312ccdf57b2d4fa75ba156fd454bec8d537b1393a5fa7ede9eaf4abaa3d5ccb51eae7a3d69a7b6947b6607f4bf5003afd3d8f7a7a5fabdb,0x98ef671f649bdd59c6dc3fa8579b47a15bab1e5f64c699f4eb789c3ccabdbc5d3671f57a9f4ebdba94e5])
def n56d5_1:=F Wd 357 (Y n56w 373 512 [0x253a3c759f819d6748add0ca0e9653bceb2adc750e3931d671c94eb38e3e75887e55b38f664674b2b83594eece3b6b3d3bbec6])
def n56d5:=(n56d5_0 ++ n56d5_1)
def n56x5:=(I 64 (B n56d5_0) (B n56d5_1))
def n56d6_0:=F Wd 357 (Y n56w 373 512 [0x38dce924cfab78c073cce3f6300cf33df1b59e9ecc77b38fcb2bd93287f16676a9fbb12d7d5d18b52bd8cbb53f8c3e39f6671f9657b26357d5d18b52bd8cba24,0x2ba1c3cc1d25f182e798f57462858f30407eb013d2c15ec6a8f57616a3d634ee073168f57462e6e67d5b59bbaf4af6354df57616a3d7617b1976a6fac69da83e,0xab78c3d3cc7d36967d5b59bbaf4da21af2c2f64c69d980968871ec11bf63541bf985a83ec65da83ec69de74c2f64c6191e65472ce3ece3bfb1abeae8c5a95ec6,0x25476310cf3052c15ec6211e60fe35838fb3775e95d94fdecaa5ec21bf6354af63506bb31eb187e799f])
def n56d6_1:=F Wd 357 (Y n56w 373 512 [0xabfb23545a0fabd07abeacd58cbaa0faba0cf536d1393fa5fa7eac7a7a9ef4f57a5a0b47abfa83d5d7231663d5d1a92657b188c799c7d9c77f635073057b1883,0x1f5004f4b07b6808bb29fbd954bec940639a67c6983eaf7da9a55f2a6839632e9958c1b1a0f3057989663d5ecb51f4dabd0fa59f57b743775e9b443575954bea0,0x1594fd594f13acddd6239575954b1d436dbd38d671c90eb0604759bbaf425a6eebd871ec19a1fb0121a59c6fd59bbaf4e3baca72ace3a559bbaf4a1b595d957dd,0x83d83fe5])
def n56d6_2:=F Wd 357 (Y n56w 373 512 [0x27d7074671fecddd6339d2259f5c1de87d39613756ce7d2cfa75edd0d09e967d5b1ba1f56dcc7c6])
def n56d6:=(n56d6_0 ++ (n56d6_1 ++ n56d6_2))
def n56x6:=(I 64 (B n56d6_0) (I 64 (B n56d6_1) (B n56d6_2)))
def n56d7_0:=F Wd 357 (Y n56w 373 512 [0x1a82b1b3724982bd8c063ccf4ff67e3b759f436b2bb2afeca1f5888d53f8c4b53eaed4f58c8c5a9fc62c9ea7d634e9f667d0dacaecabfb1aa7d5d85a9f58d3a24,0x7d8c293cc1fec1f86960fabe36073010a58286f1aa0abb0b505634ee6e60af6507ac446a8f5758f5888c2d47ac69d40e669f57583683ebd8d51eaec2d47ac69d,0x1983eafb407fcab066a7ecddd6039fec7c34b34fda3e1abac7a1b583683ea3960da0faf2c1f699f1aa0fac65d3b307d630ecf307b06fec6e74c15ec6151e60a,0x23d6323524c1f58c4a3cc1f58c8c907983e960fabac1b41f5d82afec65d983eb187c7])
def n56d7_1:=F Wd 357 (Y n56w 373 512 [0x1bacd368c4fb44358c1d07acb2b546e07d632ea83eb19067a8b41f57a0f57d59beb1a83d632e462cc1f58c5e3cc157f3541f57465c3cc1f57a0203f58c4f58ca4,0xabb12ccd3fd8f86b18c47983eae895068c7f58a31fe1aa1a7fb1f0d5e83d5c6e80da0fabfa80fabed000fe1acdc4b47f7fb1f2d3a583e9c47583683ea3b280fa,0x106d07d0dfa80fa583eaeb05760abfb26541f58b33d4d3fd8f86b112a0fac571ea0fac569ea0fac559da60fabe54d3d8077f60c34b07d5f71974c1f58c973cc1f,0x1061f60c77b071a583683f8fb3775e9b4186aeb])
def n56d7_2:=F Wd 357 (Y n56w 373 512 [0xabd0fa59f57b743eaee5a03e9d47a03e9d07a03db404b4d3e9669f571ba03e9c47a03d83e960da0fabc7501ec1fc6b36dbdb41eda025a21c7b01370871f5ec6,0xb10f50407fdfa03493f60d00fd8075a0d18ffdf583493da01dfdf86a80fa7a1e80fa799e80fa781e8080fe1ac1fc6b3421fec1b41fd2760fd37d809f0fb063c7,0x83eaec83d41f57])
def n56d7:=(n56d7_0 ++ (n56d7_1 ++ n56d7_2))
def n56x7:=(I 64 (B n56d7_0) (I 64 (B n56d7_1) (B n56d7_2)))
def n56d8:=F Wd 357 (Y n56w 373 512 [0x718b27983e960fabe3541f58c2cecc1f4b07d5f18747983eaf8c2a3cc157c6cdcc1f57c6a8f58c2a07307d5f1a4933d3eb3e4dacfabe354fac614fb33eaf8c24,0x5974c1f58c4b307d63188f307d5e8312d34ff63703f0d6501f58c1d01f5888d51b81f58c8c5983eaf41887d63541f58c8cb87983fd83f0d63541f58c2a9260fa,0xe21ec1fefac1f969d6312d07fbf0d50ddc0f770087fb07e1f60fc755e80fa583eae37407b07d2c1b41f57f6541f5889507d62bcf507d6280f507d6595a60fac,0x2080fe1d0d])
def n56x8:=(B n56d8)
def n56d9:=F Wd 357 (Y n56w 373 512 [0x136d07b68c43eb07e1ac1f26d501f57c6983eb185983eb18b87983eb190399f58c7d])
def n56x9:=(B n56d9)
def n56d10:=F Wd 357 (Y n56w 373 512 [0x20fac6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n56L:Lo n56R n56T 11:=by
  have f3:=S n56cfg (nx:=B []) (nl:=0) (Z n56T 2) rfl rfl
  have q3:L n56T 3 n56d3:=(f3 n56d3 (U 2 512 []) (by decide +kernel))
  have e3:5 = n56d3.length:=by decide +kernel
  have f4:=S n56cfg (nx:=n56x3) q3 e3 rfl
  have q4:L n56T 4 n56d4:=(f4 n56d4 (U 2048 46 [0x10360940e8268914f8e6328664c899832465cc889e3246460740d81902c498af81502a068a48150320540b1cf040730e68142ca070af]) (by decide +kernel))
  have e4:34 = n56d4.length:=by decide +kernel
  have f5:=S n56cfg (nx:=n56x4) q4 e4 rfl
  have q5:L n56T 5 n56d5:=(A (f5 n56d5_0 (U 2048 46 [0x618c2182300608c11823005f8a38282321086711908c5740a84503058c19876288508a0200394800e58170b61511f81671a1008c11a45e0a88c16b02a1640c,0x20789e1402805041313c2820b08a09c27e098ab13e27e0943485645cc10a082503c500f51402807b8f61e5078628c581f04062c1118a300618c21810cc620c1,0x2228ae88633a0bc1d87e3583f41c87c3186cc1b87a3a05f8ea14105a06c180fc1f83f07e81905a0741a1cb0f0720e482c240530a582c2b4560ac1410405187e,0x214a9f44b0a0cd13f328664c899832664e1397b328650ca194329090cb19332309a12c0b83e2320c0f282d0484641b119068460921222404788e83b07208c19,0x11b22e46e1511712f0684b225]) (by decide +kernel)) (f5 n56d5_1 (U 2048 46 [0x45d509002fc45c8b91722e45c8b91782b0aa10442]) (by decide +kernel)))
  have e5:80 = n56d5.length:=by decide +kernel
  have f6:=S n56cfg (nx:=n56x5) q5 e5 rfl
  have q6:L n56T 6 n56d6:=(A (f6 n56d6_0 (U 2048 46 [0x13312b4ca4acb897e2e25c52012b2e245c8b9172324b6231172e84889089d13b02c460ca19832c6545b098324640cb192328648c91923203f09213c2786387f,0x20688c13c1e86e0de1ba3722e84c09a1e86d8da1ba36c6e0db1b636c6d07e85e3603f8d713c2fc5189e22e456121032fc6793392b4b64ad06a0d41a5c49592b,0x12da67410ae19516633c4ac959714caf6132a652063c86e8dd206374cf1c633d0387919e20640c9fa5b4b49688891133c678788f233c3c4788f113c2786287a,0x8a99e22a4562f1152564548a91522e45e2511f22a4788c11b22a4748a91c22a45c8bc4923e4548b917382454e011522a45c8bc4881e45c8ac44245115babd8,0x2134254550844f8ab547042301178b0394720e41ca47c8a91722e7048a9c022a45c8b9178905c4cd2053e4678f712b3dc7b8b096135c45c8bc0c22a47e07c0e,0x5b8841602d85b8b01082c0580b016d028490b48242ce0a0aa8c824a09c1282a2763284b1601f83f85b8661aa4196c823184728e41c83945296f1582b6088e1,0x3f87f0ff064e022023045c274188d033c3f07f13b0c825c82510a1d2e13650ca150bc168cc138911210764d82e06782c0e20bc2613c2784e89d144288420b8,0xbf91784445cbf15d4925760c96422e45e2891734c45c9194f88c45c49092114248770f01de3b82704e1da3b0778ed1dc3b4768ed1d83ac3fc2d0fe2483f87f,0xa74238344821187f8421e83d2318a80ec929710e91501d91746e88e2692222e5d0b812124445cba186077140b84433020ec8c9172fc3ca0f89f13e27c8b919,0x2fc5752495d2bc574af15d300574ae95e150600bf11f2444841dc19]) (by decide +kernel)) (A (f6 n56d6_1 (Y n56h 1034 2048 [0x2945875937729bda5e8643b2686aad54a97aa9c7b8f4a1284a0125094250757a507587671c757cb32000937c2336400448304b00176da88c608187fef89e506,0x93afac32d758eb1d631d7a2d14440309ce220100e8a4a852707cf44d66091f818ef3fc78f161519f659678b2cb0a892a151c2838246e5378407523f697e34d0,0x195a90a6a96eaa9d6ceb7552b4ea9d53aaa75b94dded6018fe862760100c273850601ab1561ca181c1b3d13939393c76e50d0c02cb571d93ad96a421b8feb18eb,0x337856704ce151cde6f0dce3f379b902aeab53d579bcde439e84de6faa8a04f9e94572850a04f9bbdede1b182b54e50c4d32dcb45a2d1394353d14ad3276ceb,0x31f81a70d4e0c1c7e059c34382a71f8fc7e5f696a2f11f86c60a4b13712958b19230a217d944a31f8fc3738f844a31f05e411d2fed7a391a773785c7379bc2c3,0x422eb0e4fad0ace489a12143938547b152b630e4e1499818183ac163b4b83871675757588c3836a22ceb0e4e139c475d71188abad5d70e0e0b1f88f9030dcc81,0xe86862fc5f0edbe071c47fffffe2215de7c3c36a3fdca1d9d4a80172008065ef7d34055c0a75a57dd5d6081845d61c9fad43a3858737088466f0d86846c7c113,0x83fc989c7074c1deb26910e0e441e331987e1e567288b06a8b90eb2e44132e1721b9cde3f1f8fc1f07ea5e320ebcb11622c02f55ec8228b8fc7dcb71fd0d0,0x2527eb49f0f8cfd693e5a58000000089671642eee5b681128c90448326121c4430001120c0f9f024b98223982249ccf800bc3d384c703cc10f0e461ded4253,0x3ffff11640c41f44f30ef898625f4c0ffcfb94886f59ed6fd0ffe00001148f8f12cc17d0e3c4b3e3e802e49241af920b999f45b0e80a0f17653728740d7d8bb,0x4888b198c22398cc6111ca430619387741c3c563c3c3878c0f150c949d00f150d99a46841e3b90e1c3878aa608a67c7640002291800007f800004523]) (by decide +kernel)) (f6 n56d6_2 (U 2048 46 [0xa59210e845e2c91722e48e262a122ea821d4929151081dc574445983a06e07715d510741ca1b87212d898a8094c3f8425843a0e50dc3903a1f722e8dc3a06e,0x4574009f22144288494b2425c227c402e115ca592109c5c22b9852f0138aec4d]) (by decide +kernel))))
  have e6:140 = n56d6.length:=by decide +kernel
  have f7:=S n56cfg (nx:=n56x6) q6 e6 rfl
  have q7:L n56T 7 n56d7:=(A (f7 n56d7_0 (Y n56h 1034 2048 [0x1aa2a897ea8925505e49332f32e1212a85b10909095468c2502ebd6a063b1d8686618af443459a69a1a1a244305ecbd97b3162637716a88a4787a423fbae4dc,0xbe25f3e249249df592493beb2498acf159c12d2c096b925259b464132994ca658a65904cb209964132994ca6503e24925f132fcbeb63456c68cbfa302cd9ea8,0x33ef92a67d983ecc619604b02051b3b3c0c39604b40d396048320c8320c8320c83209964132994ca6532994ca6532994ca6532994ca6524caf9f3e7c07cf9f3e,0x17efe18ee96ada431188c5516995e1fa58791e1de5e48fed23fb56eb0f23fb505a0bf2a2f0334dc0c47b2f6620c6c63708975085e615e15e15c5d6159d99f67d,0x129f9570bde0612035120f3648242f8be2f8be2f8be2f853d7c5f185b0b616be30b617cf5cf4bde7a7cdaf80cbcdb0b0643435229bd67acb1d8ec387bd10d87bf,0x2499ad3eeec78c774777a6b776384b28bbddfd7d84b4cb09653f2aca7e55830180c06030180c0612090482412090482412090482412090493e493e48965594f,0xb1d8ec7472b05e23e65e6592d54c5a7763a7ddddddd8f1677a05d63b1de75c5a81a0681eb3d658ec763b1e081f5963eeadd4be4923f598c47aea7f5b7adba16,0x6071a83048e5c28395735f35f35e5595654956559524b49692f2a49692f2acab2acaa8a7ca9ce453a4b73cbf2ff594d4fd44fc5a5f8b75aa4103a8c763b1e5f,0x3a5a50bfb617f6a549f4fa552693f12dcee74fb9dcf269cee773b9dce9f4fa7d3f2692a4aa4d39dcee78226e773b9cc512cc512e25c9a4a92a934c53de73cb8,0x89c4e2713924c753b97cf9f3e7cf9f470369ed3f918db3fa3fac16c56ee37e8ee9fbf69eb56f218addc3b8c34b6b37bd6e21f78698ec763b1cfeb0f7985f69,0x89c913be7cf9f12492f9f3e8e26f9f7e5fe5fe5fe5be5be5be5be582e6e4888b680000082a60d7c00b925259a2d8be2f8b89c4e2713dc89c4e27c5c4f8b89f17,0x6abb9f67d9f7c985867ded9f7b40004163002079911141330001050c00c5f17c5f17c5f17c5f17c5f1713e2e271389c4e271389c4e271389c4e271389c4e27,0x8d0340d09b5c76dd3736b5f4da6cb85db2d369b2d52a982e6a6aa5e70fe05fbfe056ad54988c462a8b44ac4ac4ac4ad9c7576574d5df15f15f15f15e0b62bcba,0x97779dda77659bcdab907a9641ea5907a9654d6d6d6da8489549a0b68179a01782a7346be1aa206aa80c9a018486d240d034541a2681a0b3b6d1a0183403068,0x2dbafdebd79b5b54d4fa7d4d4fc173536e61ebcfe787af3c16387ab98226dae773b9d4d73f95b9e8faeee4e9b6d1f47d1ea6d1fe5747b9eb36e7a3e8fa3e8f,0x62364444459f11659ecb3f3d9115e5de599a66924e7d229148cf273567f2f2e7ffc7f3ffcfe543f3fc78bcbb2cb0cd336cb0cd337c19b79762b8570a6f95c0e3,0x187c714296a856fd442209c13827088a714e29c42a150a85138a714e09c129d07412815a211b0570568d7fb51b7676765b2b65d96cad9512d9a8dbb046e150a,0x26aacf0e5078ea54d172d1d1a9519eec695762ec5d7634631985f54146c8d9d06ce94fe15ca0d9d4a8e5162c58b13e27c4fa8f5dc5bb1161e185e4d8d91b3c9b,0x1cf8346459ffb5fb5fb59efb4fb4fb44be7c480bcfe5ffffe543e698cdbfabebb2cb26ccd9b26ccd9f13657d764461018fbf9dc1d3b972c9329a6337e15ebeda,0x1055ccecef775afd41c3c3070f0ccfe9b7efc3b3c330cc335085b38299c385978567f286ee109c1b39ec2a101c1e395460ddb097850ecab91111167c460f9c1c3,0x22759f65a6d2d3ed2ffd37c7db1f60a2160aa3ed9c1569c625f8c3dc8fb7be30eaeb2fbacbeeaeaceea0af60502ae0533ba859785670af77bc6437b854b06eb,0x43870f4b4d65acd2d44838a1ca6622cf98a73d967e7b22250da86e43721b2499a9148a46792c75372fffff2a1f9f9e08c73ccdf1e24ea4ea4eb3ccdb2c13a13a,0x1dfbbf6119b3d795e578a2af1fea89d9dabc443b3b3b579a2eceaeaeaea7f5d5aca89acd8f860e4a4a1ce83a0e886257fb16a7a9e2a351a8d8b53815c5af2287,0x39fc8d946ca3791be07ca05dc929d07412d7916a746a36a748da46dd96cbb3fd7faff5febb3fd76f2f2f2f2f288df9046dc37e1bf0db86e5f7597dd511a288d1,0x6ef378c62d50a848709ce15098e129cb132659998da91bf0f81c7684a741d0883a094973e885b2e567e0ad1b0568d44578888aed100568802bcfe7d1c2233f9f,0x278f429b536a8544f4d509cc7699368d46c2b9c1aa442d89e9a96a06f1c9c71c4ce06c8e89926742671cc06e145a9118f50a0d4b431ce511f2651eb4efdcddda,0x12cbb00004b001fe024905229148ff2797ff3f94810fff7583c5963d8b1ec3d8b2150a44428b542b1eb1e94b1ce39c730ac73941324c9330a264f332cc96a0ab,0x830303034bf306040302018100c0c0c0c000000000040008003000007f82581ff1eb8f587ac3d649207cf9f7f93cbff9fca1b5ffeebff03d89ceecb0b2ec2cb,0x41008040302018181818181818181818181818181818181800000000000000080000804020100c0c0c0c09604b00000431383470d8e1a1825aa7a9f0bb866608,0x3e4cb81f2da2b51c6ce37e3fc7f6ddb79773b9dce061bc6f0dfb6aff83217e19aba17f63686ce963731bf1fe3e8ac000000004b0010c8d943536408040201008,0x8539495097c625eb98c41cb9fa43059ce52522d5b49490e690c15ba9f58d47657afa8b22cfafadaea6b94ddfaea6fd630e3cced3df2e6eced83bf0d769bf2f2,0x1f505eb8cc6339c799da7b9c0f0c1c398d95220ed55cdce330e4d9e1b9c313b92498af9f3e8a4dfd8a0045e5e5e58a04711e8e280b8a5445c661d1b3c383799da,0x5b50a6dcd737ece331987e1ece73d7d7d7d7d753a9d4faf77535ce8dfa9d8f5c3f0fc66319ce48630feb0cf4437a8739eb1a8f0ff5f5912645ebeb6a83daa9d,0x116efd43870f0cf70b0c1ce1c0f0c72cadf8739656da9f8738e271388e39a70ca3847c3b38367181e1d1e96489f0c8539a24dd3709bb52b860e1e1c1c243392f,0x247c676f6f691e47b0c63d01e30336fdf870eb56983de779de462d32b8cd28c0e47c34311f49dd79799f7d5e886f50fa0878686873486098269b307d6925bbf5,0x7d7d51c238f5f5d4ea7537a57ea2e3d43870e1e183bf7e1c3e821e19ff97a820e0859c3fd7d51c6fdf5f5b4dfadaaf523c8f79790e1c8fa423eee88fd2c953,0x9898c54cdbf7f14c753496b6b6b5cae695c517117198c673987e1febeaa9bf5f5f5f5f5eee95d701cfae331950e54a8b7549ea609a6cc1f5a4d4ea7d6449c883,0x43c3326565446331e3a63a31cd5028e209c1c388061c4198a801737801760fae90c10b6540e3a4a4a4a4a46dd10eee2afa78f5276f6f69827b5316d6d6d6b95c,0x88220906e183c1d3381c41104176d571350ed76d53273fc0f388470fce219e7b2cf650c8e22992f9f1287b2072f2833567f82a005f8b041106c8567110d932,0x362f7a72bc8df6cfb76201ddebce57ccc51fb62b129803d55496ec477bd070f9e1c387860fdd10df06fbbf0640811cfbfdb07af60ddadad06fcbb569972eecbb,0x12894775146bebe271fc6ebebcdf517d3c174fe9fd3fcde9e757f4f3ba79c71d5ead6ad62c256b56bb158ac47bfb6fdb3c03b]) (by decide +kernel)) (A (f7 n56d7_1 (Y n56h 1034 2048 [0xef9df3be4e155f8a9e941433b678278278341ba86db2db6db6db176efe96da9b6b6c2842b81628df77daabdf4dfafafaf67322e379160a45c8b917e6c8b38e,0x50a1d4bd4bd342e7981292889c62525165b9c701e07f1538cc0f757597dd65f75756b44e312abebebdd6be357d8f6b46ed604d66b358e3abdac71c757b58e616,0xd7addedaf6d6f9b147ed7d7a982998a6698a7434223b980f85af10b5e216a66b01ed6b2c05a08eecb016bc3bb2cb0169ad6170b85c2e7982e7982e01e079700f,0x1aecf4db66db9c86a2e3145a8b66b9e9409f18515ca5359409f1913cddea7da0b4593d0c8764a5e97cfaa5ff557d2f5f5f5e7bfb6fdb3d1bef6d7b75e0afb67db,0xab71da1c71cabef719198744c13174fd131164ce5b8d92627e9eb60e41c9cb7072ef7784b5f212eee825e974ba58ac7775a509612e2c194630a2515755a8c57,0x18aa7138dc7aa5d4a8e3ce55556e0a72ba5b9ca9c72aaaa15c82b9394dc4a0a144aa952a050b519dc95b82dd7051299d9d5562d1895a696f769f96f398c4a38e,0x2e552149d48a66e502ce4a00c5237200c2338446018a27140c0352a689c803253945b389e6019c27368c03a2a95003a5bdbab705d2ddc9c7d476e539ce6d9b8f,0x18fcecebddeef77bc5b39d7b947754bd05b4d1eef78fa8b21662c1496230e18b8b461fe08a835b2b0c8aa583a2b9bdf4050b0dca6f158e6ee552081cdea4543,0x3f8e1c84873f2da12135c2452fd09205a05a1200b7e73ece29144a3ba8a32f7be9a145eef724f77bc643fa1ef73dc85dc0a75a057ea289462c1944a3ba8a251,0x19ea63e47c8f9c5e3e7c5f8bf17cdbf171555974b74b8c08f8b08c3a3e47c8f9f17e2f178b6c5b78bfc5f36f1aff635e8460474022a55d65edef65b917f96cb6,0x6acc647ce4ecee7ce82040810786860f3b3a0916244b104083829dcf0408102ab3191f381fe080d7b960838734dfd2b27d9c11528eddadefa4db304ceab58102,0xd55efa0ee801d105a5fbecbe5f2fd29fdcd717beefbbed55bdeeaabdf5489432190cd14b497cbe5f2f97cbd499cd96cd7b736e7b8d8102ae5aa72b051412024,0x171388e79fcf9dbf179cefbf178b6fb27271496ad6aebb5ddf77d5ab9ab5ab7054ad5e7aaf3d77e974be5bf2dbaf76bdcf3367211672ce74b73d28537ddf5ef2f,0x1d15d06b5961d641f7193f4711b68db86ddb836c98260982609854ddbf774ade1f5b2601c839072b1616df3be77cef9616bbecbb60d64e7c5e239e238a5e252,0xbae8e7e8e7e8e8c5aacc5f3678b870cce2cd65d6289b39fd3fa7f7c1fdf07f6fef8b2c2a33ecb2cb2c2a346cab3180d9e2f1babac76ed6154bad52281b39fd,0x1758bc6a5094d4949d65f368c4a97cbe5f1a5ea563f4d0cab8ca52ab2118b45b474747459d486c8567f5436f55a0dbd57aaf5476029d834b3b1a3168b3ae8c5d3,0xd03188e818c273d83c73d08bac603a074b158e6fa5d2e95d74aae562dd76eb2f15e7a1d8f08d8fb1f8b45027cf4a142813c2251d5d5d65f7b8597dd5494a5f75,0x18c8bd17a2f8dff48bce336d19d18d1bbb4db787d6e33fd2c5fea322f45e8bffea34645ecdbffa45e70e29291c524edc638ff51a350340c763aeaeb40f5a81,0x34bd2f4be7d3deecfaa5d48901a5297cbe37b7e1bd81a0a82a736e328caab21167528b45b4747474747474d1fd5559d1955169fdfe7a9e8aaa9caab0db8c0db,0x4d2f41acadd9cbede38e397dd13a0d41adeef697a5e0d739834e0b833d9ee974ba5835dbdb06bae8ab795b2faa5f37b7f4bf5d4ea9d45f4dc9ed56de74937b,0x4f7af762f7a23ac8988bf7af0bf15bb173215bc9f62b16dd75bd682b51044fadd6eb75bacdbeb5d6bae0b768e8e8c6536a347acdbd6eb055f6e57dfbeb7719b,0x1644688d47ec345ab6f2fb4beec15b717df773c86b2b39410bb065164f2469332bbdefaadac58bb366aadf476af6ad2b7b573b3b62b158a74f1edabee773b895b,0x82f3172bd82f05efa8c582a76748590b2173ae5b15ef97bdcb4fa8fad34eabeabb0c16c16c16d1657dd868bb07d462ddf64efbea77ce18b9d9d2344688d11a,0x12091f77d1222477e0f83e0f83f2f07c1f07c1f07c1f07c1f07c1f1a0e0f83ef54f233767ccf9b09f2efa24448efc7d947d94f99f33e67c82f05f19cc1782f,0x25c8ff982e1723f16ce2d1cecece97276767677264d4b48ece3b8afd5178d22c69a4e9ba6e9ba6e9ba6e9ba6ebbe6ea2477c823be6e9ba6e9bb160e30824673,0xd7b155fb0ad36969f6986430f1eb4f73b9dc69e7a37a2b5faaf04622f8beca8ad7e97e990bf15baff342b75f5f5f0cafc9f5fb745c2e46832e170b91ff305c,0x2c546ec52795e0b27aeaaf5d463c19c9fa62bfcd1fbeb5f69afaf074c6be5ea5ea27b97aee84f7e3df7637f50441b71eebd6dadaadb1eebfcd31eebebebf47b,0x1c16d743f5bf5697e19bb4ad6ba1fa5a27def5b955b8cd2e95c18c79b4da6d2d3def8c34fb4a9293fb2b9ad81ac3ec6b66539b2f03470cab4da5a7da53cd7a57a,0x2853e3136d048f91c8e472391053a32ddb3ddbda79ee8c7833ddb317e99b317ba31e0cf76f4c5b84d43f57d6edc5ae42f85fa5a569b4c2fe442f70617f6f6c2f,0x2c9932cfcf64c99124b2a452290c891059000cb979795900cdcf30d986ecf1621e87a1e87d887d9030e359c3738da7e44d201cb098e2e1d887ce83f1621fc8,0x3ddf2ee773b9c0f744165e3d90be2fb2b5b5b5642fee5ee59d81b39037f0f87c2037f023ae07c8e46f3f243e67fd89f926548ef8651a1df082671b0e181c6e3,0x492a2283979419eb8e47100d9e1a1ed1319b321f3eb9f5d9366cbfb7f6fedfdb2fed99eb8e66ca6990f61bcece0554d41da35479dfc3cbcb3fcb81f239475dd,0x24cb47636659999f4222f9c20c0c0c0c1f184eb3308418420c210606060604d201ca53343838f2663098e2a1f91dda8bc6d643e751afdb21c6d1b440bb925f3e,0x18747080e3f1c73304b4b01bcc665a3b99292ccf9178c068bec762a5294fb633b0f628bec72c2948bec763b1d8be012f9f3e249249872707ce3e9c72304b4b009,0x3ff7312ce3b1801817e3f1e2c5d82ecba408102172400bb205d205d205d204081085a71dce68e3d6d71f8fc79a01817d0204085c902e9020f80f9f3e7cf89249,0x125f3eff7c4920e5cfffe50414300011e0c00ff07f83fdec025800c0003fc00775f80daf05d2e974ba42c21610204085cdc82069cb5ccb474305cdc91116d00ff,0x1032072b2e504c52caeb9918dc66e46e3143d9323cb3cb3cbf079687c388710e2c871612f9f7fbe249072e7fff2c15300000ff2cb04b0bf53e201fffeeebff0da,0x24933522914829278ea6299b1188e5]) (by decide +kernel)) (f7 n56d7_2 (Y n56h 1034 2048 [0x917ff2fff2c463d9e78839f9f9eca1a991151e005f8cd5666ab1f13118fc736797acc73e3c9b71f3b0f746f30704a231f0f8eb3d8e8c73d967dca106e6465d92,0x3fe675e0cebc19d789e27ffa75669d59a75612f9f67be249cfcf9b24445ffcbffcb118fa7120f3e239e7c6d386c6459e54678faf3c05e780b25f3e273ccd22,0xc2211088442211083084181818181818181818181818181818181818181812604be7dfef89241cbcb058c0000397979797979412d128ffffd967c6e307fc653,0x145d1745d1752b2c294a56c763b1d8ec763b1d8ec763b1d8a94a5294a56c7624ec5f3e7cf9f3e7cf80fa5812c024926219b28f66ca5812d204e58108844221108,0x822319224cb8f5b42f8018ba5d2e90205d204081020408102041f3e7cf9f3e7cf80fa5812c037c4d37d110d947c3652c09690472c045d1745d1745d1745d17,0x8300ba5d2e974ba5d2e974ba5d2e97481748102040810204081020408102040810204081085c60e3f1e411f1f8e0e39171d94d1c7ff07fb205c1c7e396d71e68,0x19d053a097e829d0408102c66429c307310e1cc667fd46d8b99e56b4ed8a136bf41237609b04096960020c1cb7fc80307f917f9144c304b481396044532222640,0x1edbe15e622fc335742fcecececed8b9bbe659bb04081020593c16dd5cdc877a21a2c348330f14167e79cc4d91115ce33210d1a8d0f9f179794c414e8204d69d,0x1653b3b3b3a0a76767676767676767676741020408102040810204081020408102040a179870e1de80e1c387cf0eca18391070ecbb6ed83f73b9dc8686e20c37,0x21cf6bd2bd1e1065b66f5f0afc9e0975020409754b6cdeb27d8b6b7ccad6c3820408c410786cf0e1de8868690e61c8b3f3c8a24987867a21839ccf0ecaca2222,0x154a0b4173ef6f6cfaf319e4fdff92def3bc5b3e8dd0dd0dd3389aecaebaea7d22b22b22bc16d7597435dcfb22ce32461f947331f42250bc2b2ae7648ac38786,0xd15eb898ddd954aa505c17354aa552a9d4ea553766b902eb551d57353a9d4bc6de3771bb8d850ae5230c285a952ecdd987c6159eb546f30a7602f46d85867d,0x6e6dbb7ba31e6ddb5afcbcbc82f03e55029e66599e042acf1ef2ae33d7adac358f2d4f8f46a37cb9c7c19eb97af6a59e99ebc99e8e58d9db1bd71ae3cb5c6b8,0x472f862dda8a7b576aed53e4f9733e14cf93e4f9daa7ced53e4f93e4f8a9416a9549eeded417da78f2a6b96b6ba964fdfb2ae5adaea62deddb95d076edd998,0x66d234e21292f0c61386cd0d424242429da6853214350a1a850d42424242897373197197b41494ce594ce5c75329b98912269b9b5135f8934d32669bafcc1cb,0xc361b0d86c361b0d86c361b0d86c350a1a84853b8d090909090909090909090909090909090909089428767084e479c8b39a69a698924904da6c0984cc26244,0x14683941ca002d00a9d96d6ecb5a168a8b42fd5a3b2d68ecb5a1685a1689a69a69b026c09813021e9c19391c7228e63c4927892495ab66c09b49039b2d04623,0x15fb915aec1379199ff4b542a1e1dd0a641744cf38f8463343f09de6af9cc9b99cacf9959f8f2709ce379995f1b73412c0001b412c09600000a848954023417,0x172856b3ee416ec8853146e7d1b1794c797136489540b0c6b43323910b915fb91866461991c8e4722e524ce67fd44db6b959f31cfe7cc6bd1be6f2b5a195f09b,0x105c17e382e4081005ebcdb50bbc720da5d2042a10e3906d205d205d2040810e192873493324dc8f3799ec8c3cfc7e309eab475db94923a952151d4cfbd0e545,0x28d0fce01028b5cbd7b521fe88b620fccc5e64b37e5689b8ab50384e7cec90ae141c0b64a54f5e2ca2058a051c7e3b6b681b405b5c79a38e0b838f50912a9c7,0x3e5e5e5e5c0f9215fd8ee886f837ddaf31f1ff7fb6f8306ed6d6837745d1e75bc168d8aa8de378dd8a8df61070f0c1cf332ccc30559e3c1eb97ddf66f535e8d,0x1526b03b942fdf35b7b73682356eb7bb179447d404809012022cf70113c99ec67b62abd8a4f237f1fd3d9bd7c1698f0656e16f0b7e74d3db46ea7bf58dfd637,0x7cd5adb8bc898e473f91c8e47b7b73682504eab4fa6add047166569a38b7363e93ea8239ae6f9a4c9de6f152d18d9445e28f5a7b2b73776aecfb944c9ed40b,0x3bdde7f3e8dcfa36c5ce3231722e567e27ad4d4b7441d8b5f9f0762f9b17cdcff9a7b5e95e8f37d1aacd55f59fcfe4727d8975647239172b3f79755ec9f5fb5b,0x4e3b9939ca716b508ab8ab506fa31e0cd7d37d18f066be85ac5afe0d94f297df4a562e9ebc502fc562c5162c508566538b58a0f332ccb9415678f67fcea27a6a,0x19fbb6b9fb3f40faf6b78ff85bbf82546f3f637f9a8dc4a38e8dce757597dd65f75bae757575d16cdb66cd2e3375e08eb8e3b999e061799e679975e67db99d1,0x33f67ecfd9fbb6b]) (by decide +kernel))))
  have e7:171 = n56d7.length:=by decide +kernel
  have f8:=S n56cfg (nx:=n56x7) q7 e7 rfl
  have q8:L n56T 8 n56d8:=(f8 n56d8 (G 1376 n56g (Y n56j 1034 2048 [0x2924924924924924a8a8a8a5b5d15151515162d1515151515151515124a8a892545454545454545b3b3b3b3b3b3b29765d5c5b3b3b3b3b2f4954ad144d2b4495,0x549f63638f6363638f612e2a5c576aed7a38ba3892e28156b619fbe19d6c0ebefc5c5ca52e2a52a81b78b032f17162e8f47a3d1c58a05da4924924924b152492,0x60959271e7bc1c188c53094c246231468e46450d71d0c86cd228e46f791092fdc7c0fb385052d1f9fb8fd8fe7d8d8d8d8d813b0387dc5c5c12439b01c527d8d8,0xececf1ecececf1ecf1ec8703952a90918a209188c6e3dc7b8e89232323232322490e22124381c0e070381c82379b1f99131e31c789c7c8c8e3f348e3c398f,0x38b871418bc48f1412b24870398a490e070381c0e3f5779fb2f6dfb52a962bf6a552a954aa449dde7e925fb52a954b646f7d9d9d9d9d94bb3d7bc4d2ad7bc9eb,0xa789e2789e5754f39f77ddc174f123a789e247a92cdfa97152e2b82704e0a0cde2c58b162c503efd5105220a82f76e62e290f152a64b05af160ade2a3478b162,0x50c868d6358d53f1af0def1e358d5e38ade358d456f5d4406ba880a4244229148a45cd92cd92101c9575c9410be1c91172552a954aa48c42efda95493c17dd3c,0x9b58ce33ad19e5d1fc86432188a454fa22227d6f22413be18f9163e891f448fade8fa7e3f2faf84604518220c11060b78609f1847c61066c6123788df1ac6a86,0xc1ebef4a7cd9929e0edcdcbb2ecb9219746719cc8b9b19c6719f7c67974679746719c6719c4df37ce26ea9b28ecaa6e358d8f1b3333349a26b2ed34319a7f1b5,0x49c3a0e83a2f1d07467af12f87800f3d6717171ace2c001162d7b037ce615ef9c20b14f9f6135f38677cfbdf37cdf37ce0e5cd5a01366d1e83774eefa741fb,0x7e1068341a0d38b8b8b8b8b8b8b8868341a0d092709277c227662738b893a11db8938341a0d069c53094c244fc295406f95737c2fc3d7b893a10da42125c22b,0x58cc64aab3ab3e875679b137bdd289e9b8d6363c6c9cbef9abe6af9536b66af9abc91c5c659db8cdad42c6abd609374868341a121a0d068621a0d0683427e109,0x6c6c42115154dc50848fbcd76c3ee10b14213b5da10a10dcdef5e01366a521a54d096d2f7c4716b8b5e23c23b9ae2e2e295c4101f799d734118c9411c7ef771,0x8180c06030180c060301ac6c6c5b5b5b5b6695d8d8d8d8d8d8d8d8d881ac6c40d63636363636362da95b5b5b5b4a8a8aa6f2a9be4150180d6363636363636206,0x1a1e9dda77725c9a9ddb5b5b5b5b715b5b5b5b40603f59bdb5b7296dc56d6d6d6d6d6d6d84d6b60ddf7c29b5b0a2fbe6f9bec9fd6c9d6cdf37b6b6b6b6c27b,0x7d629e175ab3d7162c5c3898f10a83d6183d07a0f392e48a727d5c9725c983ce4c1e725c9725c94ae87a1ece86c713c6b1cdc6ab18d2b1cbec614e14f88677,0xf3d6916908b4845a4e7f3d2acd335a1d9ac589f7cd9ab642dc4c6c789df9df92dbf5bf2db0c896e87d1c5a1f60c7a1f4743e8e87a1e87a18acd985602b278a7,0x8c428c3d0c4aab855f0abe161616442a547ad78617861671ad537785d240e14899a4b8acd0c62b358acd0c0c334b68f2def2a2a854ab75ae025bad4174845a4,0x11818184a30305454318a303030301fc1fd80b5aa5d6a975a8c0c0c0c69349a4d266efa4d269349a4d2690606060639fcf1822e7f3f9fcf6688b3a30303031ea,0x30204ddbcabe44ad4284a04d6cff3aedb3e5b5d2e82d0b5b02d3e6e8d168be62f5c5db7c891225f2f991917c9f4fa7d7cc8c64b80f9967ca8229bb618181818,0x6002c07f80d96b680da03fbfa57aeebb67ae5b13995b252e49dad4a54b56e2c4b71b8dc6adc4ea754db56d55ad0d968b55490947085a81026c07f7f0d1685a0d,0xc2dea3470cec4b76d5bbbb0fec523122678817025a75db6eba1d5f7c39bf5eb836055f5cb7ae0d0deba0e5cd5b361c5ca5ab6135f85be21adc34b5a242850936,0x44850978120d0d0d0d16a04081020408102040801a1a1a1a1ad9fdfdfdfdfdffae6d339986868686f186c3cb0d9986ccc38b9525ae4adc37b86d69bc10e1f5f8,0x7353efed74cb8265c1cbed70f94976bae6daeb93eae65fe1a49075c81e5c9b5d72ef1721a1a1a1a1a1a1b0f6c3437c421b9be21ddca0d81f61a1a1a1b6ab54d,0x770dc2e773b9dce9349a4d269349a4d257349a4ee149a4dcee773b9ae572b95cae572b95cae573735cae572b95cae572f573b9dcee7737ab987cccbf32fcc7d,0x7f79f309be64645f27d3e9f5f3231aec65f2d9f2aab65e75e71373b9dcee773b9dcd9f7b9dcd70ccb866b9c10bb9ee173b9dcee77388510b70dc370dc370e1,0x21ff6231188ddb1011d7ec83dbd1066e122464633771ac83329551905989ba6e98e33944be448912273c2846cf9e0cd9143e5555174ba4dd376c29b86374fde,0x3ad6b431d68633024489b20c75a6400de28437bb67912efb1b3e7833c6e3397b71a57a7651e8a067d31ac6b5ad68901ad0c71ae61e61ed476c4f605bfcdc643f,0x1cf141b3a8e328899632a2673398989898f54c3966267319fbb95cb09b944a346e5cf374a16eeeb95cb38cf23aee519d2a215cb1e2dcba546b4244d904899898,0x6805f9d0b7ae59898989898989813313024489d6a606331313130508a15933c139e09cf2626262626e19e34c0cf1b8dc698989898893729444abb22812a04a8,0xb4247901e4518438c28f3ba77147ad02056e85645dcbb82042067ae103d1d774a00bc17c49b9578601f01d9d7aebd7767403e334f3f4f9d7be739623db97ce,0x2007b809797df3ac9ffb8059002c8e5b2396c801645f12aec951dff768aa7bafdd7aa6ff7bfd3cfd2d0a323233a3b4281020408c81cfb21173e26dc02247b42,0x1b0a85cdb7d245cf4c97491509173fce22d2448fe85d091e45007f42bf4d7e9afefefcbce843d79dc3d79dcd159a2b472397ed1646856422e7f3efb7d701701,0x1c5dd6eb75ba054802a4089315264b13ad297cb08297cdd6eb75ba89b645cfe7a522e7f3f9fcfacedb9127c4f89f3153e27c96969028a42265945f789142e51,0x3191929d9c778779d9df9d7d0b60da1f6da569f0fe1eb282d2537be7d2d834345add6eb75badd6eb749775ba2a2add62eeb75badd185cc2f612f894be252f9ba,0x15858aa3caf3ccaccb04c24c2bd46c08100020406cfe00feff14ee036ba2c2c5d1b0f6d15ac48995227d3ec8924016a325c09559a6bc09eaf55e027ac3e0501b,0x13c9e67a5ca51a4c39946d68101b452b815a034d7b6abd57aaf55ea0573eeda3b4789372a985c6f9a985f9d7c0d2d9fe7edb6d2dab40d2daf9f4b67f585858,0xd796376d6376d3aedb3e5b3fac2c2c451b5858588236b0b0b0b199469e546ac2c2c2c408102040810202c2c2c2c3fbfbfbfbfbfc54b80d9fd616161622bdc50b,0x28fd2d1caf1a2e25a5ae091a010f69b4dfe7958912aac8f73f73c88fc1f8febda2bcf83e7edca6cfeff1b2da1b3e45a969696968e51cbf2f955576182cbcec68,0xb8cdcf991ee7ee791343dc5c750f9f7716aff2e3172e795b68bf6da1384e1384dc5c44891225ca25f31c5c0c30c70e20c3bce2779c826edd1cb20961cc22b16,0x35979d32f3bcdc66b4c6b53707e462307f7375e832859061384e2ddc26244b8c59b94246309c711c38b8830b8b8b8dc5c42709ec284c637158741d1c6d0f24,0x1678c6e8b87891d178c59e7ce7cebfaf1f6465489f731f6478c01c69bab0cd68d772866b4ae85fd129b0b361916c69af35ec6a70f19a3b6265262189d6816ff37,0x7a23458cf435e6bcd79af459b12984a6122466b0ca612f3719adc685b91916e46cd0b7b9baf192ba1ddca8f362c5733d9ecf67b3c4890012244dd2e8cf67ec2,0x118b3d9e3a2f12cf18b3d9ecf6789ebc27af1f38deebd18ef375e67b3d9ecfe371b8d58663558cd619e37199ecf67b3c4f409e89e972ba230d8b7475ee8cdd1c6,0x1f68d3db1a6f67edd8d8e3d8e3d8d8d83de1a51fb1316ec4a6124312244894723cd140f341e28e46f78e7b30fb610f6eaa3d58e43ed833d9ecf12cf67b3d9ecf,0x2db636363636362e2e2e04891224489d8d8d8d891d8a5bd2dce72226444c8ec0d068341a1cf66341a0d06834d8f6ec7b628dd57b63159cfda27da27db23ed0f1,0x18e769b4da6d36cd159a17b456688e472391c69b4da6d35eb0d9fdfdfdfdfdfdfc39c39c39c39f6b2e5f47ae2d5b756eb12ad553ebd01f98fafbd75ed1a5b3fe9,0x124a417172f30cc22658291f1138a23ec3ed2d9fd7cdd2da85b3fc6cb6da5b34da6d369b4da6d38c56d369c0e0103c60b5ed3ccd369b4da6bf40f5f1cf9a39e07,0x6a22aa27b5129c0bb2994ca6536cbe0edcd5f3633d8b02c27b3d3d8cd7196ea2285544a6532994e2a5c53b6cfefeff3e2db3fbfbfbfd61f8db89f89f89f89c9a,0x5b5d1b51bbf3c9a3f4d1fb94143e775e1cdc398fbdd5d4bda083b60d6d2cd9de362994ca6532994ca71a6ca6533d847734f63458b14e09594ca65329a1f21f4d,0x31b6d7bcf33cde6f379c42884bfbae6eeb1ff7579bcde6f36d1c5f1c8e472391c79bcde6f35efef37f7f7f7f7f7f7f7f7a79dd1e63b9e6f4f31dcd04376d837,0x3748a8ee8abd45477086e9f774fb743e8dec1bd32dc996e728287c10dd3eee9f4fa7d26df8443480f106c163ddaaba40779bcde6f379bcde71bade6f38fc023f,0x62b153e9f4fa7d919191e191918ac562b153e88082f10101bc20202020207d10109110108ac562b155e03af01f1f8075b8079101e4407101001e37d8800ef515,0x104bc632bae0967a16311f925573d5fce7a71e4ad26e5ed50ae12b49fa9046e7040a824ef024562b158ac562b150f18ac556e005b86f2f8ac13b8ac8c562b15,0x18cf27927f3f9fcfe2bdc56b938e7631e4e324e4e324e4fc926e7a4e7f3f9fcfe7ec6633198cc6633198d1d6d8d78de33f9fcfe7fea9ff479fd013ff43c1280,0x63c0a8542a1504632f63463198cc66366046331aaf5b197b73824fe7f3f9fcfe7f3f9fc74b9fc64fe7f191809191cae327fd1e7f3f9fcfe79e79c63f9233c9e4,0x18b16be3c008f2323c8c8f36f4799a3c7a0aeba0a813855e82a04e08ba90495d466ba04b3d19ea41209c127e083bdb7b87370e660bedead1e448bf3d2a6d6d6,0x18ede6f379bcde6f379bcde6f357eef3794ebde5cebc97ef79d75790a8542a150a8542b18150ac605632302bd1c2a150a85636f1b75fb7a336f466de0a8542a15,0xfb85d7b867bdc2ebfb9338ec763b1d8ecce3b67a16177f7bcce979bc4baaebde5199eddb01dd2eba333d5bdc07e9555ae8f56f723b1d8ec76f379bcde6f379,0xf3f9f91f9fcfe7f3f9fcfb0f9f0a30451d8ec763b1d8ec74ba8ec76f25d1745d1745d474ff78ec763b1db01b016eb99e2e8cf17467a3b1d8ec7657b8dd7f70ba,0xd8703b0ec3b0ec3b0ec3b0dea070381c0e06f503f396af5557ad8ef6aa865ec3f524504e44afb9123c85c2aaf0ad4790bde114bee44efd619072281c0e0703,0xcb4b4b4b50fb7f7f7f7f7f7f7f7f687f9d761ada070381c0e070381e4781c0f23e47c8f91e069fbc0e070381875c3afeb90b23e42c8f90a070381c0ec3b0ec3,0x35e3b32f3b3caec9696969696688e472391c8e2352d2d2d2d2ce74b78768739b234db605b42ad4de54de58ed6aaa37626197855cbc8dd9ef1b3cdb3a9a083b6,0x2b2b3a77f4ecefa5f7b7df7a885efcf9b4ab2b2b3a5bf5b4b7d677df44befa25f4965665a5a5a5a5a5a5a3d5cb4b796125d79e58f362d2d052e5a5a5a58c1182,0xe2d4f5c92e55316a62c8910d2e0f5c8bb90170a95695151564ac56649591a1ea62c4e22dcd9b1fad9a5b8b12b18e53db1c85bc4dada9632de944eb4ba534df,0x19110afbfbe3e5c2fbcbd6435fae4dada55224466bd29a4d26934df5959d2df59912288defacacacace92ce96facace96facacacc891212ea25a897bd2c82b,0x190b2b2b2b2b2b2b2b2197dff53be2bbefcef6facd4dfa9224415b91217577d7291036ea40cba92244886b6b60fdf7c8db5b206fbffe175fac88b5bff524483b,0xab325625ff2affcec891eaa98b51eaa446b8876bfb2f91571fefb0c42a5468d59970f622c91b564e32912269349a4d268b3349a2aefbfcdbe94aefbecdbefc8,0x6a4891f722225c1ab91971f6e185e50b6e495c87bca4489a4d26934dfd259912165656565656566a6fc891224489217512d49055096d295489b4b53164485d5d,0x18fd78b1b8dc4f9be73633d8b345a3b49068ed6d69dad29fda49ada26a895f7ed6d6d77ed3476ab3476a3fb68daed1b568ed6d6d6d5491220b5c890babb23af2,0x76b6b6bc3ed39db59fdb5aeb6b6b6a676a664c5db93365f59981d733df333333330e2e52d9b26ae6adef85171ddf1d206e405f799450a32c4e666627d72def2a,0xca8637de9a3934747fb948ccbbb65dd148ccb33333332d168b45a2d1da68b45a2d168b45a2d1505b5ba96897f6d0eeda99999999dadadadadadadadadadada,0x65c97054b8b65c09dd8e5ca4cb9499725c9725c99999999999999933733331d363a54cc17b99999999b2d96cb26ee6994519638cb33999999999999cc86c38b,0x1c6cd63c6b19531b1ca1b5631c18b97f14bf2fe26363d0e5fe8cbfd197e5f97e5f159b30a5b64e2fad17e445ab1681ec407b170e263c58b10aa482d2572c6b9,0x195b6b63fdf68fd61f8dc3707f1a2c58678c9466265fa0cd619ac3359056f7a2774e20f4d2a0cf7b8441d283a50748ccdee33d3e9cbfd189eccbec72fa565f,0x227b4389ec5899dee9559e6e289e1abab31b89598b1b2a2f1b8ade8024038a4036fb7900c3bb950e6d7804a2b949486953489b4b20ae17b2d85970aee155cb1b,0x1867752d753a9d4ea0d9bd74d009b26ae6ad5b0a6f116e248db9176b48166cc409b4d6d35a015a2d5b5604db566daab6d568b55a2d5b56d5b544f154d2a4a89e,0x6b085610ad3442c2216c77946ad8ed9a6d9a6d9a66db3d6d821ef042d96cb65b227b2ea9aea4abaa6be6ea94d6966a59a9652dcd9497365158a7531e358f1aea,0x14eb893aa75c6e371b8dc6e37131a0e35ffee8fff20d07ffd106d8d69158c8ac7276d8fd66804d5f26ee6fae024fa7fd53f23ad59ea8f87131e2468f146fb6310,0x2348d37b31a0d12ecc68341a0d03ebbc1fd90fcc663452c3f3198a50fcc6633198ecf7783fb30fcc6633189eca75634ea954eb8dc6a75e8a56363564d56419b,0x76767676716ccff4ff747125c49716cecf1f1ececf1ecca0bd993f7b30f6e1d59ce1059ce535c99b931654432a4c96485a59096951e293dd193dd1478b676634,0xcadd0656f7eb1cbc4c817ae71b83f1b83f817ae7f4f8f2cafd263fc7169597e8332b6c67d01395d609d15b9483d3eda37dfa0c2f641e9f4f6767676626952a2a,0x6ad5d57b0bc5cfed737b5673399cce5e507f4fa7d3d3d3d283d3e9f4fa76f4c4cb790efe100ce6774d32fefd63dfdf8202ffc6f414c4c4c4c2f130bc4cbfbf,0xa0ac2584b08bc584b0af32375f307afbf67178ce673399c372f11b8dcbcb9efcb9efcb9c60fae7e1be6cdc37673399cce8db6bfda807b5bff6b7fed6255fa05e,0x94800a57e52295f948a4e5ed58a556ee12b1492f14b31493a9d4ea77a69d41e9f4fa767907d4a0a620cef20f4fa7d3e9b399cce673399ccebf6733935fdfa6bf,0x1cea753b8d276749d0bc4ebd27674bfd83d0560f41c6905b9d7dfa74bc4ea753a9de81e815e97afd2f5fa5ee1cd1f2b9e3e25ee1cdc39a709793a9d4ea76305af,0x104e57dac704e27df9eac09cb1b5b5813bf04efc13f8e09cc704d313131328b5a0f4fa70b67906fd07a7d3e9f4fa7d34ea753a9d4ea753b7e9d4edfafbfbfbf41,0x2989d7bf739051a4144020a626265fa6265fdfdfa67a9416e7bf827414ea0a61789898989902f02eb1fe3a6131d1fc715663a3f8f7ff1effe3a6262626461b16,0xdfd52e46a5c8d4c6eb39ecd19ce673d9a33c62b39b527339b537ed4dfb5354b52707b5331989cd7707ce73198cc6633198cc663314c4c4c4c4693131313131ce,0x3ec7239274724e8e472391c8e472391c8e40fc85c3f7dbedf535fdfdfa6bfbfbfbfbfbfbfbfbf72391c8e4aa5c9278e7cd0c0c9e39f355498dcc6e73aa6fea9,0x369696918ef351b3175a366a30dd464fd193f468977da8d46abb70946a35a5a5a5a50ebcdeccc5d7d99bd8377b13fec4ffb27b5f6f67b2595fa7b3d946f64a8b,0x1b4b4b4b4b45bd6969696846231188c46235a5a5a27ed2d13e9f2ea9f4fa7d3e1f8dc3711ad2d2d2d2d2d16f5a2deb4b4b48f89f4fc7c8f9c800fe552ea9fb4])) (by decide +kernel))
  have e8:55 = n56d8.length:=by decide +kernel
  have f9:=S n56cfg (nx:=n56x8) q8 e8 rfl
  have q9:L n56T 9 n56d9:=(f9 n56d9 (Y n56h 1034 2048 [0x56ad5ab56ad81668e491f41477e8eb56a3c4435a8f108ddc93be82eefddd6ad7781a6b5dd1dde061bbf6f77b7b7b7b7b5ff6a94e78f1e47eded4777eded77,0xbfc8ff250bc84b27b64822790f1e52a97bb0dfb8a5b94a794aa1dbf7fa7b9fdad0bbd75ebad619d3daeba319dda7b1d92eba161dc7647fa0bfd04c4623140e3,0xa961bc3752a954afd4aa57efdfbf7f73f52e82a552a954b0cc330cdd750b7f42dfd0b52a954aa5820777b5d77b3ff67fed42fd897b2954aa552c473bb25d764,0x50bf42fd088b422ca1d344307cf44278f7eff7fbfdf73f7a0fecf7ee321f1571a6ee2a0e19a443bd345a22ef1a6f714b445c876ff4390c15334c2e3e28e42a5,0xc16385e7088ce57f7fbfdfeff7fbfdbffdfedfbf7efff7a0feff7fbfdcaa9542c88b7e22df88bfdfeff7fbd34d34d34d1fe9a69a69a69fbfdfeff7074d0c1e3,0x1d340f87c3e1f8427080d584e772b150d5fcaab2a495d3456141e8a9e0f87c3e1f0ff75e0735a69188e119bffcfff41c38346b55ad66b6a496ab5cd5da1cac183,0x9c71c71c71da6cd1da1c71c71c71c1f0fbc1e01f0f87e13187c3ffa081ddfa129c2430fc0b30f87c3e1f9acd6e5624adf9583e1f0f87f4d34bb4d34d34d34d34,0x61a9c34382a7050dfbf824733f9a199c32386270c0d6c4bd04cef43635b1264c9932141e9a69a6907cf4d34d34d34d3439668e993264c8be671c71c7456338e,0x271cb46d672d38e38e38e38e38e993264c9932643a39932682273437399030e64c9933f3f987271311126887a676cc81473264c3c7a64c830705cee81e774383,0x17f7af5e166f0f60698f568f47a3d1e8f4190656ad5ab56de5ab4eeb59c3d1e8f47a4a024a022cc069cc060c9ded2037af69015b015b011e8f47a3d38e38e38e,0x61e1ddc5ff17fc6299c5233b8c3e3876677125f892e31b8c373e23d1e8f47a3d1e8f61c8f47b4e4953924787bda3dbc3d1e8f4f1e1e8f6d419baf5ebd6b7af5e,0x171389c42cdc4bbf25df92f6ae25a2cad25ed6201da925a4be9f4fa7d3c25384871a399dd19fc67f1a0e1c1b3d2347538e47a4625e3128da7d3e9f4f170e2d9f1,0x106836e55475c71c71c71c71c71c71c71c71c71da7d3e799e69f4fa77fa7d3bf7f73f7efdf9e3da7d3e9f4fdcd3e83a7eee79a1dbf7ea5b9fe9f41d3e9f4fa7,0x1b9febc3d3bb5eebb5e1e1dc0d240d068341b7aeb5066f5d6b608320cdd6092b075ec1068341a0d8527768ff75da3fc273b9feeb9fe0f1bfebbfd82fe49fc1a0d,0x7cff75bf75bf7269349a4d8c2778e645ebc7322e645cc816591e7642d642d647dd910e4d90781a0d06f753c3c0d068353c4f0e9b59c0d068361f98341aff5ee,0x49a4d8724d26bfbd7af5ebc2cdef3dd779c59b89b038c9ab49a4d269349b6b6b6b6b6b6b6b6b6b6ab56adbcb569349a4d26c2a3bda7def5ed3ef77deefb8b3f7,0xad7eb7b55fb55e131abc763577eaefd5d6abc3957ed29da522e99487e651f947e51694872515ca43a328789bda4dbc4deed611e3c4d269349b5855856b6b6a4d,0x1ededfbfda78f1e7efdfbfedededed5bdbde7790e56bf]) (by decide +kernel))
  have e9:10 = n56d9.length:=by decide +kernel
  have f10:=S n56cfg (nx:=n56x9) q9 e9 rfl
  have q10:L n56T 10 n56d10:=(f10 n56d10 (Y n56h 1034 2048 [0x13d04ccf1e7f02cdfc1033d028cf1e3c7ad6d6091ad1656bf5a78f1e3d034f48367a40c3d1fe8b748327a1e3c78f41733a0899d058ce7e72d3a0799da1d038ce,0x4f1e3c78f1e]) (by decide +kernel))
  exact AE n56B q10 (by decide +kernel)
def U0:=0xf7807766f0807066
theorem B0:baseOK U0 n56R [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,1,17),(5,8,40)] = true:=by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0:LowN true n56R U0 11 :=
  Bq (show Ag true n56R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m:=0xcb9753) n56B n56L (by decide +kernel))

def raw:Nat:=17834385808392482918
def wit:Circuit:=⟨[⟨.or,[5,2]⟩,⟨.or,[4,3]⟩,⟨.and,[1,0]⟩,⟨.or,[8,3]⟩,⟨.not,[7]⟩,⟨.and,[4,2]⟩,⟨.or,[1,0]⟩,⟨.and,[9,6]⟩,⟨.not,[8]⟩,⟨.or,[14,11]⟩,⟨.and,[12,10]⟩,⟨.or,[16,13]⟩,⟨.and,[17,15]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CI legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=U0) (V:=13) (p0:=1) (p1:=9) (p2:=13) (p3:=15)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_130968__k13

theorem PEqualNP.Outside.V_meta_130968__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17834385808392482918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17834385808392482918 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130968__k13.upper, PEqualNP.Outside.V_meta_130968__k13.lower⟩
