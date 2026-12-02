import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130919__k13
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
theorem CW {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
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
private lemma Ca {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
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
theorem Cc (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem CO {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem CP {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact CO h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem Ah (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem Cd (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,Ah,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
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
private lemma As {w:List Sig} {a:Sig} (h:AK w a) :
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
  rcases As ha with rfl | rfl | ⟨ham,hap⟩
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
  rcases As hb with rfl | rfl | ⟨hbm,hbp⟩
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
theorem Bx {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h=>Bool.noConfusion h)
    unfold Repr
    simp only [Cc] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=Cd d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _=>⟨BN a,BN b⟩)
theorem Ae {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=CP hp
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
      cases d <;> [simp only [ite_false,Bool.false_eq_true,Ah,bit_one,Bool.and_true]; simp only [ite_true,Ah,bit_zero,Bool.or_false]]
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
          exact Bx d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h=>⟨rfl,h⟩)
  · exact (prim true).imp id (fun h=>⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil=>exact Ae (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l=>exact repr_neg (get_rep w i)
private lemma By {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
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
    obtain ⟨l,T,hl,hu,hT⟩:=By ht rep' hs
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
      rw [Ah]; exact congrArg (fun x=>bit i (w.getD a zero) && x) ih
  · induction l with
    | nil=>exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [Ah]; exact congrArg (fun x=>bit i (w.getD a zero) || x) ih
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
theorem An {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem Bu {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem AZ {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h=>inv_inv' a ▸ AZ h,AZ⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x=>h (this.mp x),ite_false]
theorem AY {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:AC u bank a):AC u bank (inv a):=by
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
theorem AP {R u} {bank v} (w:Wire R) (h:AC u bank v):AC u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem CJ {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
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
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h=>AP _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem Bb {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:AC u bank a) (hb:AC u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ AC u bank x ∧ AC u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases AI hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,AY hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,AY hu ha,hb,cost_inv a,rfl⟩
theorem CC {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:AC u bank a) (hb:AC u bank b) :
    ∃ q next,Reach u roots q next ∧ AC u next (comb d a b) ∧
      (∀ v,AC u bank v → AC u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=Bb hd ha hb
  rw [e,← cx,← cy]
  exact CJ roots op hp hx hy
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
    obtain ⟨r,T,hT,hz,inc,le⟩:=CC roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=Bu a (kept kb b rest) ka
    have hlen' := Bu b rest kb
    rw [An] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [An,An]
    omega
def observe (a:Sig):Wire Row:=fun r=>bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem AT (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem Af (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact AT (observe v) ⟨j,hj⟩
theorem Bh (f:Wire Row):observe (table f) = f:=by funext r; exact AT f r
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
theorem Cg (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← Af (neg (table f)),obs_neg,Bh]
theorem CG (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [AT,Ah,AT,AT]; cases d <;> rfl
theorem Ac {u} {bank:List (Wire Row)} {a} (h:AC u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply Ae
    cases b
    · exact Or.inl (bit_ext fun i=>(AT _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i=>(AT _ i).trans (bit_one i).symm)
  · have:=Cg a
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
    rw [List.map_cons,List.map_cons,CG] at sub
    have rep:=Bx d (Ac ha) (Ac hb)
    obtain ⟨k',S',hk,run',sub'⟩:=By (c:=1) run (rep.imp id (fun h=>⟨rfl,h⟩))
      (fun a hm=>(List.mem_cons.mp (sub a hm)).elim (fun e=>List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def AM (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all AM = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [AM,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem CQ {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:AM T = true) (nR:roots.all AM = true)
    (h:Reach u (roots.map observe) p bank) (hit:AC u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=Ac hit
  rw [Af] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [AM,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn=>hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=BW h (Live.stop hp) (fun a ha=>by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,Af,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem AU {u T k S} (h:Live u T k S) {r s:Row}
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
  obtain ⟨v,hv,hd⟩:=AU h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem Ao {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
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
theorem Az {u roots T L} (hp:proper T) (nT:AM T = true) (nR:roots.all AM = true)
    (essential:∀ a ∈ roots,BR T roots a)
    (noRun:AG u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=CQ hp nT nR h ha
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
theorem Aj (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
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
  T < 2 ^ 64 ∧ AM (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all AM = true ∧
  (∀ a ∈ rootsW R,BR (W T) (rootsW R) a) ∧ proper (W T)
theorem Ag {T R E} (h:baseOK T R E = true):BaseP T R:=by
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
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [AM,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [AM,this,Bool.not_false]
  · cases R with
    | nil=>exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:AG u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=Ag hB
  exact Az b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb:∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem Bs {l:List Sig} (h:l.Nodup) (a:Sig) : (l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem CV {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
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
      rw [show rest = (ws.erase a).erase b by rfl,Bs (hn.erase _) b,Bs hn a]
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
    have sc:=Ca tail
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
theorem CL (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem CM {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h=>Or.inl h) (fun h=>Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h=>Or.inl h) (fun h=>h.elim (fun h=>Or.inr (Or.inl ⟨rfl,h⟩)) (fun h=>h.elim (fun h=>Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h=>Or.inr (Or.inr (Or.inr h)))))
theorem CZ {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [Bd,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,CL]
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
theorem CT {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h=>Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e=>W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,AG u (W T) k (s.map W).toFinset
theorem CI (u T k):LevelN u T k []:=fun _ h=>by cases h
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
theorem At {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    AE rows (comb d a b) = comb d (AE rows a) (AE rows b):=by unfold comb; split_ifs <;> rfl
theorem Bq {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (AE rows goal) s (ws.map (AE rows)):=by
  induction h using Run.ind with
  | stop=>exact Run.stop
  | perm p _ ih=>exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih=>simp only [List.map_cons,Bi,At] at ih ⊢; exact Run.two op hd ka kb ih
theorem BJ {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc:¬Constant (AE rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (AE rows)))
    (hl:∀ q bs,Reach u roots q bs → AC u bs (AE rows goal) → L ≤ q) :
    L + mass (ws.map (AE rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=BK nc (Bq rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def Au (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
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
    have e' := AY hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:AC u bank (RF f a)) (hb:AC u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ AC u next (RF f (nb o a b)) ∧ ∀ v,AC u bank v → AC u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,At]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=Bb (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv=>AP _ (hP v hv),?_,fun v hv=>AP _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):AC u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none=>exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a=>exact hP a (List.mem_of_getElem? h)
theorem Cb {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil=>exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv=>AP _ (hP v hv)⟩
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
      have out:=AY hn.1 got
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
  | cons v l ih=>rw [List.map_cons,An]; exact Nat.add_le_add (cn_ok dom v) ih
theorem Bt {f:Row → Row} {d:Nat} (dom:∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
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
theorem CU {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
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
    rw [kid_map,An] at bound
    have m1:=Bt dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=Bt dom kb b (rest.map (RF f))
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
    exact AY hn.1 (hP x hx)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ:∀ s ∈ Z,Au u R T s)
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
  obtain ⟨bank,b1,b2⟩:=Cb q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using Bn dom b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r=>bit (f r) a
theorem AO (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=AT _ _
theorem CR (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [AO,bit_bin]
theorem CS (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [AO,AO,hr] at he
  exact he
theorem BE (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (AO f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (AO f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem CD {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=CS f onto
  obtain ⟨fz,fo⟩:=BE f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e=>p.1 (inj (e.trans fz.symm)),fun e=>p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp=>simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,CR] at fresh ih ⊢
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
def CB (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem BF:∀ (i:Fin 5) (r:Row),CB i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold CB; decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,AO,bit_W]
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
theorem Bw:∀ (l:List Nat) (_hl:∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h=>h
  | i :: l,hl,a,b,h=>by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl':∀ j ∈ l,j < 5:=fun j hj=>hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=Bw l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [AO,AO,(BF ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i=>Nat.blt i 5) && Nat.beq (permN l T) T
theorem CN {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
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
      have r2:=CD run (sig i) onto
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
theorem Ak (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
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
  have hadd:=Ak (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem Ai {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem AW (a b i:Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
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
  rw [AW,Nat.testBit_two_pow_sub_one]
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
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,Aj]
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
    simp only [List.map_cons,packU,tb_lor,Aj]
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
theorem Aq (w:Nat):∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | []=>by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs=>by
    have ih:=Aq w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,Aj]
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
    simp only [List.map_cons,packVraw,tb_lor,Aj]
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
  · obtain ⟨v,hv,hvp,hvq⟩:=Ao run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=AU run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
abbrev Index (α:Type):=BinaryTree (Sum (List α) Nat)
abbrev Index.leaf (xs:List α):Index α := .node (.inl xs) .nil .nil
abbrev Index.branch (mid:Nat) (left right:Index α):Index α := .node (.inr mid) left right
def Am:Nat → Nat → List α → Index α
  | 0,_,xs=>Index.leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then Index.leaf xs else
      let mid:=Nat.div n 2
      Index.branch mid (Am fuel mid (xs.take mid)) (Am fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l:List α):Index α:=Am 16 l.length l
def get16:Index α → Nat → Option α
  | .nil,_=>none
  | .node (.inl xs) _ _,i=>nth xs i
  | .node (.inr mid) l r,i=>if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten:Index α → List α
  | .nil=>[]
  | .node (.inl xs) _ _=>xs
  | .node (.inr _) left right=>Index.flatten left ++ Index.flatten right
theorem Ar {tree:Index α} {i:Nat} {x:α} (h:get16 tree i = some x) :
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
theorem BV (xs:List α) (fuel n:Nat):Index.flatten (Am fuel n xs) = xs:=by
  induction fuel generalizing xs n with
  | zero=>rfl
  | succ fuel ih =>
    simp only [Am]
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
def Al (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:Index CutV) (kwms:Index KwM) (perms:List (List Nat)) (nx:Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_=>true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none=>false
    | some hs' => Al u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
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
theorem CK {u R T t k next o rest a b ja jb i} {ct:Index CutV} {nx:Index (List Nat)} (ht:TabsP u R T t)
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
        apply CN l hsym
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
              exact hd.1 ⟨y,hy,Bw l hlt5 he⟩
          exact hgen _ (CZ nk)
        have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
          rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
          have hle:=List.toFinset_card_le (s.map W)
          rw [List.length_map] at hle
          exact hle
        rw [Finset.eq_of_subset_of_card_le hsub hcard]
        exact hn s (hnx ▸ Ar hn1)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 ct i with
    | none=>rw [hg] at hi; exact Bool.noConfusion hi
    | some q=>rw [hg] at hi; exact CU (ht.1 q (hct ▸ Ar hg)) ho4 nk hi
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
  have hvw:vw < 2 ^ (M * N):=BA N M (packVraw w (Q.map (Nat.pow 2))) (Aq w Q)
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
    rw [BB N M (packVraw w (Q.map (Nat.pow 2))) (Aq w Q) i j hi hj,BO w Q j hj]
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
theorem CA (u:Bool) (P Q:List Nat):∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_=>Be u P Q
  | x :: xs,hxs=>by
    have ih:=CA u P Q xs (fun y hy=>hxs y (List.mem_cons_of_mem _ hy))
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
theorem AN (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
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
      · exact CK ht hct hnx hn ho4 nk sub hi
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
    rcases CM hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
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
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (AJ hkR hkz) (AN (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hkb; rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) hka; rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h:=AJ (AJ hkR hkz) (AJ hka hkb); rwa [List.append_assoc] at h) (AN (prefWs ++ bsWs) a b z true true) h1
theorem CE {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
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
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@Ai ua ub _ ha.1) (@Ai va vb _ ha.2.1) (fun i j hi hj=>by
              rw [AW,AW,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=AQ hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.cond_false] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@Ai ub ua _ hb.1) (@Ai vb va _ hb.2.1) (fun i j hi hj=>by
              rw [AW,AW,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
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
      have hsuf:=CA u P Q tl htl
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
  have b:=Ag hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,Bool.cond_true] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.cond_false] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=CT ha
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
    apply CV ndW hTm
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
      exact CE ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have hfl:=CW hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem Ay {u R T E t k next} {ct:Index CutV} {nx:Index (List Nat)} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hct : (Index.flatten ct) = t.cuts) (hnx : (Index.flatten nx) = next)
    (hn:∀ sx ∈ next,AG u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    Al u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h=>by cases h
  | s :: ss,hs,hl,st,hst=>by
    unfold Al at hl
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
    (h:Al u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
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
theorem Bz (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩=>exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩=>exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩=>exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩=>exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩=>exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩=>exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem Ce (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6=>r.val.testBit i.val:=funext (Bz r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat):∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,Ce]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates AH).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,Bo _ _ _ (fun g hg=>(h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem Br (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by
  rw [Bz]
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
theorem CF (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [Br]
  match i with
  | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
theorem CH {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates AH).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq' : (execute C.gates AH).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← CF x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes:∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k AH.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=Ag hB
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
  have nd:AH.Nodup:=(Ag hB).2.2.1
  have steps:=list_run run AH nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=BK (Aa (Ag hB).2.2.2.2.2) steps (AH.map observe) Reach.start (fun _ h=>Or.inl h)
  have bound:=low q bank built hit
  omega
theorem CX (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle:∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i=>a.getD i false) = true →
    g.op.eval (g.inputs.map fun i=>b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem AX (gs:List Gate) (hgs:∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact CX g (hgs g (List.mem_cons_self ..)) a b hle hj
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
        AX C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (Av p0 p1 h01) C.output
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
        AX pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (Av p0 p1 h01)
      have hpre12:∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (Av p1 p2 h12)
      have hpre23:∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        AX pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (Av p2 p3 h23)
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
          apply AX post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=Ad g hgop hpre01 hv1
        have hstep01:=Bg l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply AX post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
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
def CY (base width:Nat) (words:List Nat):List Nat :=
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
    (h:BM R T R' G d vs m fl = true):Au true R T (d,k,vs,fl):=by
  have bp:=Ag b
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
        exact AY rfl av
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
      have hh:=AY rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
def U (b n:Nat) (ws:List Nat):List Nat:=CY b n ws
abbrev PackedIx:=Nat × Nat × Nat × Index Nat
def WX (len b n:Nat) (ws:List Nat):PackedIx :=
  (len,Nat.log2 b,n,toC16 ws)
def Bv (dict:PackedIx) (i:Nat):Option Nat :=
  let (len,bits,width,words):=dict
  bif Nat.blt i len then
    (get16 words (Nat.div i width)).map fun word =>
      Nat.land (Nat.shiftRight word (Nat.mul bits (Nat.mod i width))) (Nat.sub (Nat.shiftLeft 1 bits) 1)
  else none
def PX (radix len b n:Nat) (ws:List Nat):Nat × PackedIx :=
  (radix,WX len b n ws)
def AV (w:Nat):Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (stride len b n:Nat) (ws:List Nat):List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s:=Nat.div w stride
    let a:=AV w
    let d:=AV (Nat.div w 256)
    (Nat.div s 8,match Nat.mod s 8 with
      | 0=>[]
      | 1=>[a]
      | 2=>[a,d]
      | 3=>[a,d,AV (Nat.div w 65536)]
      | _=>[a,d,AV (Nat.div w 65536),AV (Nat.div w 16777216)])
def JC (base:Nat):Nat → Nat → List (Nat × List (Nat × Nat × Nat))
  | 0,_=>[]
  | fuel + 1,w =>
    let head:=Nat.mod w base
    let count:=Nat.mod head 8
    let rest:=Nat.div w base
    let gates:=(hintWord 256 count rest).map AV
    (Nat.div head 8,gates) :: JC base fuel (Nat.div rest (Nat.pow 256 count))
def wireRows (dict:PackedIx) (bound:Nat):List Nat → List Nat → List (List Nat)
  | [],acc=>[acc.reverse]
  | x :: xs,acc =>
    bif Nat.blt x bound then wireRows dict bound xs ((Bv dict x).getD 0 :: acc)
    else
      let row:=acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict:PackedIx) (bound:Nat) (ws:List Nat):List (List Nat) :=
  wireRows dict bound ws []
abbrev L:=LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z:=CI true
theorem A {T k d e} (hd:L T k d) (he:L T k e):L T k (d ++ e):=BZ hd he
def Ap:Index α → Index α
  | .nil => .nil
  | .node (.inl xs) _ _=>toC16 xs
  | .node (.inr n) l r=>Index.branch n (Ap l) (Ap r)
theorem BY (xs:Index α) : (Ap xs).flatten = xs.flatten:=by
  induction xs with
  | nil=>rfl
  | node t l r hl hr =>
    cases t with
    | inl xs=>exact BV xs 16 xs.length
    | inr n=>simp only [Ap,Index.branch,Index.flatten,hl,hr]
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx:Index (List Nat)}
    (hc:DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp:L T k prev) (hn:nl = prev.length) (hx:Index.flatten nx = prev)
    (d:List (List Nat)) (hs:List Nat)
    (h:Al true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms (Ap nx) d hs = true) :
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
    else match Bv pairs.2 (Nat.sub h base) with
      | some v=>[Nat.div v pairs.1,Nat.mod v pairs.1]
      | none=>[]
abbrev AA R T (ss:List SliceD) := ∀ s ∈ ss,Au true R T s
theorem zNil {R T}:AA R T []:=fun _ h=>by cases h
theorem zCons {R T s ss} (h:Au true R T s) (hs:AA R T ss) :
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
def Wd:PackedIx:=WX 287 18446744073709551616 32 [0xff000000ff000000fa00fafafafafa00fa00fa00fa00fa00f000f0fff0fff000f000f000f000f000cccccc00cccccc00cc00cccccccccc00cc00cc00cccccc00cc00cc00cc00cc00cc00c0ccccc0c000cc00c000cc00c000cc0000cccc000000aa00aa00aa00aa0044cccc0044cccc000f00000f0f00000000cccccccccccc0000cccc0000cccc000000cc0000cccc00000000ffff000000000000fffafffa00000000fff0fff000000000ffccffc000000000ffaaffaa00000000ff00ff0000000000fafafafa00000000fa00fa0000000000cccccccc00000000ccccc0c000000000cc00cc0000000000aaaaaaaa0000000033003f00000000000f000f00,0x11001500110015000f0f0f0f0f000f000f0f0f0f0a0a0a0a0f0f0f0f000000000f0f0f000f0f00000f0f00000f0f00000f0a0f0a0f0a0f0a0f000f000f000f000f000f000c0000000f000f00000000000c0c0c0c0c0c0c0c0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a0a0a0a0000ffff000005ff05fffa00fa0005ff05ff0000000005ff000005ff000005fa05fa05fa05fa05aa05aa05aa05aa050f0000050f000005050505fafafafa0505050505000500050505050000000005000500ff00ff0005000500fa00fa0005000500cd00cd00050005000500050004cc04cccccccccc00ff00ff00cc00c000ff00ff0000000000ff00f0fffff0f000ff0000ffff0000,0x88888888cccccccc888888888888888855ff000055ff00005555dddd0000cccc555555555050505055555555444440405555555500000000555500005555000055505550505050505544554044444040550055005500550055005500500050005500550044004000550055001100110050f050f050f050f050505050505050504c4c4c4c4c4c4c4c44cc44cc44cc44cc4444cccc4444cccc4444cccc0000cccc44444444cccccccc44444444444444444444404044444040440044004400440033333f3f0000000033003f0033003f0033003300ff00ff00330033003300330030303030303030302222aaaa2222aaaa22222222222222222020202020202020,0xc8c8c0c0ccccc0c0c4ccc0c0c4ccc0c0c0f0c0f0c0f0c0f0c0ccc0ccccccccccc0ccc0c0ccccc0c0c0c0c0c0c0c0c0c0bbbbbfbf00000000bb00bb00bb00bb00b0b0b0b0b0b0b0b0afafafafaaaaaaaaafaaafaaafaaafaaafaaafaaaaaaaaaaaaeeaaeeeeeeeeeeaaeeaaeaaaeeaaeaaaaaaaaaffffaaaaaaaaaaaaffaaffaaaaaaaaaaeeeeeeeeaaaaaaaaeeeeeaeaaaaaaaaaafaaafaaaaaaaaaaaaaaaaaaaaaaaaaa00000000aaaaa0a0fffff0f0aaaa0000ffff0000aaaa0000aaaa0000aa88aa88aa88aa88aa00aa00ff00ff00aa00aa00aa00aa00a8a8a8a8a8a8a8a8a0aaa0aaa0aaa0aaa0a0a0a0a0a0a0a08a8a8a8a8a8a8a8a88aa88aa88aa88aa,0xeaeaeaeaeaeaeaeae0e0e0e0e0e0e0e0ddddd5d5ccccc0c0dddd5555cccc0000ddccd5c0ddccd5c0dd00d500cc00c000dcdcdcdcdcdcdcdcd0d0d0d0d0d0d0d0cfcccfcccfcccfcccececececececececccccccccccccccccccccccccc00cc00cccccccc88888888cccccccc44444444cccccccc00cc00cccccccccc0000cccccccccccc00000000cccccc00cccc0000ccccc0c0ccccc0c0ccccc0c000000000cccc0000cccc0000ccc8ccc8ccc8ccc8ccc8c0c0ccc8c0c0cc88cc88cc88cc88cc44cc44cc44cc44cc00cccccc00cccccc00cccc0000cccccc00cc00cccccccccc00cc00cc00cc00cc00c000cc00c000c8c8c8c8ccccccccc8c8c8c8ccc8ccc8,0xfa32fa3232323232fa00fa00ff00ff00fa00fa00fe00fe00fa00fa00fafafafafa00fa00fa00fa00fa00fa0005000500fa00fa0000000000f5fff0f0f5fff0f0f5f5f5f5f0f0f0f0f5f5f5f500000000f500f500f000f000f2f2f2f2f2f2f2f2f0fff0fff0f0f0f0f0fff0f0fffff0f0f0fcf0fcfcfcfcfcf0fcf0f0fcfcf0f0f0fcf0f0f0fcf0f0f0faf0faf0faf0faf0f0f0f0fff0fff0f0f0f0f0fafafafaf0f0f0f0f0f0f0f0f0f00000f0f00000f000f000ff00ff00f000f000f000f000eeeeeeeeeeeeeeeeeeeeeeeeaaaaaaaaeeeeeaeaeeeeeaeaeeeeaaaaeeeeaaaaeecceecceecceecceeccaa00eeccaa00eeaaeeaaeeaaeeaaecececececececec,0xff30ff30fc303030ff30ff3030303030ff0f0000ff0f0000ff05ff05fa00fa00ff05ff0500000000ff00ffff00000000ff00ffcc0000ccccff00ff00ff00ff00ff00ff00fa00fa00ff00ff00f000f000ff00ff00ee00ea00ff00ff00cc00c000ff00ff00cc000000ff00ff00aa00aa00ff00ff0033003300ff00ff0005000500ff00ff0000000000ff000000ff000000fcfcfcfcfcfcfcfcfcccfcccfcccfcccfafffafffafafafafafffaff00000000fafefafefefefefefafafafafffafffafafafafafafafafafafafafafa00fa00fafafafaf0f0f0f0fafafafa00fa00fafafafafa00000000fafaf0f0fffff0f0fafa0000ffff0000faf0faf0faf0faf0,0xfff0fff0f0f0f0f0fff0fff000000000fff0ff00fff0ff00ffeeffeaeeeeeaeaffeeffaaeeeeaaaaffccffccffccffccffccffccccccccccffccffcc00cc00ccffccffc0ffccffc0ffccffc0ccccc0c0ffccffc000cc00c0ffccffc000000000ffccff00cccc0000ffc0ffc0ccc0c0c0ffc0ffc0c0c0c0c0ffaaffaaffaaffaaffaaffaafaaafaaaffaaffaaf0a0f0a0ffaaffaaeeaaeaaaffaaffaaaaaaaaaaffaaffaa05000500ffaaffaa00000000ffaaff00ffaaff00ffaaf0a0ffaaf0a0ffaaaaaaffaaaaaaffaa3322ffaa3322ffaa0000ffaa0000ff55ff5500000000ff550000ff550000ff44ff4444444444ff33ff3f00000000ff33ff3300000000,0xffffffffff00ff00fffffffffafafafafffffffffa00fa00fffffffff0f0f0f0ffffffffccccc0c0ffffffffaaaaaaaaffffffff44444040ffffffff0a0a0a0affffffff05000500ffffffff00ff0000ffffffff00fa00faffffffff00cc00ccffffffff00cc00c0ffffffff00aa00aaffffffff00000000ffffff00ffff0000ffffff0000ff0000fffff0f0fffff0f0ffffaaaaaaaaaaaaffff0000ffff0000ffff000000000000fffcfff0fcfcf0f0fffafffafffafffafffafffafafafafafffafffa05000500fffafffa00000000fffaf0f0fffaf0f0fffa0000fffa0000fff0fff0fff0fff0fff0fff0fcf0f0f0fff0fff0faf0faf0]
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
theorem n0cfg:Cf n0R n0T n0E n0t 0 3 5 n0X:=AD n0B n0tp (AB _ _) (by decide +kernel)
def n0w:Code:=K 23 0x7c9868 512 455 [0x4fa54f4772510e5eab8fc814e6c]
def n0d1:=F Wd 287 (Y n0w 303 512 [0x2ff1c])
def n0x1:=(B n0d1)
def n0d2:=F Wd 287 (Y n0w 303 512 [0xa54dcc9bc8b])
def n0x2:=(B n0d2)
def n0d3:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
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
  exact AF n0B q3 (by decide +kernel)
def n1T:=0x6a6a6a6a6a6a6a6a
def n1R:List Nat:=[0,1,2]
def n1E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem n1B:Bp n1T n1R n1E:=by decide +kernel
def n1Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok:AA n1R n1T n1Z :=
  zNil
def n1C:=(BC [])
def n1X:=cutIndex n1Z n1C
def n1t:Tabs:=((Index.flatten n1C).map (mkCut true n1Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp:TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg:Cf n1R n1T n1E n1t 0 4 4 n1X:=AD n1B n1tp (AB _ _) (by decide +kernel)
def n1w:Code:=K 15 0x7918 512 455 [0x90c7d5635361ea5e95]
def n1d1:=F Wd 287 ((U 128 73 [0x3d6c]).take 2)
def n1x1:=(B n1d1)
def n1d2:=F Wd 287 (Y n1w 303 512 [0x9f9713])
def n1x2:=(B n1d2)
def n1d3:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L:Lo n1R n1T 4:=by
  have f1:=S n1cfg (nx:=B []) (nl:=0) (Z n1T 0) rfl rfl
  have q1:L n1T 1 n1d1:=(f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n1d1.length:=by decide +kernel
  have f2:=S n1cfg (nx:=n1x1) q1 e1 rfl
  have q2:L n1T 2 n1d2:=(f2 n1d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n1d2.length:=by decide +kernel
  have f3:=S n1cfg (nx:=n1x2) q2 e2 rfl
  have q3:L n1T 3 n1d3:=(f3 n1d3 (U 8 170 [0x306a]) (by decide +kernel))
  exact AF n1B q3 (by decide +kernel)
def n2T:=0x788078807880788
def n2R:List Nat:=[0,1,2,3]
def n2E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n2B:Bp n2T n2R n2E:=by decide +kernel
def n2z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n2Z:List SliceD:=n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok:AA n2R n2T n2Z :=
  (show AA n2R n2T n2z0 from zCons (mkMap (m:=0x6421) n0B n0L (by decide +kernel)) (zNil))
def n2C:=(BC (JC 16 3 0x4714410))
def n2X:=cutIndex n2Z n2C
def n2t:Tabs:=((Index.flatten n2C).map (mkCut true n2Z),[],[],[3,7,8,9,10],[0,1,2,4,5,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp:TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg:Cf n2R n2T n2E n2t 3 5 11 n2X:=AD n2B n2tp (AB _ _) (by decide +kernel)
def n2w:Code:=K 9 0x1c4 512 455 [0x95364bdb0ab]
def n2d4:=F Wd 287 (Y n2w 303 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L:Lo n2R n2T 5:=by
  have f4:=S n2cfg (nx:=B []) (nl:=0) (Z n2T 3) rfl rfl
  have q4:L n2T 4 n2d4:=(f4 n2d4 (U 4 256 [0x2400]) (by decide +kernel))
  exact AF n2B q4 (by decide +kernel)
def n3T:=0x1e1e1e1e1e1e1e1e
def n3R:List Nat:=[0,1,2]
def n3E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem n3B:Bp n3T n3R n3E:=by decide +kernel
def n3Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok:AA n3R n3T n3Z :=
  zNil
def n3C:=(BC [])
def n3X:=cutIndex n3Z n3C
def n3t:Tabs:=((Index.flatten n3C).map (mkCut true n3Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp:TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg:Cf n3R n3T n3E n3t 0 4 4 n3X:=AD n3B n3tp (AB _ _) (by decide +kernel)
def n3w:Code:=K 13 0x1b18 512 455 [0x2ae5e418fa54d8a7]
def n3d1:=F Wd 287 ((U 256 64 [0xaba7]).take 2)
def n3x1:=(B n3d1)
def n3d2:=F Wd 287 (Y n3w 303 512 [0x70e23e5])
def n3x2:=(B n3d2)
def n3d3:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L:Lo n3R n3T 4:=by
  have f1:=S n3cfg (nx:=B []) (nl:=0) (Z n3T 0) rfl rfl
  have q1:L n3T 1 n3d1:=(f1 n3d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n3d1.length:=by decide +kernel
  have f2:=S n3cfg (nx:=n3x1) q1 e1 rfl
  have q2:L n3T 2 n3d2:=(f2 n3d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2:3 = n3d2.length:=by decide +kernel
  have f3:=S n3cfg (nx:=n3x2) q2 e2 rfl
  have q3:L n3T 3 n3d3:=(f3 n3d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact AF n3B q3 (by decide +kernel)
def n4T:=0x2c2c2c2c2c2c2c2c
def n4R:List Nat:=[0,1,2]
def n4E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n4B:Bp n4T n4R n4E:=by decide +kernel
def n4Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok:AA n4R n4T n4Z :=
  zNil
def n4C:=(BC [])
def n4X:=cutIndex n4Z n4C
def n4t:Tabs:=((Index.flatten n4C).map (mkCut true n4Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp:TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg:Cf n4R n4T n4E n4t 0 3 5 n4X:=AD n4B n4tp (AB _ _) (by decide +kernel)
def n4w:Code:=K 21 0x1f2164 512 455 [0x1b0c45020c7d569597a9d3c99]
def n4d1:=F Wd 287 (Y n4w 303 512 [0xa0e2])
def n4x1:=(B n4d1)
def n4d2:=F Wd 287 (Y n4w 303 512 [0x1526cf6d76c7])
def n4x2:=(B n4d2)
def n4d3:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L:Lo n4R n4T 4:=by
  have f1:=S n4cfg (nx:=B []) (nl:=0) (Z n4T 0) rfl rfl
  have q1:L n4T 1 n4d1:=(f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n4d1.length:=by decide +kernel
  have f2:=S n4cfg (nx:=n4x1) q1 e1 rfl
  have q2:L n4T 2 n4d2:=(f2 n4d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:4 = n4d2.length:=by decide +kernel
  have f3:=S n4cfg (nx:=n4x2) q2 e2 rfl
  have q3:L n4T 3 n4d3:=(f3 n4d3 (U 4 256 [0x63]) (by decide +kernel))
  exact AF n4B q3 (by decide +kernel)
def n5T:=0x7a807a807a807a8
def n5R:List Nat:=[0,1,2,3]
def n5E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n5B:Bp n5T n5R n5E:=by decide +kernel
def n5z0:List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,4,[3,0,1],false)]
def n5Z:List SliceD:=n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok:AA n5R n5T n5Z :=
  (show AA n5R n5T n5z0 from zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x2064) n1B n1L (by decide +kernel)) (zNil)))))
def n5C:=(BC (JC 32 4 0xc2010))
def n5X:=cutIndex n5Z n5C
def n5t:Tabs:=((Index.flatten n5C).map (mkCut true n5Z),[],[],[3,5,7,8,9,10],[0,1,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp:TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg:Cf n5R n5T n5E n5t 4 6 10 n5X:=AD n5B n5tp (AB _ _) (by decide +kernel)
def n5w:Code:=K 9 0x1c4 512 455 [0x95364bdb0ab]
def n5d5:=F Wd 287 (Y n5w 303 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L:Lo n5R n5T 6:=by
  have f5:=S n5cfg (nx:=B []) (nl:=0) (Z n5T 4) rfl rfl
  have q5:L n5T 5 n5d5:=(f5 n5d5 (U 4 256 [0xff002005555004]) (by decide +kernel))
  exact AF n5B q5 (by decide +kernel)
def n6T:=0x3ec03ec03ec03ec
def n6R:List Nat:=[0,1,2,3]
def n6E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n6B:Bp n6T n6R n6E:=by decide +kernel
def n6z0:List SliceD:=[(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[0,3,2],false)]
def n6Z:List SliceD:=n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok:AA n6R n6T n6Z :=
  (show AA n6R n6T n6z0 from zCons (mkMap (m:=0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x6421) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n4B n4L (by decide +kernel)) (zNil))))
def n6C:=(BC (JC 32 6 0x11c2c2882440c100))
def n6X:=cutIndex n6Z n6C
def n6t:Tabs:=((Index.flatten n6C).map (mkCut true n6Z),[],[[]],[2,3,5,6,7,8,9],[0,1,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp:TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg:Cf n6R n6T n6E n6t 6 7 9 n6X:=AD n6B n6tp (AB _ _) (by decide +kernel)
def n6w:Code:=K 23 0x7c8e44 512 455 [0x8fcbe43023633150380da55b0ab]
def n6h:Code:=K 13 0x1ec0 8 1365 [0x1a3a50]
def n6d3:=F Wd 287 ((U 256 64 [0xd8ccab6c]).take 4)
def n6x3:=(B n6d3)
def n6d4:=F Wd 287 (Y n6w 303 512 [0x278bc34bfc175fc165])
def n6x4:=(B n6d4)
def n6d5:=F Wd 287 (Y n6w 303 256 [0x60b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L:Lo n6R n6T 6:=by
  have f3:=S n6cfg (nx:=B []) (nl:=0) (Z n6T 2) rfl rfl
  have q3:L n6T 3 n6d3:=(f3 n6d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3:1 = n6d3.length:=by decide +kernel
  have f4:=S n6cfg (nx:=n6x3) q3 e3 rfl
  have q4:L n6T 4 n6d4:=(f4 n6d4 (U 8 170 [0x21660d048]) (by decide +kernel))
  have e4:4 = n6d4.length:=by decide +kernel
  have f5:=S n6cfg (nx:=n6x4) q4 e4 rfl
  have q5:L n6T 5 n6d5:=(f5 n6d5 (Y n6h 6 16 [0x17f6f9f8f555550c600c]) (by decide +kernel))
  exact AF n6B q5 (by decide +kernel)
def n7T:=0x8f008f008f008f0
def n7R:List Nat:=[0,1,2,3]
def n7E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem n7B:Bp n7T n7R n7E:=by decide +kernel
def n7z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n7Z:List SliceD:=n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok:AA n7R n7T n7Z :=
  (show AA n7R n7T n7z0 from zCons (mkMap (m:=0x6421) n4B n4L (by decide +kernel)) (zNil))
def n7C:=(BC (JC 16 5 0x4314012212110))
def n7X:=cutIndex n7Z n7C
def n7t:Tabs:=((Index.flatten n7C).map (mkCut true n7Z),[],[],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp:TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg:Cf n7R n7T n7E n7t 5 5 11 n7X:=AD n7B n7tp (AB _ _) (by decide +kernel)
def n7w:Code:=K 9 0x1c4 512 455 [0x95364bdb0ab]
def n7d4:=F Wd 287 (Y n7w 303 256 [0x63b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L:Lo n7R n7T 5:=by
  have f4:=S n7cfg (nx:=B []) (nl:=0) (Z n7T 3) rfl rfl
  have q4:L n7T 4 n7d4:=(f4 n7d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n7B q4 (by decide +kernel)
def n8T:=0x3fc8c0003fc8c0
def n8R:List Nat:=[0,1,2,3,4]
def n8E:List (Nat × Nat × Nat):=[(0,10,11),(1,4,6),(2,2,6),(3,3,11),(4,0,16)]
theorem n8B:Bp n8T n8R n8E:=by decide +kernel
def n8z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,6,[1,2,3,4],false)]
def n8Z:List SliceD:=n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok:AA n8R n8T n8Z :=
  (show AA n8R n8T n8z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n5B n5L (by decide +kernel)) (zNil)))
def n8C:=(IC 16 (BC (JC 16 16 0x45944963962961960943942941940923922921920980)) (BC (JC 16 10 0x6b96a9699689679669659649479469)))
def n8X:=cutIndex n8Z n8C
def n8t:Tabs:=((Index.flatten n8C).map (mkCut true n8Z),[],[],[6,7,11,14,15,16,17,18,19,20,21],[0,1,2,3,4,5,8,9,10,12,13,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp:TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg:Cf n8R n8T n8E n8t 26 11 21 n8X:=AD n8B n8tp (AB _ _) (by decide +kernel)
def n8w:Code:=K 11 0x724 512 455 [0x1b0ab4a9b25f0b]
def n8h:Code:=K 53 0x1f9327264f2628 32 819 [0x6717b56939460f7358b525073146408b40]
def n8d6:=F Wd 287 (Y n8w 303 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L:Lo n8R n8T 7:=by
  have f6:=S n8cfg (nx:=B []) (nl:=0) (Z n8T 5) rfl rfl
  have q6:L n8T 6 n8d6:=(f6 n8d6 (Y n8h 26 32 [0x1fdfbcfdd79c7edbacbcd38c3f5db4dd4a55631124804920]) (by decide +kernel))
  exact AF n8B q6 (by decide +kernel)
def n9T:=0xacacacacacacacac
def n9R:List Nat:=[0,1,2]
def n9E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem n9B:Bp n9T n9R n9E:=by decide +kernel
def n9Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok:AA n9R n9T n9Z :=
  zNil
def n9C:=(BC [])
def n9X:=cutIndex n9Z n9C
def n9t:Tabs:=((Index.flatten n9C).map (mkCut true n9Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp:TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg:Cf n9R n9T n9E n9t 0 4 4 n9X:=AD n9B n9tp (AB _ _) (by decide +kernel)
def n9d2:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L:Lo n9R n9T 3:=by
  have f2:=S n9cfg (nx:=B []) (nl:=0) (Z n9T 1) rfl rfl
  have q2:L n9T 2 n9d2:=(f2 n9d2 (U 2 512 []) (by decide +kernel))
  exact AF n9B q2 (by decide +kernel)
def n10T:=0xeefaeefaeefaeefa
def n10R:List Nat:=[0,1,2,3]
def n10E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n10B:Bp n10T n10R n10E:=by decide +kernel
def n10Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok:AA n10R n10T n10Z :=
  zNil
def n10C:=(BC [])
def n10X:=cutIndex n10Z n10C
def n10t:Tabs:=((Index.flatten n10C).map (mkCut true n10Z),[],[],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp:TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg:Cf n10R n10T n10E n10t 0 12 4 n10X:=AD n10B n10tp (AB _ _) (by decide +kernel)
def n10d3:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L:Lo n10R n10T 4:=by
  have f3:=S n10cfg (nx:=B []) (nl:=0) (Z n10T 2) rfl rfl
  have q3:L n10T 3 n10d3:=(f3 n10d3 (U 2 512 []) (by decide +kernel))
  exact AF n10B q3 (by decide +kernel)
def n11T:=0xaac0aac0aac0aac0
def n11R:List Nat:=[0,1,2,3]
def n11E:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n11B:Bp n11T n11R n11E:=by decide +kernel
def n11z0:List SliceD:=[(0xcccc,3,[0,2,3],false)]
def n11Z:List SliceD:=n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok:AA n11R n11T n11Z :=
  (show AA n11R n11T n11z0 from zCons (mkMap (m:=0x6412) n9B n9L (by decide +kernel)) (zNil))
def n11C:=(BC (JC 16 1 0x0))
def n11X:=cutIndex n11Z n11C
def n11t:Tabs:=((Index.flatten n11C).map (mkCut true n11Z),[],[],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp:TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg:Cf n11R n11T n11E n11t 1 6 10 n11X:=AD n11B n11tp (AB _ _) (by decide +kernel)
def n11d3:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L:Lo n11R n11T 4:=by
  have f3:=S n11cfg (nx:=B []) (nl:=0) (Z n11T 2) rfl rfl
  have q3:L n11T 3 n11d3:=(f3 n11d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n11B q3 (by decide +kernel)
def n12T:=0xeacaeacaeacaeaca
def n12R:List Nat:=[0,1,2,3]
def n12E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem n12B:Bp n12T n12R n12E:=by decide +kernel
def n12Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok:AA n12R n12T n12Z :=
  zNil
def n12C:=(BC [])
def n12X:=cutIndex n12Z n12C
def n12t:Tabs:=((Index.flatten n12C).map (mkCut true n12Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp:TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg:Cf n12R n12T n12E n12t 0 9 7 n12X:=AD n12B n12tp (AB _ _) (by decide +kernel)
def n12d3:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L:Lo n12R n12T 4:=by
  have f3:=S n12cfg (nx:=B []) (nl:=0) (Z n12T 2) rfl rfl
  have q3:L n12T 3 n12d3:=(f3 n12d3 (U 2 512 []) (by decide +kernel))
  exact AF n12B q3 (by decide +kernel)
def n13T:=0xeacaeac0eacaeac0
def n13R:List Nat:=[0,1,2,3,4]
def n13E:List (Nat × Nat × Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,1,17)]
theorem n13B:Bp n13T n13R n13E:=by decide +kernel
def n13Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok:AA n13R n13T n13Z :=
  zNil
def n13C:=(BC [])
def n13X:=cutIndex n13Z n13C
def n13t:Tabs:=((Index.flatten n13C).map (mkCut true n13Z),[],[],[6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,8,10,12,16,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp:TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg:Cf n13R n13T n13E n13t 0 16 16 n13X:=AD n13B n13tp (AB _ _) (by decide +kernel)
def n13w:Code:=K 11 0x724 512 455 [0x1b0ab4a9b25f0b]
def n13d4:=F Wd 287 (Y n13w 303 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L:Lo n13R n13T 5:=by
  have f4:=S n13cfg (nx:=B []) (nl:=0) (Z n13T 3) rfl rfl
  have q4:L n13T 4 n13d4:=(f4 n13d4 (U 2 512 []) (by decide +kernel))
  exact AF n13B q4 (by decide +kernel)
def n14T:=0x1eee1eee1eee1eee
def n14R:List Nat:=[0,1,2,3]
def n14E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n14B:Bp n14T n14R n14E:=by decide +kernel
def n14z0:List SliceD:=[(0xf0f0,4,[0,1,3],false)]
def n14Z:List SliceD:=n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok:AA n14R n14T n14Z :=
  (show AA n14R n14T n14z0 from zCons (mkMap (m:=0x6142) n3B n3L (by decide +kernel)) (zNil))
def n14C:=(BC (JC 16 4 0x2312210211))
def n14X:=cutIndex n14Z n14C
def n14t:Tabs:=((Index.flatten n14C).map (mkCut true n14Z),[],[],[1,2,3,5,6,7,9,10,11,12],[0,4,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp:TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg:Cf n14R n14T n14E n14t 4 10 6 n14X:=AD n14B n14tp (AB _ _) (by decide +kernel)
def n14d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L:Lo n14R n14T 5:=by
  have f4:=S n14cfg (nx:=B []) (nl:=0) (Z n14T 3) rfl rfl
  have q4:L n14T 4 n14d4:=(f4 n14d4 (U 4 256 [0x55780]) (by decide +kernel))
  exact AF n14B q4 (by decide +kernel)
def n15T:=0x606060606060606
def n15R:List Nat:=[0,1,2]
def n15E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem n15B:Bp n15T n15R n15E:=by decide +kernel
def n15Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok:AA n15R n15T n15Z :=
  zNil
def n15C:=(BC [])
def n15X:=cutIndex n15Z n15C
def n15t:Tabs:=((Index.flatten n15C).map (mkCut true n15Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp:TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg:Cf n15R n15T n15E n15t 0 2 6 n15X:=AD n15B n15tp (AB _ _) (by decide +kernel)
def n15w:Code:=K 17 0x1d264 512 455 [0xab638d63ecd4a9b0672f]
def n15d1:=F Wd 287 (Y n15w 303 512 [0x26e9c])
def n15x1:=(B n15d1)
def n15d2:=F Wd 287 (Y n15w 303 512 [0x27abf4])
def n15x2:=(B n15d2)
def n15d3:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L:Lo n15R n15T 4:=by
  have f1:=S n15cfg (nx:=B []) (nl:=0) (Z n15T 0) rfl rfl
  have q1:L n15T 1 n15d1:=(f1 n15d1 (U 2 512 []) (by decide +kernel))
  have e1:2 = n15d1.length:=by decide +kernel
  have f2:=S n15cfg (nx:=n15x1) q1 e1 rfl
  have q2:L n15T 2 n15d2:=(f2 n15d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2:2 = n15d2.length:=by decide +kernel
  have f3:=S n15cfg (nx:=n15x2) q2 e2 rfl
  have q3:L n15T 3 n15d3:=(f3 n15d3 (U 4 256 [0x93]) (by decide +kernel))
  exact AF n15B q3 (by decide +kernel)
def n16T:=0x3e3e3e3e3e3e3e3e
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
def n16t:Tabs:=((Index.flatten n16C).map (mkCut true n16Z),[],[[],[1]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp:TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg:Cf n16R n16T n16E n16t 0 5 3 n16X:=AD n16B n16tp (AB _ _) (by decide +kernel)
def n16w:Code:=K 15 0x7914 512 455 [0x5a29cd8334aaae5f1f]
def n16d1:=F Wd 287 ((U 256 64 [0xb495]).take 2)
def n16x1:=(B n16d1)
def n16d2:=F Wd 287 (Y n16w 303 512 [0xce893])
def n16x2:=(B n16d2)
def n16d3:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L:Lo n16R n16T 4:=by
  have f1:=S n16cfg (nx:=B []) (nl:=0) (Z n16T 0) rfl rfl
  have q1:L n16T 1 n16d1:=(f1 n16d1 (U 2 512 []) (by decide +kernel))
  have e1:1 = n16d1.length:=by decide +kernel
  have f2:=S n16cfg (nx:=n16x1) q1 e1 rfl
  have q2:L n16T 2 n16d2:=(f2 n16d2 (U 2 512 [0x1]) (by decide +kernel))
  have e2:2 = n16d2.length:=by decide +kernel
  have f3:=S n16cfg (nx:=n16x2) q2 e2 rfl
  have q3:L n16T 3 n16d3:=(f3 n16d3 (U 4 256 [0x39]) (by decide +kernel))
  exact AF n16B q3 (by decide +kernel)
def n17T:=0x3e003e003e003e
def n17R:List Nat:=[0,1,2,3]
def n17E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n17B:Bp n17T n17R n17E:=by decide +kernel
def n17z0:List SliceD:=[(0x5555,4,[1,2,3],false)]
def n17Z:List SliceD:=n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok:AA n17R n17T n17Z :=
  (show AA n17R n17T n17z0 from zCons (mkMap (m:=0x6420) n15B n15L (by decide +kernel)) (zNil))
def n17C:=(BC (JC 16 5 0x4614514214110))
def n17X:=cutIndex n17Z n17C
def n17t:Tabs:=((Index.flatten n17C).map (mkCut true n17Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp:TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg:Cf n17R n17T n17E n17t 5 5 11 n17X:=AD n17B n17tp (AB _ _) (by decide +kernel)
def n17d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L:Lo n17R n17T 5:=by
  have f4:=S n17cfg (nx:=B []) (nl:=0) (Z n17T 3) rfl rfl
  have q4:L n17T 4 n17d4:=(f4 n17d4 (U 8 170 [0x23440000]) (by decide +kernel))
  exact AF n17B q4 (by decide +kernel)
def n18T:=0x6a006a006a006a
def n18R:List Nat:=[0,1,2,3]
def n18E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
theorem n18B:Bp n18T n18R n18E:=by decide +kernel
def n18z0:List SliceD:=[(0xcccc,4,[0,2,3],false)]
def n18Z:List SliceD:=n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok:AA n18R n18T n18Z :=
  (show AA n18R n18T n18z0 from zCons (mkMap (m:=0x6412) n15B n15L (by decide +kernel)) (zNil))
def n18C:=(BC (JC 16 5 0x4614514214110))
def n18X:=cutIndex n18Z n18C
def n18t:Tabs:=((Index.flatten n18C).map (mkCut true n18Z),[],[],[1,3,5,6],[0,2,4,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp:TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg:Cf n18R n18T n18E n18t 5 4 12 n18X:=AD n18B n18tp (AB _ _) (by decide +kernel)
def n18d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L:Lo n18R n18T 5:=by
  have f4:=S n18cfg (nx:=B []) (nl:=0) (Z n18T 3) rfl rfl
  have q4:L n18T 4 n18d4:=(f4 n18d4 (U 8 170 [0x118000011]) (by decide +kernel))
  exact AF n18B q4 (by decide +kernel)
def n19T:=0xac00ac00ac00ac
def n19R:List Nat:=[0,1,2,3]
def n19E:List (Nat × Nat × Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem n19B:Bp n19T n19R n19E:=by decide +kernel
def n19Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok:AA n19R n19T n19Z :=
  zNil
def n19C:=(BC [])
def n19X:=cutIndex n19Z n19C
def n19t:Tabs:=((Index.flatten n19C).map (mkCut true n19Z),[],[],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp:TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg:Cf n19R n19T n19E n19t 0 4 12 n19X:=AD n19B n19tp (AB _ _) (by decide +kernel)
def n19d3:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L:Lo n19R n19T 4:=by
  have f3:=S n19cfg (nx:=B []) (nl:=0) (Z n19T 2) rfl rfl
  have q3:L n19T 3 n19d3:=(f3 n19d3 (U 2 512 []) (by decide +kernel))
  exact AF n19B q3 (by decide +kernel)
def n20T:=0x1a001a001a001a
def n20R:List Nat:=[0,1,2,3]
def n20E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n20B:Bp n20T n20R n20E:=by decide +kernel
def n20z0:List SliceD:=[(0x3333,4,[0,2,3],false)]
def n20Z:List SliceD:=n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok:AA n20R n20T n20Z :=
  (show AA n20R n20T n20z0 from zCons (mkMap (m:=0x6402) n15B n15L (by decide +kernel)) (zNil))
def n20C:=(BC (JC 16 5 0x4614514214110))
def n20X:=cutIndex n20Z n20C
def n20t:Tabs:=((Index.flatten n20C).map (mkCut true n20Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp:TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg:Cf n20R n20T n20E n20t 5 3 13 n20X:=AD n20B n20tp (AB _ _) (by decide +kernel)
def n20d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L:Lo n20R n20T 5:=by
  have f4:=S n20cfg (nx:=B []) (nl:=0) (Z n20T 3) rfl rfl
  have q4:L n20T 4 n20d4:=(f4 n20d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact AF n20B q4 (by decide +kernel)
def n21T:=0x1ab81ab81ab81ab8
def n21R:List Nat:=[0,1,2,3]
def n21E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n21B:Bp n21T n21R n21E:=by decide +kernel
def n21z0:List SliceD:=[(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f0,3,[3,1,0],true),(0xff,3,[0,2,1],false),(0xff00,4,[0,1,2],false)]
def n21Z:List SliceD:=n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok:AA n21R n21T n21Z :=
  (show AA n21R n21T n21z0 from zCons (mkMap (m:=0x6421) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6204) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x2146) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x462) n9B n9L (by decide +kernel)) (zCons (mkMap (m:=0x1642) n0B n0L (by decide +kernel)) (zNil))))))
def n21C:=(BC (JC 64 14 0x478518942048e14424861410488121060210018))
def n21X:=cutIndex n21Z n21C
def n21t:Tabs:=((Index.flatten n21C).map (mkCut true n21Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp:TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg:Cf n21R n21T n21E n21t 14 7 9 n21X:=AD n21B n21tp (AB _ _) (by decide +kernel)
def n21w:Code:=K 75 0x73b932792646f0b1668 512 455 [0x156d890b0130963e99cc6602793888401a48d2e6430944826c4a8e0666290194272f5447d46435048998cd]
def n21h:Code:=K 29 0x1ee82b84 16 1024 [0x48a679123cbd5e0]
def n21d3:=F Wd 287 (Y n21w 303 512 [0x1f8cd94fa5967d24b3e0c5])
def n21x3:=(B n21d3)
def n21d4:=F Wd 287 (Y n21w 303 512 [0x4cf8e82af6fa1f18ca3f8e58fe29b1fc3ac18b51fc52c7f18d8fe2af8ca2c7cb41b3997ac6162af8c94f16911f280b1fc6d63c51ea3f89ac78a1d407c55f1462,0x2fe14fe0a7caa990fd600bafe3afe1d7db7af95ebf5b94fe2d])
def n21x4:=(B n21d4)
def n21d5:=F Wd 287 (Y n21w 303 512 [0x583f5f0b18eafc651fc5a8fe2eb1fc511fc42c7f1f51fc5d4f8e2])
def n21x5:=(B n21d5)
def n21d6:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L:Lo n21R n21T 7:=by
  have f3:=S n21cfg (nx:=B []) (nl:=0) (Z n21T 2) rfl rfl
  have q3:L n21T 3 n21d3:=(f3 n21d3 (U 16 128 [0xa]) (by decide +kernel))
  have e3:4 = n21d3.length:=by decide +kernel
  have f4:=S n21cfg (nx:=n21x3) q3 e3 rfl
  have q4:L n21T 4 n21d4:=(f4 n21d4 (U 32 102 [0x100400e03a0a5109a0020873c5c0480e00c0a0090e94c0a00986f0040e2ac094ad404b4897842228c01]) (by decide +kernel))
  have e4:35 = n21d4.length:=by decide +kernel
  have f5:=S n21cfg (nx:=n21x4) q4 e4 rfl
  have q5:L n21T 5 n21d5:=(f5 n21d5 (Y n21h 14 64 [0x109ab4f1c86252f228d9b274b484aca527f9336bb369ca52db6e4ff29ad4e6dc96d4abe16d99b6ea8ad82aea156ebb4bf6d9b3d5d3ae27dc5b6db6ffffffffdfb,0x66db27d24ed86af410d0b6f87af59136c782330ff0ff0f18d9c1bad26430ab818b47923b6db6d9db511c311c968a1fb567a6ddacff1b99664ebeaa7e9b7c3c3c,0x1bf4b656d]) (by decide +kernel))
  have e5:11 = n21d5.length:=by decide +kernel
  have f6:=S n21cfg (nx:=n21x5) q5 e5 rfl
  have q6:L n21T 6 n21d6:=(f6 n21d6 (U 32 102 [0x20425e6420e43c0c2e206b60bc340c423]) (by decide +kernel))
  exact AF n21B q6 (by decide +kernel)
def n22T:=0x1ab800001ab8
def n22R:List Nat:=[0,1,2,3,4]
def n22E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,3,19)]
theorem n22B:Bp n22T n22R n22E:=by decide +kernel
def n22z0:List SliceD:=[(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[2,0,3,4],false),(0xff00ff00,5,[0,1,2,4],false),(0xffff,7,[0,1,2,3],false)]
def n22Z:List SliceD:=n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok:AA n22R n22T n22Z :=
  (show AA n22R n22T n22z0 from zCons (mkMap (m:=0x86421) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x86204) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x8642) n21B n21L (by decide +kernel)) (zNil)))))
def n22C:=(BC (JC 32 14 0x1af2d1967ca3e5172c5960ca16503245982300))
def n22X:=cutIndex n22Z n22C
def n22t:Tabs:=((Index.flatten n22C).map (mkCut true n22Z),[],[],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp:TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg:Cf n22R n22T n22E n22t 14 7 25 n22X:=AD n22B n22tp (AB _ _) (by decide +kernel)
def n22w:Code:=K 11 0x724 512 455 [0x1b0ab4a9b25f0b]
def n22h:Code:=K 29 0x1a6c9c98 16 1024 [0x1023edcba986547]
def n22d7:=F Wd 287 (Y n22w 303 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L:Lo n22R n22T 8:=by
  have f7:=S n22cfg (nx:=B []) (nl:=0) (Z n22T 6) rfl rfl
  have q7:L n22T 7 n22d7:=(f7 n22d7 (Y n22h 14 16 [0x1dfefffd5b4bcf911c78586ff7b4d40292e2a29]) (by decide +kernel))
  exact AF n22B q7 (by decide +kernel)
def n23T:=0xff80ff80ff80ff8
def n23R:List Nat:=[0,1,2,3]
def n23E:List (Nat × Nat × Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n23B:Bp n23T n23R n23E:=by decide +kernel
def n23z0:List SliceD:=[(0xaaaa,4,[1,2,3],false)]
def n23Z:List SliceD:=n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok:AA n23R n23T n23Z :=
  (show AA n23R n23T n23z0 from zCons (mkMap (m:=0x6421) n16B n16L (by decide +kernel)) (zNil))
def n23C:=(BC (JC 16 5 0x4214112212110))
def n23X:=cutIndex n23Z n23C
def n23t:Tabs:=((Index.flatten n23C).map (mkCut true n23Z),[],[],[3,4,5,6,7,8,9,10,11],[0,1,2,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp:TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg:Cf n23R n23T n23E n23t 5 9 7 n23X:=AD n23B n23tp (AB _ _) (by decide +kernel)
def n23d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L:Lo n23R n23T 5:=by
  have f4:=S n23cfg (nx:=B []) (nl:=0) (Z n23T 3) rfl rfl
  have q4:L n23T 4 n23d4:=(f4 n23d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n23B q4 (by decide +kernel)
def n24T:=0xacccacccacccaccc
def n24R:List Nat:=[0,1,2,3]
def n24E:List (Nat × Nat × Nat):=[(0,12,13),(1,0,2),(2,9,13),(3,5,13)]
theorem n24B:Bp n24T n24R n24E:=by decide +kernel
def n24z0:List SliceD:=[(0xf0f0,3,[0,1,3],false)]
def n24Z:List SliceD:=n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok:AA n24R n24T n24Z :=
  (show AA n24R n24T n24z0 from zCons (mkMap (m:=0x6142) n9B n9L (by decide +kernel)) (zNil))
def n24C:=(BC (JC 16 1 0x0))
def n24X:=cutIndex n24Z n24C
def n24t:Tabs:=((Index.flatten n24C).map (mkCut true n24Z),[],[],[2,3,6,7,10,11,13,15],[0,1,4,5,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp:TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg:Cf n24R n24T n24E n24t 1 8 8 n24X:=AD n24B n24tp (AB _ _) (by decide +kernel)
def n24d3:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L:Lo n24R n24T 4:=by
  have f3:=S n24cfg (nx:=B []) (nl:=0) (Z n24T 2) rfl rfl
  have q3:L n24T 3 n24d3:=(f3 n24d3 (U 2 512 [0x0]) (by decide +kernel))
  exact AF n24B q3 (by decide +kernel)
def n25T:=0x7f007f007f007f0
def n25R:List Nat:=[0,1,2,3]
def n25E:List (Nat × Nat × Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n25B:Bp n25T n25R n25E:=by decide +kernel
def n25z0:List SliceD:=[(0xaaaa,4,[2,1,3],false)]
def n25Z:List SliceD:=n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok:AA n25R n25T n25Z :=
  (show AA n25R n25T n25z0 from zCons (mkMap (m:=0x6241) n0B n0L (by decide +kernel)) (zNil))
def n25C:=(BC (JC 16 5 0x4714412312110))
def n25X:=cutIndex n25Z n25C
def n25t:Tabs:=((Index.flatten n25C).map (mkCut true n25Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp:TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg:Cf n25R n25T n25E n25t 5 7 9 n25X:=AD n25B n25tp (AB _ _) (by decide +kernel)
def n25d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L:Lo n25R n25T 5:=by
  have f4:=S n25cfg (nx:=B []) (nl:=0) (Z n25T 3) rfl rfl
  have q4:L n25T 4 n25d4:=(f4 n25d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact AF n25B q4 (by decide +kernel)
def n26T:=0x7f0f78007f0f780
def n26R:List Nat:=[0,1,2,3,4]
def n26E:List (Nat × Nat × Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20)]
theorem n26B:Bp n26T n26R n26E:=by decide +kernel
def n26z0:List SliceD:=[(0x11111111,4,[3,2,4],false),(0xaaaaaaaa,7,[2,1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xffff0000,5,[0,1,2,3],false)]
def n26Z:List SliceD:=n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok:AA n26R n26T n26Z :=
  (show AA n26R n26T n26z0 from zCons (mkMap (m:=0x62400) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x86241) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n25B n25L (by decide +kernel)) (zNil)))))
def n26C:=(BC (JC 32 14 0x1ad2d09624b025092809674a3a5152449c2010))
def n26X:=cutIndex n26Z n26C
def n26t:Tabs:=((Index.flatten n26C).map (mkCut true n26Z),[],[],[7,8,9,10,12,13,14,15,20,21,22,23,24,25,26],[0,1,2,3,4,5,6,11,16,17,18,19,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp:TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg:Cf n26R n26T n26E n26t 14 15 17 n26X:=AD n26B n26tp (AB _ _) (by decide +kernel)
def n26w:Code:=K 11 0x724 512 455 [0x1b0ab4a9b25f0b]
def n26d7:=F Wd 287 (Y n26w 303 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L:Lo n26R n26T 8:=by
  have f7:=S n26cfg (nx:=B []) (nl:=0) (Z n26T 6) rfl rfl
  have q7:L n26T 7 n26d7:=(f7 n26d7 (U 16 128 [0xd33c0b30aa0908733161514001233121212001212112221]) (by decide +kernel))
  exact AF n26B q7 (by decide +kernel)
def n27T:=0x2e2e2e2e2e2e2e2e
def n27R:List Nat:=[0,1,2]
def n27E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem n27B:Bp n27T n27R n27E:=by decide +kernel
def n27Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok:AA n27R n27T n27Z :=
  zNil
def n27C:=(BC [])
def n27X:=cutIndex n27Z n27C
def n27t:Tabs:=((Index.flatten n27C).map (mkCut true n27Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp:TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg:Cf n27R n27T n27E n27t 0 4 4 n27X:=AD n27B n27tp (AB _ _) (by decide +kernel)
def n27d2:=F Wd 287 ((U 256 64 [0xab956c]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L:Lo n27R n27T 3:=by
  have f2:=S n27cfg (nx:=B []) (nl:=0) (Z n27T 1) rfl rfl
  have q2:L n27T 2 n27d2:=(f2 n27d2 (U 2 512 []) (by decide +kernel))
  exact AF n27B q2 (by decide +kernel)
def n28T:=0x2ee02ee02ee02ee
def n28R:List Nat:=[0,1,2,3]
def n28E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n28B:Bp n28T n28R n28E:=by decide +kernel
def n28Z:List SliceD:=[]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok:AA n28R n28T n28Z :=
  zNil
def n28C:=(BC [])
def n28X:=cutIndex n28Z n28C
def n28t:Tabs:=((Index.flatten n28C).map (mkCut true n28Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp:TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg:Cf n28R n28T n28E n28t 0 7 9 n28X:=AD n28B n28tp (AB _ _) (by decide +kernel)
def n28d3:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L:Lo n28R n28T 4:=by
  have f3:=S n28cfg (nx:=B []) (nl:=0) (Z n28T 2) rfl rfl
  have q3:L n28T 3 n28d3:=(f3 n28d3 (U 2 512 []) (by decide +kernel))
  exact AF n28B q3 (by decide +kernel)
def n29T:=0x35a035a035a035a
def n29R:List Nat:=[0,1,2,3]
def n29E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n29B:Bp n29T n29R n29E:=by decide +kernel
def n29z0:List SliceD:=[(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false)]
def n29Z:List SliceD:=n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok:AA n29R n29T n29Z :=
  (show AA n29R n29T n29z0 from zCons (mkMap (m:=0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x4602) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n15B n15L (by decide +kernel)) (zCons (mkMap (m:=0x4062) n27B n27L (by decide +kernel)) (zNil)))))
def n29C:=(BC (JC 32 9 0x8b1422a0c885208610a2831))
def n29X:=cutIndex n29Z n29C
def n29t:Tabs:=((Index.flatten n29C).map (mkCut true n29Z),[],[[]],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp:TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg:Cf n29R n29T n29E n29t 9 6 10 n29X:=AD n29B n29tp (AB _ _) (by decide +kernel)
def n29w:Code:=K 19 0x75298 512 455 [0x12a6c979d5b1021c47de0ab]
def n29d3:=F Wd 287 (Y n29w 303 512 [0xca3ea71e471])
def n29x3:=(B n29d3)
def n29d4:=F Wd 287 (Y n29w 303 512 [0x2a9f4d3dea7b1])
def n29x4:=(B n29d4)
def n29d5:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L:Lo n29R n29T 6:=by
  have f3:=S n29cfg (nx:=B []) (nl:=0) (Z n29T 2) rfl rfl
  have q3:L n29T 3 n29d3:=(f3 n29d3 (U 8 170 [0x175]) (by decide +kernel))
  have e3:3 = n29d3.length:=by decide +kernel
  have f4:=S n29cfg (nx:=n29x3) q3 e3 rfl
  have q4:L n29T 4 n29d4:=(f4 n29d4 (U 16 128 [0x419b050055050378b9374a]) (by decide +kernel))
  have e4:3 = n29d4.length:=by decide +kernel
  have f5:=S n29cfg (nx:=n29x4) q4 e4 rfl
  have q5:L n29T 5 n29d5:=(f5 n29d5 (U 16 128 [0x92a2333373273332444b4424423333]) (by decide +kernel))
  exact AF n29B q5 (by decide +kernel)
def n30T:=0xefa0efa0efa0efa
def n30R:List Nat:=[0,1,2,3]
def n30E:List (Nat × Nat × Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n30B:Bp n30T n30R n30E:=by decide +kernel
def n30z0:List SliceD:=[(0x3333,3,[0,2,3],false),(0xcccc,4,[0,2,3],false)]
def n30Z:List SliceD:=n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok:AA n30R n30T n30Z :=
  (show AA n30R n30T n30z0 from zCons (mkMap (m:=0x6402) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x6412) n16B n16L (by decide +kernel)) (zNil)))
def n30C:=(BC (JC 16 4 0x22921908))
def n30X:=cutIndex n30Z n30C
def n30t:Tabs:=((Index.flatten n30C).map (mkCut true n30Z),[],[],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp:TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg:Cf n30R n30T n30E n30t 4 9 7 n30X:=AD n30B n30tp (AB _ _) (by decide +kernel)
def n30d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L:Lo n30R n30T 5:=by
  have f4:=S n30cfg (nx:=B []) (nl:=0) (Z n30T 3) rfl rfl
  have q4:L n30T 4 n30d4:=(f4 n30d4 (U 4 256 [0x14e4]) (by decide +kernel))
  exact AF n30B q4 (by decide +kernel)
def n31T:=0x3f6a6a003f6a6a
def n31R:List Nat:=[0,1,2,3,4]
def n31E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,16,24),(4,0,16)]
theorem n31B:Bp n31T n31R n31E:=by decide +kernel
def n31z0:List SliceD:=[(0x55555555,5,[1,2,3,4],false),(0x3030303,3,[0,4,3],false),(0xcccccccc,6,[0,3,2,4],false),(0xff00ff,5,[0,4,1,2],false),(0xff00ff00,5,[0,1,2,4],false),(0xff,4,[0,1,2],false)]
def n31Z:List SliceD:=n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok:AA n31R n31T n31Z :=
  (show AA n31R n31T n31z0 from zCons (mkMap (m:=0x86420) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x46002) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x84612) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x40862) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x81642) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x642) n1B n1L (by decide +kernel)) (zNil)))))))
def n31C:=(BC (JC 64 6 0x818428008))
def n31X:=cutIndex n31Z n31C
def n31t:Tabs:=((Index.flatten n31C).map (mkCut true n31Z),[],[],[1,3,5,6,9,11,13,14,16,17,18,19,20,21],[0,2,4,7,8,10,12,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp:TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg:Cf n31R n31T n31E n31t 6 14 18 n31X:=AD n31B n31tp (AB _ _) (by decide +kernel)
def n31w:Code:=K 11 0x724 512 455 [0x1b0ab4a9b25f0b]
def n31d6:=F Wd 287 (Y n31w 303 512 [0x4ee9])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L:Lo n31R n31T 7:=by
  have f6:=S n31cfg (nx:=B []) (nl:=0) (Z n31T 5) rfl rfl
  have q6:L n31T 6 n31d6:=(f6 n31d6 (U 8 170 [0x59248821040821040c301b609289249048048]) (by decide +kernel))
  exact AF n31B q6 (by decide +kernel)
def n32T:=0xafc0afc0afc0afc
def n32R:List Nat:=[0,1,2,3]
def n32E:List (Nat × Nat × Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem n32B:Bp n32T n32R n32E:=by decide +kernel
def n32z0:List SliceD:=[(0xaaaa,4,[1,2,3],false),(0xf0f,3,[0,1,3],false)]
def n32Z:List SliceD:=n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok:AA n32R n32T n32Z :=
  (show AA n32R n32T n32z0 from zCons (mkMap (m:=0x6421) n16B n16L (by decide +kernel)) (zCons (mkMap (m:=0x6042) n9B n9L (by decide +kernel)) (zNil)))
def n32C:=(BC (JC 16 4 0x42141108))
def n32X:=cutIndex n32Z n32C
def n32t:Tabs:=((Index.flatten n32C).map (mkCut true n32Z),[],[],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp:TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg:Cf n32R n32T n32E n32t 4 8 8 n32X:=AD n32B n32tp (AB _ _) (by decide +kernel)
def n32d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L:Lo n32R n32T 5:=by
  have f4:=S n32cfg (nx:=B []) (nl:=0) (Z n32T 3) rfl rfl
  have q4:L n32T 4 n32d4:=(f4 n32d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact AF n32B q4 (by decide +kernel)
def n33T:=0x256025602560256
def n33R:List Nat:=[0,1,2,3]
def n33E:List (Nat × Nat × Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n33B:Bp n33T n33R n33E:=by decide +kernel
def n33z0:List SliceD:=[(0x3333,4,[0,3,2],false)]
def n33Z:List SliceD:=n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok:AA n33R n33T n33Z :=
  (show AA n33R n33T n33z0 from zCons (mkMap (m:=0x4602) n0B n0L (by decide +kernel)) (zNil))
def n33C:=(BC (JC 16 3 0x2312110))
def n33X:=cutIndex n33Z n33C
def n33t:Tabs:=((Index.flatten n33C).map (mkCut true n33Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp:TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg:Cf n33R n33T n33E n33t 3 5 11 n33X:=AD n33B n33tp (AB _ _) (by decide +kernel)
def n33d4:=F Wd 287 ((U 256 64 [0xd8ab956c]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L:Lo n33R n33T 5:=by
  have f4:=S n33cfg (nx:=B []) (nl:=0) (Z n33T 3) rfl rfl
  have q4:L n33T 4 n33d4:=(f4 n33d4 (U 4 256 [0x9]) (by decide +kernel))
  exact AF n33B q4 (by decide +kernel)
def n34T:=0xacffcc00acffcc
def n34R:List Nat:=[0,1,2,3,4]
def n34E:List (Nat × Nat × Nat):=[(0,20,21),(1,0,2),(2,17,21),(3,0,8),(4,5,21)]
theorem n34B:Bp n34T n34R n34E:=by decide +kernel
def n34z0:List SliceD:=[(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0x5050505,3,[1,3,4],false),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff0000,4,[0,1,2,3],false)]
def n34Z:List SliceD:=n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok:AA n34R n34T n34Z :=
  (show AA n34R n34T n34z0 from zCons (mkMap (m:=0x84620) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x86421) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x86402) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x64020) n27B n27L (by decide +kernel)) (zCons (mkMap (m:=0x86142) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x80642) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x18642) n19B n19L (by decide +kernel)) (zNil))))))))
def n34C:=(BC (JC 64 16 0x64459094625a2941251614182160450a1808c28600))
def n34X:=cutIndex n34Z n34C
def n34t:Tabs:=((Index.flatten n34C).map (mkCut true n34Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,18,19,21,23],[0,1,4,5,16,17,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp:TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg:Cf n34R n34T n34E n34t 16 16 16 n34X:=AD n34B n34tp (AB _ _) (by decide +kernel)
def n34w:Code:=K 37 0x1d64b92784 512 455 [0x42cd81f97bf5d2d871b7436139148154687d2ad2b1f]
def n34h:Code:=K 33 0x1d2f21bc0 32 819 [0x21960e6ad0c200e67a921]
def n34d4:=F Wd 287 (Y n34w 303 512 [0x1e1c7f3541daf83e38f66cb1daa70ecaf3])
def n34x4:=(B n34d4)
def n34d5:=F Wd 287 (Y n34w 303 512 [0x1ed507df4b1ea8e1ea9798f65d23d509])
def n34x5:=(B n34d5)
def n34d6:=F Wd 287 (Y n34w 303 512 [0x1f54b])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L:Lo n34R n34T 7:=by
  have f4:=S n34cfg (nx:=B []) (nl:=0) (Z n34T 3) rfl rfl
  have q4:L n34T 4 n34d4:=(f4 n34d4 (U 16 128 [0x1cc1]) (by decide +kernel))
  have e4:7 = n34d4.length:=by decide +kernel
  have f5:=S n34cfg (nx:=n34x4) q4 e4 rfl
  have q5:L n34T 5 n34d5:=(f5 n34d5 (Y n34h 16 32 [0x185e5d54bfd98dfd4a4a6c275aa50bb3c85d867d46ded6a6853077ee4fe54e03a3ffeb77c6]) (by decide +kernel))
  have e5:6 = n34d5.length:=by decide +kernel
  have f6:=S n34cfg (nx:=n34x5) q5 e5 rfl
  have q6:L n34T 6 n34d6:=(f6 n34d6 (Y n34h 16 32 [0x32bef99ddd29e3433e5765c8ab4b86608eb9dde1708e3307870e]) (by decide +kernel))
  exact AF n34B q6 (by decide +kernel)
def n35T:=0x532053a3e323a3a
def n35R:List Nat:=[0,1,2,3,4,5]
def n35E:List (Nat × Nat × Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,18,26),(4,3,19),(5,8,40)]
theorem n35B:Bp n35T n35R n35E:=by decide +kernel
def n35z0:List SliceD:=[(0x5555555555555555,7,[4,3,5,1,2],false),(0xaaaaaaaaaaaaaaaa,5,[1,5,3,2,4],true),(0x333300003333,5,[0,2,3,5],false),(0xcccccccccccccccc,8,[3,4,0,5,2],false),(0xf0f0f0f0f0f0f0f,8,[1,4,3,0,5],false),(0xff00ff,4,[0,2,4,1],false),(0xffff0000ffff,7,[0,3,5,1,2],false),(0xffffffff,7,[3,0,4,2,1],false)]
def n35z1:List SliceD:=[(0x111100001111,4,[2,3,5],false),(0x8888888888888888,4,[2,5,4,3],true),(0xa5a5a5a5a5a5a5a5,7,[4,3,5,1,0],false),(0xa0a0a0a0a0a0a0a,4,[5,1,4,3],true),(0x5500550055005500,6,[4,5,1,2],false),(0x555500005555,5,[3,5,1,2],false),(0x5555000055550000,6,[3,5,1,2],false),(0xaaaa0000aaaa0000,4,[1,5,3,2],true)]
def n35z2:List SliceD:=[(0x55555555,5,[3,4,2,1],false),(0x555500000000,4,[3,1,2],false),(0x30300000303,4,[0,3,5],false),(0xc0c0c0c0c0c0c0c,7,[3,4,0,5],false),(0x330000003300,4,[0,2,5],false),(0xcc00cc00cc00cc00,5,[4,0,5,2],false),(0xcccc0000cccc,5,[0,3,5,2],false),(0x3333000033330000,5,[0,2,3,5],false)]
def n35z3:List SliceD:=[(0xcccccccc,4,[3,0,4,2],false),(0x333300000000,4,[0,2,3],false),(0xcccccccc00000000,5,[3,4,0,2],false),(0xf000f000f000f00,5,[1,4,0,5],false),(0xf0f00000f0f0000,7,[3,1,0,5],false),(0xf0f0f0f,4,[3,0,1,4],false),(0xf0f0f0f00000000,5,[1,4,3,0],false),(0xff,3,[0,2,1],false)]
def n35z4:List SliceD:=[(0xff000000ff00,6,[0,1,5,2],false),(0xff00ff00,5,[0,4,2,1],false),(0xff00ff00000000,4,[0,2,4,1],false),(0xffff0000,5,[3,0,2,1],false),(0xffff00000000,6,[0,1,3,2],false),(0xffff000000000000,5,[3,0,2,1],false)]
def n35Z:List SliceD:=((n35z0 ++ n35z1) ++ (n35z2 ++ (n35z3 ++ n35z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok:AA n35R n35T n35Z :=
  (zAppend (zAppend (show AA n35R n35T n35z0 from zCons (mkMap (m:=0x624a80) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x4a6821) n13B n13L (by decide +kernel)) (zCons (mkMap (m:=0x806402) n14B n14L (by decide +kernel)) (zCons (mkMap (m:=0x842a16) n22B n22L (by decide +kernel)) (zCons (mkMap (m:=0xa46028) n26B n26L (by decide +kernel)) (zCons (mkMap (m:=0x60482) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x604a82) n31B n31L (by decide +kernel)) (zCons (mkMap (m:=0x628a4) n34B n34L (by decide +kernel)) (zNil))))))))) (show AA n35R n35T n35z1 from zCons (mkMap (m:=0x604200) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x468211) n10B n10L (by decide +kernel)) (zCons (mkMap (m:=0x624a8a) n8B n8L (by decide +kernel)) (zCons (mkMap (m:=0x268041) n11B n11L (by decide +kernel)) (zCons (mkMap (m:=0x421860) n6B n6L (by decide +kernel)) (zCons (mkMap (m:=0x402860) n2B n2L (by decide +kernel)) (zCons (mkMap (m:=0x412860) n5B n5L (by decide +kernel)) (zCons (mkMap (m:=0x416821) n12B n12L (by decide +kernel)) (zNil)))))))))) (zAppend (show AA n35R n35T n35z2 from zCons (mkMap (m:=0x42680) n7B n7L (by decide +kernel)) (zCons (mkMap (m:=0x102640) n0B n0L (by decide +kernel)) (zCons (mkMap (m:=0x604002) n1B n1L (by decide +kernel)) (zCons (mkMap (m:=0x842016) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x601402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x621814) n17B n17L (by decide +kernel)) (zCons (mkMap (m:=0x604812) n18B n18L (by decide +kernel)) (zCons (mkMap (m:=0x816402) n14B n14L (by decide +kernel)) (zNil))))))))) (zAppend (show AA n35R n35T n35z3 from zCons (mkMap (m:=0x62814) n19B n19L (by decide +kernel)) (zCons (mkMap (m:=0x106402) n3B n3L (by decide +kernel)) (zCons (mkMap (m:=0x142816) n20B n20L (by decide +kernel)) (zCons (mkMap (m:=0x841026) n23B n23L (by decide +kernel)) (zCons (mkMap (m:=0x812046) n21B n21L (by decide +kernel)) (zCons (mkMap (m:=0x82064) n24B n24L (by decide +kernel)) (zCons (mkMap (m:=0x146028) n25B n25L (by decide +kernel)) (zCons (mkMap (m:=0x462) n27B n27L (by decide +kernel)) (zNil))))))))) (show AA n35R n35T n35z4 from zCons (mkMap (m:=0x601842) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x41682) n30B n30L (by decide +kernel)) (zCons (mkMap (m:=0x160482) n28B n28L (by decide +kernel)) (zCons (mkMap (m:=0x12684) n32B n32L (by decide +kernel)) (zCons (mkMap (m:=0x106842) n29B n29L (by decide +kernel)) (zCons (mkMap (m:=0x112684) n33B n33L (by decide +kernel)) (zNil))))))))))
def n35C:=(IC 192 (IC 96 (IC 48 (IC 16 (BC (JC 512 16 0x8c34040e85c2a18110083e0d00014120b008)) (IC 16 (BC (JC 512 16 0x6070c21803240714044085408801180e2401830360e04021)) (BC (JC 512 16 0xad44013026590809966009012098620ca2088e314214600ca1106300)))) (IC 16 (BC (JC 256 16 0xe06821898a1a891962996a116ab9a1440241a985609a4491892072206968b968118a609a)) (IC 16 (BC (JC 512 16 0x4594b4b45a842504184a0a64f0c301655490a86250034ca397830ac519b24211)) (BC (JC 512 16 0x6630b4a65864242c9684cc4b406a3c4318216730b218588c2c071424cc7a0a6a3105348b19))))) (IC 48 (IC 16 (BC (JC 512 16 0x8100c2006822434d6c49a6270a038591e2d6e14284c135a6aaa3c44d699446890ae601a534d2c09a)) (IC 16 (BC (JC 256 16 0x4761ae440260891a89621a448960f16a998b01850165618801ac891a8601a6682286409ab0)) (BC (JC 512 16 0xa288114330389910312c01a89607144b026ab62044c0c49a4446012210509528cf12230d744089a5860484f1)))) (IC 16 (BC (JC 256 16 0x40629a6040e24060e260409aa56822616145818c458262718b20da62891a89629aa688228a60e286609aa58822)) (IC 16 (BC (JC 256 16 0x606a9a826a9a8069e26069e260699a68629a82689aaa8c2242629a6042e260429a43998e43e28e439a8d439a4062e2)) (BC (JC 512 16 0x456181341084a862044d0e9666cb0b4c898189c4446961696930b4c088d12c4d9216a093035389a58644d2caaa)))))) (IC 96 (IC 48 (IC 16 (BC (JC 512 16 0x225c9128589624411468ca34a48992d4d18a0cb1a66298d3514c49a88614d30a65150a34cb103a)) (IC 16 (BC (JC 512 16 0x640090340898c028061a5400d10aa61501348019b1400d314506a298835144072682209314048088e4c1141a)) (BC (JC 512 16 0x814401524080995a3188b0a206ca2166b204050a194584b0aa58d180488c6026784c220a6a998c0444d9)))) (IC 16 (BC (JC 512 16 0x658cb51008900e282718861313580510c2d44422206a11440e50832d0694330b4aa62403028c02)) (IC 16 (BC (JC 512 16 0x6a90b1345a002ce814458913c51a12c909208c1134066c5a034851c1a8d420d350e6150834c119)) (BC (JC 512 16 0xa9630110478891da34ad61a856b4d400e5ac328cc602a26b0d462126ac5ac34d3218a00903c50a328481))))) (IC 48 (IC 16 (BC (JC 512 16 0x6b08d33006a9580344080724464013020484c2cd198f2011229c615ac35570202621ca32c63c88450cd69a)) (IC 16 (BC (JC 512 16 0x8a203554b0069060242d1854031104408a2080455c4022474cd6900891532408672656cb1302698d02d6b9)) (BC (JC 512 16 0x6380a0c6505030219606b4d119c62888444514222138914408a20884446d185433111084822845144022)))) (IC 32 (IC 16 (BC (JC 512 16 0x87413942209ca3481b4c719804539231c51589348ac09a60454d30ca6098034c1041a82620d57c106a0832890c02)) (BC (JC 512 16 0x85620d43b0989851cc50ac01a8f206d59100891ce3068a72892079221c6a8804484714338b0a222a258e3440d06a))) (IC 16 (BC (JC 256 16 0x60209a89206a208141e18e19a28e1aa08d1a8d1986621a62a960861a861962851a60851a4481024681)) (BC (JC 512 16 0x6970c5b038ab6207566c01a8b604d22c063488c4c2d16980d8b006985b2c0469a453091b02698981c440c09a)))))))
def n35X:=cutIndex n35Z n35C
def n35t:Tabs:=((Index.flatten n35C).map (mkCut true n35Z),[],[[]],[1,3,4,5,9,11,12,13,17,20,21,25,26,27,28,29,33,35,36,37,40,42,49,52,53,56,58],[0,2,6,7,8,10,14,15,16,18,19,22,23,24,30,31,32,34,38,39,41,43,44,45,46,47,48,50,51,54,55,57,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp:TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg:Cf n35R n35T n35E n35t 400 27 37 n35X:=AD n35B n35tp (AB _ _) (by decide +kernel)
def n35w:Code:=K 129 0x1f3a9a1ee4c9e215b131fd9164798d304 512 455 [0x6c8fc921a198ebcda8337fb1d1b1e8d3a9aece409cccc3a0eb0d16705dc819f211c05db2d08cbb25e956c41d88be1c8024af687a0c3cf0919644aa571498aad21483c10d39142e20ab]
def n35h:Code:=K 801 0x1fbd16c9c88d5c8b1d7a606d8e3f264e4c9e4c993c993923bf845ea86988dd1b91b12bcf264e4c9e4c98e4ab647ad84dfc98c9a159351fe6f264e4c870dfc99393279327264f932724e4c9f264e4c9e4c990ff9327264f264e4c9e4c9c93c1e90f34c9584 512 455 [0x1e7490860330a0b2eb64813ddbeda491e9f62d1002886080d268ed394411026ed06ba8324b2c619ec802a352247006098a0246587cc43c1fe230778a7d0e813e9bcca49208fc65f8ee72b856eaf54a10d2682fe2ed965ad5428b3d7d3c9a6cf5825d187430552461202b3520ca2cb8c82320aa385e56c7e3898391a4998c83374a88ebc0380092e71b3ac8c7bae55a12670b1f8d68a1d88f201b42936f76fb0cda6b2c8f46e1afd7232584b952a5288be4ca6116723318d02275a2351e3e80094bae028e371985c156c0c220b9bcaac8170046202a6d067ef163996fd2d842d4fa822dbfc3a4e05bb1b89329bd008e61a8a01cf3321cf0380bedeaef73b8da2c762afd7ab155a95269c1c88042161827d1a712893c96431c8c45e2d1583c1a0b0481bf9f2de6db61acd562b0d82c05fae95cac55aa94ea65228d42a04fa793a9b1c627097cbcdcadd6db4d9ab357a9d3269338ec3e02f871365aec4592b544953c9dce25a228f4578abfddad64004daacf60a5d2a91479e4ee7531984ae531a8a439eaf077b49a0b85b2c5509c4b1e0ea6c295d2852e9144e190a68af5668730e1d9c6d2b8dd22481092ae111448e852862e1febb5197ba1767c15330d45e6e844060f]
def n35j:Code:=K 993 0x1fe9d930a6f075233ac71386f5c992f264c9f2499364c99ddb20ec895e263db42e647b09785af264e4c8e760faf9327264f264e4c8c5fe4c9c9393279327264f93264e4c9f264e4c9e4c993f93264c631f7c4989fc99262cc8f63479235f26491fb0b29c5a8ed83347eb9324964b5e4c9c993e4c9c99391dd544a5e24 1024 409 [0x2cd09806ad4e01458d631856095b1bed31554d5053f3c6c4b0cc80bab831c655f92d420b51f6d801eb72085b3fede13819b181dbfaea37093044ec14eedaeeac398ea014f43ced60d42819073605805f57a5dd735c56858d6257d5e5615554949b841200c1c53910b96ab10d0b041464e12849d254851c461174591541d064150440cfe3e4de36cd8358d5314c3304c02fcba2b8ac2ac18bf2c213c402a8a7298a428ca12809f2789d26c38625845f1795c96e5b5695995955d53531344cd1d43d013e0e2364d7310b22b4a2254791dc71168450f42b6297f5d96b5a9675814b5294851d3c4ed3a4c5304ad2946914438f53c0ef348d02e0b62c4a8270961e0751b0525d1424b92244d0c428d12f4b321c6161cce1b4570dc21b8c91b54483b43a0a40112970444891fec72185cc12b60381b575514bce82ec7c1a85ebeef0330170aaaeb6ce9374420c02c03eadbe6f30cc14c0ef10b6eeb7eddb4ac5b0413028205d564408f737cda2487a3ec9ab66ce032bd1db07c144706af7ba6bc4e488af844ac004bd858618f6afc4bb88801530144802022af036f5b9c50090d4621835e14f50d404f937beaf2b001f3aeefb98cb188310fc3c4c9244811f464fc3b8e5384b72bca9210691a05f62d6c5955a541454f4fa3c8d333cb025c8c1d0605512333490166b13288e0bc5663d8ebb0e310432b82cf0884c0d306bd039ae6d4,0x56cb1c302498c620c6ebf52abe00baa849ac81e1ed5cb90e711836b3156426d119c09aa0002f0161f86bb708a216d7b2ac80ec23acea9642ba1357b5bd614d9354b11e46ec9434fd390c9308b929494510be2649822c721986320427c02ff2d08db688fad03eba10017425baed0]
def n35g:Nat × PackedIx:=PX 256 96 65536 128 [0x4301030e11054b12191912130e031e130a1202010a0219090f070e1e014347470b070a1e0a13120abc0f090a190abcbc070b0d0d120c05074b4b08030631030801000501020a1247131202002222ed220f0c111170070a1904050002000112011b1b050001050717ebeb0770080803120c121203eaea1e03011209070c0f031e0a0707052626070a093104043109030a131301010207070207090a030603060643430909050403061e1e02021212000005050e0e0c0c030331310f0f0a0a0707]
def n35d3:=F Wd 287 ((U 512 56 [0xff7b35240f378b4d8f1f7b33d8f207fbd8d837]).take 17)
def n35x3:=(B n35d3)
def n35d4:=F Wd 287 (Y n35w 303 512 [0x13af5c9d7fa1e5f5c58eafd71699cf5afbd357eacbdeabc7aef1d36bb7b45a380ede36bbcb4daedfd35e6aecc7df7a63e37d7deabcc15df0e6cfdaecfbc3fac96,0x37aaf3])
def n35x4:=(B n35d4)
def n35d5:=F Wd 287 (Y n35w 303 512 [0x199d7ba16fbdd726d7161f5cd61bfc35a99c09b66efd798f8635f7a63e15d7999d7fa029af2e4eb1e08ebd1739b55de23eb415da3c967de331f00ebd173ac787e,0x9988e55c7bfeb3e55c7bf94f5fae2d31f21ebd6c42fc77afcf2d82ff0dfae2d30a577a270a31d7a2ece1451af44e144faf8736b8d5767a2e4daad172aed1e7a,0x458d01dd7742745a6157357ec71dbb5733d75cfcd2ebddeaf311c2135bed77a6105abd716983d6fdf08db7b0ede663dfcb5af9789af1988ccc7bf95b5f2f135e,0x145c90cebcf2d89b5c5a678d10cebf4689d75a15f09cd9fb5f1f9b78c72f1a5e3578df9b789af3af1abcc2e5e26bc6636cb6ee109bd597d7])
def n35x5:=(B n35d5)
def n35d6_0:=F Wd 287 (Y n35w 303 512 [0x54cee473615d9642fc43ab44e163cb44e23b723f374b3d17278d13afc1568b93afd7113acfcb882bb3b607d7a270a30d036bd17722e66755a2f33997f4c2fc7e,0x1fe2efe330bf5979aff0c23af23dfc15af23dfc13af45c9e35fc4e65339b0ab44e13b5a27080d5a8642c67bcc188db7b8d1384ee344e101b191ecb7f591effecb,0xbe34daee50c98cd61a23b73311dfd6a623bfe1ae22e46670ed377c26331f0b6be63dfc2baf33388ccce3f1cc7f0e3330579b8535f0b9317333aae172e2e66734,0x28b93986ebbafe217eb88b91985768f3e2219c2bb6f466c9d3c68ccebfd8e22e466736168cce23b5a])
def n35d6_1:=F Wd 287 (Y n35w 303 512 [0x2f448670a5678ddf41a273447361451af88b9322e6678d7f19994ce6c2ae1cd8517ebb3e22736049af83dfc47af45c9e31bbe835dd7f774064e688b9199b0b1e,0x1f7ff6236be11efe3fd7c44e6d47baf88e6d67e7afe2f358d4c29b77f86f84eb9d0ab87361759709c28c345faf88e688e6c28bb5f11cd8516ebd13855a217e2bd,0x18e109ddf6b842275731ed05ab841ff57098cc1ef5647b3ceae11ecb7f7c23dfc3b7c23dfcb5af448670ab846dbdfb3e11b6f6b6ee11effacf847bfeb11f5f08,0xc2afd8e31ae896ba5e73d35d00dd5db9c3a4d1d0d5cd0d58cddf783ef7bb819988e3e331b6])
def n35d6_2:=F Wd 287 (Y n35w 303 512 [0x4976e448733c6897676dc717f132fe333444339b8e39a89d73a15f1139b09dbe11ece5af847b376bdbb8f7d34bc63bc66171f7baeecf2d899f7bae5dae2d30bf,0x31172645ccce6d709cdae3571139b5beae2836ba275eba26e6932])
def n35d6:=(n35d6_0 ++ (n35d6_1 ++ n35d6_2))
def n35x6:=(I 64 (B n35d6_0) (I 64 (B n35d6_1) (B n35d6_2)))
def n35d7_0:=F Wd 287 (Y n35w 303 512 [0x855a33385fad1385f65c44e1759689c2c6885f959711385765c44e15db03ebe22736140daf531fd0c0baf847bf8135ea63f3701ebd17ee8b9985fad4c2ff0c7e,0x7b91ee3b7214b7f5a270b1db90bff65a985fe1ad4c295d689c2c689c2fcacb86c89c2bb2d11f9bacbe985310a5bfc642ffdb2c967c508def1078b9199cd1139b,0x998fcdc1daf44e1419af44e1576e42fd642ff2c09d7aee8cdc8b234e644fbf1913b6cd0d9139b0ab44e14b6b45cbadfbdb99b94fba2c8d3b913efce44edb0b1c,0x601f7aecba1ab3a0df0199858e10a5bfae10bf0ed70b8cc7e6f967c2e])
def n35d7_1:=F Wd 287 (Y n35w 303 512 [0xc6a613d1a3311dfd70b8cc7fdb5c45cbba331fc35c44c8cc15d6a63e1fd9bbf3d30bf5a98fcdf437c23dfc2baf85c663f370a6be10bf096be172e2e6617e11d,0x17c45c8cce1571172337447ba33385fc79e37889c2ae23857676dea617e1cd7a985f86b5f113233385cb726502d75b99994f3b3445c8cce6466b1d11c2e3315b,0x1466e88b2b4e6889db668bbc44e6c2ae23617eb530bfc3767c23dfc45af85c6617e21d7c2e333855c3dccce1639854f7d730bfc35c2e330a57106bd3e7663e1fd,0x311385156be2273614acf889c2ae2270bf146be2db117436])
def n35d7_2:=F Wd 287 (Y n35w 303 512 [0xa2ee45cccd1559d06bba039858e220f9b1c4429d363888536eff0df08534e95df0852b8cb5f1139b0a30d7c2734273615709dd0f784e6c2fc5faf8581a17e2cd,0x16d9a239b0ab847bfeb3e2217e54d7c442fca5af842fc99afcf1985f92b5f08f7f24ebe11efe47d7c23dfc8daf889d47baf8065c066617fedbe22759f9f11726,0xac76b96e4296d68cc29bf7ef842fcd5af84e15709c2fcd3af889c2ae5b90bf0edf09c29775f085f9735e8cc2fcb7af889cd855c23dffd9f1172330bf2bebe227,0x3071d1efae81e269dccc4708db7b5c23da335700cb80ccc2d6d6a6150dab85c66150babcf77407df3c66153cb847b416ae22709dad198])
def n35d7_3:=F Wd 287 (Y n35w 303 512 [0x9a225dba224370dd3e5fc6673444fbf186e8b6cd0b0b4d09d83a6889d7e34456ba685c66b2d329ab744708516c7084e6aad4c2a475666151dabeefbb7708f7f,0xba2fe2ee9aee89dfae89ddae96e06eb7aedd1d1ae8e6d744b67450c9a277e96b69a5b9ab1a1da9c9f1ae83b7eebfbbafe2fdf5fbdb81f74b6eea1999901cf3b,0xc7113af3638a11ae883ce1b9b4734da0e22e86c8cce6889db66e3889cdae742be22708ad7c44e13b7c44e14b6f4f9d9e76171172645cccf1c5fce904d74500d,0x11bbe8344edb8e13b0763889d7e])
def n35d7_4:=F Wd 287 (Y n35w 303 512 [0x15c44eb7d5c537bc4753a2fe7282eba40f5d101b9576e8e5d72726b936f49a225d9a235634448661bbe835dd7f7740666688b2f4d116469e3889d8db1c44fbf05,0x311731a2e667])
def n35d7:=((n35d7_0 ++ n35d7_1) ++ (n35d7_2 ++ (n35d7_3 ++ n35d7_4)))
def n35x7:=(I 128 (I 64 (B n35d7_0) (B n35d7_1)) (I 64 (B n35d7_2) (I 64 (B n35d7_3) (B n35d7_4))))
def n35d8_0:=F Wd 287 (Y n35w 303 512 [0x1217fecb442fc95ab442fc79ab217fedae1b2217f86b8f910a575c7c42ff2c967c44e15711385f81f5e8cc2fd7110bfd65c447f4302ebe2270a02d7c442ff0c7e,0x4cc2fd7085ffb2e10bfd65c217e22dcb3d10bf05ebd10bf04ebe3e44e1571f5bf745cbba33743644ee455ba163442a4763442a3f63216b71a2153d1a214b7f5a,0xc4153df5c417f8622d7c2e330bf106bd4c2fc3faf889c2bb6f8885f86b5f11323311c45c8cc2fe6ef8f94c2ff437c44e1427af8885f8435fddbe839de078ba3e,0x62270bf2b3e2270ab88ba2270bf5c442ff0dd9f113855cb72163])
def n35d8_1:=F Wd 287 (Y n35w 303 512 [0x2b842fccbab842ffd97085feb7b6f8885fcfcf8388ba3e5de1b2330bf5c442ffdb0df110bfc31b6be2278e0df45f62268f9199a22b6d0ab8885f62bbe2270a56,0x90bf276be2217e4dd7c442fc97af86c8cc2fd7110bff6256be2217e48d7c442fc8baf842d6fe42d7c442fc7daf8885f8f75f110bfd61e6be3e330bf5c217e6bd,0x15f876f889c2ae10b5bf9975f110bf2febe10bf2eebe2217e5bd7c44e1572dcba2270b1c216b71c442a7bfecf889c2ae5bf78dec442c7110a8fd8e10b5bfeb3e2,0x3110a84d5c7cbbc36466153cb88853c6ae2214edab88853aeae2214e3ab88852dae2214dfbf7c44e157085adfcd7af842fcd3af888])
def n35d8_2:=F Wd 287 (Y n35w 303 512 [0x956688e22153b1c4429b63888526c7110a1d55c442a5357110a93d5c442a4b57110a91d5c442a435708f6b8f8cc1a10a4d5adae221511ab888543eae22150dbf,0x145a3a68f940b5d9eef1f5bf78debe837cbba2fdd0199994f3b30dcda0e22e86c8cce688b174d113b6cd116069a22e889cd9a22b7d344567a688abb4d1156e9a2,0x62276dc71139b0af4f9d330beedf41cb774577bc4f7bc477bc866a7445dc9fdae96fde37b1079d101b9576e89cfae8e5d72726b93835c9b5a4d116b69a235634])
def n35d8_3:=F Wd 287 (Y n35w 303 512 [0x1eedf0ddf41c4e8a11ae883c4d1f233385])
def n35d8:=((n35d8_0 ++ n35d8_1) ++ (n35d8_2 ++ n35d8_3))
def n35x8:=(I 128 (I 64 (B n35d8_0) (B n35d8_1)) (I 64 (B n35d8_2) (B n35d8_3)))
def n35d9:=F Wd 287 (Y n35w 303 512 [0x5f110bf1e6be10bff6df110bfc37c442ae2217e577c442fc45af8885f87f5f110bfd0df110bf09ebe10bfcb3e2217e0dd7c7c885fa59f110bf02ebe2217e02d,0x5d10789a3e466688e766889c2ae22151fab9de2216b6b88854f7df110bf35ebe2217e68d7c442fccbaf8885f97b5f110bff67c442fcb1af8885feb3e2217e4ad,0x3113857cb77776fa37afa0e27450ad74502d])
def n35x9:=(B n35d9)
def n35d10:=F Wd 287 (Y n35w 303 512 [0x3110bf])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L:Lo n35R n35T 11:=by
  have f3:=S n35cfg (nx:=B []) (nl:=0) (Z n35T 2) rfl rfl
  have q3:L n35T 3 n35d3:=(f3 n35d3 (U 2 512 []) (by decide +kernel))
  have e3:4 = n35d3.length:=by decide +kernel
  have f4:=S n35cfg (nx:=n35x3) q3 e3 rfl
  have q4:L n35T 4 n35d4:=(f4 n35d4 (U 512 56 [0x2fb23931aafb243118d86bb62b0d76bb90c9e486390c8b4c80bc]) (by decide +kernel))
  have e4:16 = n35d4.length:=by decide +kernel
  have f5:=S n35cfg (nx:=n35x4) q4 e4 rfl
  have q5:L n35T 5 n35d5:=(f5 n35d5 (U 512 56 [0xc8c40c31030180c06030d67e06430d40c31188c6b95d43572bb5d800c6b831188c7375d188c462bccf3b2ad5d76641d95daebb062bc5e559d8ecab0ea0019,0x1a2f068315e6417956c80d17834803b5e831800c4630018e57303169a190d91204fc0c06030186a061acfc0c861a8c40c31030180c351a8180c310301832bc,0x18d70635c7dbadd6e6110c46231188c462318944a0112188c60031188c4630018d6e011289401d43118c006b5c188c600311aa186a318065b339c7fc997956,0x750180c061ae740c311a8d40c311ad85d6ebb08c46231cd8c46231188c46361b03eec0eb75d81d6ebb00c4623118bb6015b188c5d8ebae3ac6231ae0c46231,0x76559fe31800c6003118c02ad67b3d5a0167b3d5a003118af1d994433fc6231188c4623118e4f2f00cd21a0192cf8c4635618d5978bc763fd78ec4321978ff,0xbece8d46b9c2311b22964b119307b3da612f914b2588c46231188c4023102acbc]) (by decide +kernel))
  have e5:60 = n35d5.length:=by decide +kernel
  have f6:=S n35cfg (nx:=n35x5) q5 e5 rfl
  have q6:L n35T 6 n35d6:=(A (f6 n35d6_0 (Y n35h 400 512 [0x1544b52d5ae925bcf44972d13e7a2d7cb8eeb5884c427c88f1e3a38ad7b8cd716b5ad79af2115917e7a3916b59175ba2725baed8d6392df72d8c8b8f7208be63,0x10540e92a98f8e3468140505d928aa9d7366cf192d31923200781503b5405aeeb4b6864a2aa5e96e688220cea24e4e4ecdaa6746745ae6dbf78411052d54ed2d,0xa980c07b80c0415c54545480aa405f27e2b1e2b1e033fd27a4852a515149b8a52a9d2629522a29369b80cfe3e3c55d1574563dd8e9b4dc067e2a95205209b,0x84042f8295236e8a1a6ba28d157455c3468d1a34000068d4da6c68d001a35369b4da6c6f62e93e2e81700dbb1d3770d35d8f71b1eec7bb1fba54bba5d2415c,0xe4b3a33a2d645f22ff4924e4e4b3a33a5bb7e09ba01ba2307c1f7bc154f07c1dc4d183e0998cf41bb4c65236286829521dc545761d82a64e21daa05f8a8a174,0x87521c38780878085d4a95d8e1f1ee0f763dd8f7070f8f905182b5cbd2ddbca448be41674674744dd135ad6bb7b884c426aa19b6f3d355948ac8be45fe9249c9,0x15f97e5f9fb57e5a794d2a4a54aa5254a4a8a5514d2a4a54a952a54a954a5f9daa05ca94aec7bb1eec754c7b952ec7bb1d487a41d4d2a4a43a9521c3d20ea43a9,0x8740e925c087454d535af20af1ae2fab5f3d0e2d79057a6b4c82b5ad79056df5e562b7415c9492d6b45ad17a72524fdabc82b4c82bead68df7ed5ad6b5ad16b4,0x2e826934e4e4e4e4c969e9f02c3649a7de9292f79757bdd8d1a6f1bde34fbdef66a325ef7bdeb53d3aa7549074c9e05426a13e043a0d1bc0f02a135099a781,0xb49318d97898c6318cd24e5c0bed254a952a54a9318c6dbc4c6318c6dcc5498c6318c6318c6364b924b264a9ae703c0ba0ba0935cc9cb47246ba0e48d741741,0x3dc54519b1b4866ca520d51aaaa3555546aa8d555555ec016805c1bdc50d1a3468dee2a28cd8d001a356866d68b41bd98d1463076034dd8deccd9bbeccd254a9,0x586330c66198661986ee7fb929234e6a3e92efd25a007de9292929231b0b9d8d307661a61a66df25a7c9dda9e1060db26c837b0001a3468d1a05c1b14346800d,0x1f369db69ef7039c8fbcda369e9234f026934f02c333cc31986f30cc330cc31978bc5e78200bc5e02d3bf07bf07b05e2f03bf07c133724b4336b45a19b61986,0x7c993a7998db5c3968c9649ce4f274f4f26df917e4598c6318c66d31842108c63184210841d92be925b2082c31986330cc330cc330cc31bdef66e3ef491a7c69,0x188c947251cf46755a7936f3b1]) (by decide +kernel)) (A (f6 n35d6_1 (G 680 n35g (Y n35j 400 1024 [0xbaf3198cc77d8482db7dac3afbed2156c55b156fb55b17dac55b15595dcc94c94c9321bd77d33db67f70b42d0b42de9cbd93e8a20a20e11c23bd1c265767f62,0x4883e3ee3eda1df60fc49ab91b71f79b45be87343b3a76f38eae2245748b3db93588a1397bf442229a0dd1e8e8861d7e0e0baf75f7db06fb55bed62fb3afc1c1,0x4d83eb7bbe780af39a05faff5e56b40be72b8255cd654160b52415059d3b331219f5de0ff67d5ebbd3bbd9630968a2c630d747a35690d7d8441f1f9f21219fec,0x417b7e579c17b82fd795aa54160bf4a98a82ea8d15dc10582c1773c4ae956c365417e82c17e9505d6aa82c160b4b15d2a962a0bf4160bf4a82ec353ba48ae095,0x4a98af3c1ea564017ce0bf14a98a82c17ebcafb820b05fa82f165417cfeaba362cc0bc5dd5e2db0df3c87ad5e731505faff52befaff5f7c505f8b035fbc12a0b,0xf39d8ed6a9f552ba3506b4c76a2de7b7d7d41af9ef9db420d7a1d0f3d16835d6a8b4afa95df72bb95b57465d153b15f79fde72bea54e20a9c415025417eee57d,0x1df9f7dcaee0bf14af395f14af8a54d8a812a0bf772bef3db7d74763b0a479fd79fde7f77e7df7e7dcede2aeadf17d7c5e736f1409b73efbef6dfd08a479edf5,0x20bf14af8a57c52be295b056c1505fa57d92ec22c974296cb742952a54b69ba14a945a14a992d1d65e92ec1791d68a5eb0a54a953cf69af9d8af395b4afa95e7,0xa9b5bedf4f4dbd2574aef4fb23429e9a3a7d7aeb7e7f5f56ab67b2a0ebf5e54edebea0b05edf9b6fc1d657d2be82ead8f5ab63d7d4ad82b60ad52bbefbee577,0x2606be7e9f9fa7a481ae86db745245ebe76a4ba79fa79cdd3d39ae702f3fa978a9b15e7f5bfd95d2ba54aee2cd7b235ab156daa5eb4bdce5e6db6762f6105e7,0x13b78be29a1a50a60aada6db5ddaa6d373f9f9fcfcfb4dcf3b5acbefd68f56cb76d1cf69a8e7a39ede7f3b59be96db7d2e01b9fcfb5c06fb6e05582af4f49a92,0x4d7b0749505f8a57c53434b105582ab69b82d80d838269cf0739a1a18d0edeb47ad176bb7ad7ec0bd3b7e63434ab055e980d838269cf0739a1a035d105068d5f,0xdbcfed1eaeadc1c13480d0d0d0d0d0a9a155369af5a3d6da39fd6ece1ecdec06c6d4ecd8ed3632be295f14d0d24243a79fc5905d7482cd0d0d0a9a1534681afd,0x98cc7cfbef25a9c16d37259a4978321259a1a1a1a496a7054c966a871366a8c1a0d2892e4304d8e4b6a366c6dc6cd8cd0d0d0d0d0d283633544972120da6e4b,0x105f482f9e035531d8af395b056a95e732eac55ab60a98c1662bce56a95b056c15b05417d257a79e03555d1d8ed639ea9dbdbb7bcfbefcfb9d8cbab156ad8e7,0xf8bcfe7dae037fb7039e03555d1d8ec63e7b154ec6a0cbab0a6aa9e7a2c1d8cbab156ad8e73198f9e8220b6d057c505ae8ad246f1417002c160d60bf417ce0b,0x9a090c182c55ab637df7df7de43060b156ad83198cc7befcfed1eae8d69a8f707d80d40635cf2bcf2bcfb79ed350baa0ed69af5a3d6da39ede7f3b8062be295,0xfa98fd6c55ab637df7df7df7f5f17d7f8b63c5abe298fc531f8bbef04860da052b8254d0a9a15df7df72bb82f04ac0576fcaedf95342a685417e95f60ab21560,0x362ad8f5aadcecd58f5])) (by decide +kernel)) (f6 n35d6_2 (Y n35h 400 512 [0x8d6fb1bfef7bc66d88d345b74b1ecc66dc5a6362de54716b6b7fcdf6fe723ef78def7bdedd47dbb8fb791f1bdecc47c6f7b371f1bded3c76316ff9bfed247931,0x38b75718a8ac5a34d38b4d2691b978c5646315c18f023d8064e200691a691a69ac834d31434068d348d1bad8e2de14716eaa315158b46e2d0001a34d38b4d269,0x1a92362aa4d49a931552629562aa4d648aa9315592b20dec00068dc9c40006cfc55498ae24787101a34d23469a469a469a6b20d34c50d1b8b40006eba38b78b1,0xaaa87550e1e7c3c507a41d487521d4870e1d43a96abb1f1fb2d45a83e3874d874d87555555550eaa1c3e3872d41fa487e921d361d361c38750eaaa36a480450d,0x7827a089da76f566f4e3b6ef9cbbe7166d66f8d159bc9dd79e9e72b39c9e4e9aa54b9f971ce8a3a18ad79e67d1c4e727494c5525315141d487521e90755555,0x7291dd79074f291cfc720e9eeba7a717e2fa089da76f17b41cf3b41]) (by decide +kernel))))
  have e6:152 = n35d6.length:=by decide +kernel
  have f7:=S n35cfg (nx:=n35x6) q6 e6 rfl
  have q7:L n35T 7 n35d7:=(A (A (f7 n35d7_0 (G 680 n35g (Y n35j 400 1024 [0x45e993d8991da29390b7f2baef16f45253805bc24d41c64b74013c072126a0e26d6082b3d11e09c0352d1ad9e122d0241280806b6789ed66e362197ab6cb5,0xc029cbc06afd9d685ec068a5ed6855234e5d232a2a2a2a4e4050cb359b432a5945a19a19a19a14e69fa81def5ebd7a65a899103831111ab85e81c173e059b21b,0x190c1b6fe0e098d0d0d0d0deefbefbdbeefbddb0704d6a7236a722686868686869bef06f6fbbd8f77b1eee69befb8d4b6fbc2fb36df7a32e865a728a1465eb445,0x16c3ae56de08eebaf194d9dccc4867b437be82a2474282a5342891a3952991a38fcacdec068a6f656a54dd42952a54c8f20fc99503d907e41f907e42ac923c86,0x7b0883e3eb335d62c599c49f4d92b8972470ac2470ae77a2fd8441f1f58cc6d7599c4963c3b25713c7b5c9ec1f892cc8bc4962c6a25de2dae4b2bb58387a32bb,0xe465b7116d61daa12d1913a7566eeeeeb33b6c2732689025e7b3cd9448cf125e102130fecbf25b0917a712445e5f92d87733186f620d79d58cbed666c897571,0x1984c31626bad009aee83398008a0808815066174c2e985d5b17211980737633666410e8358d2118301180c83998045047921ae3ad8639b2db3b9e88f675b0c73,0x3751f1f8c8ef8f187dc3c7ae1f70fbe3ef841c3e10701cbe1b87ae1f7ef8f35f072fdc6bafdfc83dd5bc915a8b879556ad5be377c6b183cc2619cc3b1a08741,0x2836a0e5e5df644e271389d072b3c4e0e07be13763070c3cf19168c839074171439f098490e299c5070c1cc02301905a7d9804504c0e41cc2e985d232a985d30,0xbf91212fe733131cf967b65f94612f2fcbf967f7d11677a1dcbcbb5320335b20658780201013f5dc6566f60366f66f6569da82836a76b28375c656836a0e03,0x4464f11eee64f9088979e24873e86299cc7a22cbfe874ee64f46a765fd1e2f6788bf5d0945d562f266d1ed7b122767f68b3a77a15d161de8bf2d7bc67b7c3bf,0x12d1ae71811d1816e8898c0bd7a118391811d508e5388fd122311f0c62313c229e1cc44e64e62311cf09d760238c1d08dc58e4f11223249e22f08c462324464f,0x37da0d98d6ee77c810102fabead5372624c40ab54818383e921a066039093507136aec8faf82700d5ab01adc42c7b33c2cc2f2f2da89aa3b513dc09c4ed5a999,0x60206702bcd56aabd5e4abf92055aa4057abf7707055f02be057e0c86eb1c9f211cf3c490e7d0c53398f44597fd2ee6ee877274e5179928bccbfe9eba128b83,0xc121ec1206a0f7052d0483efb8240c663b4c76d8b568ec52463c5d85a3c5ad1ad1d8b716d26f170e34bb69b76203482d80d418b81a1d81467815a1dc0680a40,0x1e993a1d4f66b161ac1a41a5d99a6d98d0d212160d63d7d6c1a348485a6b7d7d6dc13434b0d06cd21218b3525ebeb8bb06868686962dc59ac5c1206bf6209034,0xe67277f2d4ec93ba74f0cf08399a9f63b1cf139840998b33bd7acc99e114f0e78e9dcce8e9c58e2713ee9789e877a1dc5e6ce6bd9a2d939ef259e8753d993bc9,0xc02a183838343064242fdf67777c810102fc1882bdd5c0d7da6d9adc157e09aaacd6cc406759aa9009257abcf84d511248dc0d4285ae0578a855ab415f02be0,0xf3e37c888ef9111e0d66f9df32165eb1322f48e2e88e8835aefba89b5fa7560dfc169766346755fc1f44e0baafdaeffadddd11ac1c13e1bf837f04d05ae409,0x9de875aeeb1c9e26bcf3c4f44ce63d0c48734597e8b3acf4bb9bba664a2f94597f9f445b24b28bcd3dc2408080a6b4c597aee104a16d44c881cdc3920e483cf8,0x93fa1d27a7f9112de17bce99e27d2c4593d1aadf43a77a66628b12fd0eb3db78d790e6426299cc67c8e7cb3db2ff870efd8ef380f9121785ef0bcbf8355be88b,0xe7d09cc9e26b12d7b7479d1e351be85f9e27a22d167493a8bccc4c5165ff43a7777327f43a4f4c6444b785ef3a678945ee9de875164f4ccc4c5165ff43a77773,0x167f68b6ab7d19cdb57be9c043a0ba27b96b37d13d993c1c213bd0ee79e337be85ebdba3ce85e9e08109e84f42449e1742fc9e899cc7a1890e68b2ffa22ce9ddd,0x1cc4d8d82dd11213d1226cf59ee9d07021d12f31366781c3a23b9e3b9e167893a48914c4e8424ef0459de874449d27a0914e9d3a49de810266439f4314ce628b,0x640d055ab21f60c1f60d5ab8307660e41cd269349a4d26934e2c490211504903e3e1c3c0051088172832807e00e1c3d6ac69d7f70fdd5ab096104a6b082cc204,0x1cd478a3c5160f97f2a5fcc4e989d4f3c6bcef45877e3bd3e3a3e76ac1540bcc17fabf41540b55addc16c156ad5aa01d5ec83e83eabf5447ebfdffb2afd51190,0x80663f5fde7d9f3a68844c5421cd478a3c5160f97f2a5fcc4e989d4f3c6bcef45877e3bd3e3a3e75e18b5eb98af3ebbc5f9e00198fd7f79f31d8fa68844c5421,0x3eefbefbdb7ed85b30b66168fbfb1984c2f81f7c7a2db0be2d85b0be0aa46a4d68f2a2a2a2abf45fa1c2d9afdfa2d81a83506a2d350f0c5af5cc579f5de2fcf0,0x95155fa0d95061e6a1c2d9af8fbf4433506a0d45a6919879a8d89af8f5fd8cc26168fbfb1984c2f83636be009b5f1e8f49c7a4f2793c9e4fb9d773aefbefb81,0x8f19cb43eb6c43df06c6d7c0136be3d1e938f49e4f2793c9f73aee75df7df703befbef2793ef6df876968b43efec43df03ef8f45877c43877c1548d4e4782a2a,0x15038f8f1f9543299a9d8c7c7ee1f1f9862d41f804d6a407f50fe3ff9279818798678987f177563c3cc0f061f986730ec7e8fac07e535d5c19a8d5b1bb230f56,0xd6ec6110e295155635c3c93a4223e347c6835fbe11171b2bb2e9b3599c533f0f63e9fb1f4ee2951538a5ebe3ce2f48fb358f374f4ff1a3e341afdfe9d2b35d30,0x152cd63e3e3ef8f0e1cd7f6c77f236461f356add23e5ac78e91f1e1715f87b18f0f63ad1c8e5d66b507e5525e91e1029aa0b53f09aa01e183caecba6e3567e1,0x15251f3c28e29a51fb9f847fb18f8f8f8f1f1fe9e950fe3f76e9d430f0e1c7af8fc839a47a83d4349a4d2693283d4349a7a6cd7b63])) (by decide +kernel)) (f7 n35d7_1 (G 680 n35g (Y n35j 400 1024 [0x36af52b63b17a6d7626cf62dc27e2beead0ee116624ed10cf17adc22f4d7ed3f5ebd7aa3e224545f5a11684474d86c5e9b4d89b2d99d48a8a4205b84cead0ee1,0xd69370776a76a569d693bf4070e1e61d8f398641cd3f9f9f9f9f9f92a92a92a92a8e2ca0549541f8e6fbefbee6adf7fc8e7af56fadc3e9319e2f5ebd27e86222,0x298f8383dd303ea7ba7ba7eef69a4db7da640ed20698f451183d320640d31e95a563d15b6da56dcedb8da5655234e408da3f4255b191c8d39441a71c3d88cb53,0x60df7b1bde3637de0fdd8f77df71a96df78637496fbec60ed1ec0780c7a640c81a63f01e031e990320699b1b603026d80fd1e938f49d3023e4fb9d4eb274fd,0x191a9ca4654545454a54a97137be852a516852a54a9b156c7ad56eb66ac7afa98fd6c55ab63ddcd6f637df7df7f5e20a6bd6c55ab60c66331efbc11b36fbc1bb,0x8fde3c545542850a03d1c7eb22b1136479eb11d64646554285142851be850a1428e7d0a2850a2851414c8e85054a685123472a5323471f959bd7114537b2b2a,0x1ccea7ccf4419a0d3941a883be9a7283510734664f2b37a68d14de9a3a13864e509c454e272883a14a732a14a952a5394294e50a79f42850a1407a38f292a91d0,0x6305e5c274604746046f1c4f0ad70882b8c082bcac46f13c5ebd5f1188c667389e4fcce2cce7082b53ae1b61188c36db5c2b84de2793cbcb84e4889c25c28a2,0x49e4f385b6a88a88db7af46db6101a881656227faccfad05b6a88a88db1c4f27e6702729c5b636d682db1b6db6c6db65c3b627ed85b6361667db1db63789f18,0x2ce57016c1de779b7da7bc3c23840ad4512d36b7fb5a59a32bcae880806ad6032b6442713b5b3c4f95e579796d5ab5b8ccece56cdb968ed6e246c8b6d511e8de,0x166032b644d72bcadab5cbcb6b7199d9cad9536dcb13c9d9611976c32c2b4c415bbc2642b13081403bcef65ad2b4b220ad690ac2b12720286a6990ad9b3d1f2b,0x1dd316e2df74f7dd3b4d2615a62b4678bd7a4c678cf4c4f79ef7a0adef05615893a20d382b53b609baafbde4ed835233d39bc35a151689ef516a72d536a6d42b,0x8fd8a63d9c60f17991ec8f323cbc3c54280f1ce2eca8787878787b338f15b0768bd7a4c433fd6b4d6824c678cf4c46d80c09b7a83141c1e6374fd4fd17bb893,0xd0cb4e51428cb4545653901433433432cd66d0d54b28b44029cb57eafd92f1795fa29795fb2a592a91a73291951532a5495323e46a647b1d8b81b6ff768f350,0xa6753ada693869e433a63d1618f4e8834e5bb14dc3d88cb531f5a4e1db061d31e95a563d161a570e1a569a576a655234e6478b03e4762477e8b76298f91a9cb,0xda8a8b68f15228f66745451e1e56c63c3c3c21fb183b47ab0f4c3a7274fd4c7c1c1ee981f531f587a61d33636c0604db01a7ba7e8f49c7a4e9d83a9d64fbee75,0xa742865876aa7642b0ac2b3794f99f3397840871bc8b384a7f5e94f99c599ed8371b378bc72032a2a2f2f38bdc5d9d448f623c6a03f6298f67183c8ac8f64799,0x25e9a34e8529cf8a9654a9654a952a4de399a7c01f9fa7ebb8360399f338b5a6b41510c06289bc8b385e94f99c599ce3636363a9d68d13a89b51378bca7378e,0x8affa0aef80ac2b7550350a0ddecd6d0b685057d0a06ae46d7411457c507037428cb365a9cba193354e506a32efb3433422d1006a14e5cd199aa964bc5e9a345,0x857bfd7ab769da768f787de247f46f6d18566f0ab5b4ed35adf407a3181c55a16d1d6b68efd0a17efbaa8099ad9afda60af2b1056aff5e9d54281b39157abef8,0x27e7e7e7febd7bbe5625789d56b3f3f3f3fce455eafbe0406f8020447e2ce1f88ff319c6f367fbe63302ce0b3198a32da72a11f6916fda45bd1eb420af6916f,0x25e10217b7bb45b8db13636082b2f105610415e5620afa7a0ac4d9e8e5397db00811b9d9797a2a2d14bf78501a0372365ee4ecbc45e5e8a5fe8fcffd335bbf6b,0x10c5116b4d682a2180c516fb68b71f7ebd01a22021816562e82394e045440eb41510346881a25f47a5103440d1151a20688917a04088a5ed81056c02099bdb674,0x28f429a142953414baf454575f42952b0a952a7e342952a682952ebce8bc745e2f1d22978ea852a54a952a54fc6852a7e342952a548a8863d337b458562a218,0x8f8fac2a25c17e5e6dafcefda45bf6916e889da45bfd13eb207369ca95a247c67a27215bb4ed3b46247f5bbba2b43ed1d1bf69da68c60715dbd1c546f0f46f47,0x18594e384e129c476ba9d0a09faee0e7376c9d388a4654cfae1ae9d1ce76db1d4d9d0b50897629ce6edcfdb63a5b3993a105d5c7a2e0488876d87595dafd844,0x138a10d74bcbf2f1c2a7d775dd775d1c30b42c2538870a9f5db83b22ee76e00fcfd3f5aed6550fe471912fe02faeca3866494e384ed775dd74709daec2d0b0e1,0xae77d7c90e997fd7688fd19929926c9926736d8e5edd0d89b1d3d8b5dd775dd775dd75d6db66baa785a1685a166c85a16d74bc2042f87f65f936f3a7b17a7171,0x14e5b1b3e1818f22cf8607f1c930e9874cd9261d316c7926c0d36069b39bd744d8eaec4e66dd1debbaeebbaeebbaea9e1685a16d7441b0eaeeaec5443018a24bc,0x13a38ea307475183a3ae9e98c084d3a136302d0c60ea319113a3a3a3a3a4c3874fe306683a14fc53f89be29870e64cc3c8993f8a6c0ccc0d3c981e4c0d36066,0xa4480526d926da516d920a5db4bb614bb603288db6db6db4bb6976d2edaa89e26ef614df93c5ebd2e19bf2793cbcb844a753fa5c28a238e89e7423a384269ca7,0x2ce6c89acd9e8f46f6677b50cef6677b3242292621353135de1685de4ddea49bbc9bbd97441d0c8b32793ce17af5bd844ff5b6a102a11b6a11b616da847a482,0x145a19a14b2afd5fb25e2f2bf452f2bf919532a59a09ca1388a9ca2465597441d0ca728cb1344c204d5845ba1d0b22b5144cad2b4b22135691344d15ab4e8569,0xb4ed54ec89b37ea73a3a9bf2f29ca8a8bcbe6fd167094febd29ce84745e7684e3a3ae9e932664c4d137424210bc21cca2a2b591c088f64a8a99a198116aa59,0x7a04452f2104210217842f109a5e2684168421784212fcce669ed5a769d948753ad1a229709029bf97a4a2f52a414b46545a8ca9139539409b24a32d1aa65a7,0x344084104a212884a2128880d102104068d1a206890897d085164226c6c109bbd8426f4f42689b3d1ca72f4545a29789b0bf43a11684bf425e22f2f452f10445,0x6ffa137a44d13448bd3a1e9bf7efdfb5da6beeabf7dbbdda6bf7ed6428b137d61230902214590faf5bd85d052a415145848b5145a8a2d4516a22a34516a22022,0x1022755acb9157abfa4407a4081101e903d26755f755fb5fb7ed7edfbede6fdbf7efb3bbbe26ef6109aaf757a137d685155eaf454515fbfe9151445c8abd5fd22,0x1ab6d8e7319d8cbab156ad8e73198f9edc48db891870cba80d56c73aeac73aeaecbab4def3a58cbaa48cba133bb35f757a03e80ef61015789d56b02af5781101,0x1e572a24cf6ddadf2b90cf97e535ec1f657897acaf1258cc072d64d69b56bc32dac2e17b10cb5cbcb6ad4a85dacdc42da9ac5faaba3b1d8c7cf62a9d8cba31d5,0x486fc8f2cfedaf78ed6dcbdbb7be78707737dfc9ac879935b7bb93597f25e10217f2ed6c44c3fb117e5184bcbf2f5876360b223dc6c1d9dcfafcf61107c7d64c,0x17089c4f2241120890e115d4ef478bf4a2180c51f5d161df8ae9f511fa2729a27e8efece63ef58ccabb144b070b3fb219f7336447776df6d416efa5c95fbf21,0x1e075778bf61107c7c4b9d5e8ae185f95de2eb33894571592212c210cf68877126e19dce11746c122de0df477b7d1c22e11])) (by decide +kernel))) (A (f7 n35d7_2 (Y n35h 400 1024 [0xc474a429d0a72a0ca8f7966cc5cf429c76bd11343b7a53aa774acde6a77b3cfde3b4edf679fbdef0da8dae4e4f4edef7a51507bdef7aa83d95a7774ed3bb49d,0x6258aa09a18b8699a9d15ebc41da76c77a36a36a70e67dcfaa774ede9dbd3b7bdef7a73b77ce77ddf77ba769dda4ef4e74e44444444429d076f62146e22214e,0x399cc938769c2870a1c2876943820850a1c2870e1c2870d0d1d989da769a3cf1cf37a6268ecc4ed3b55055054e53ba76aa09db77ce5df3993922555c34541541,0x36a49249249d9276d69232915bcf1d354769a66769a1a4039e7009a1da76aa0943b733b4ed3b4ed3b7bdeddf3977ce5df3977ce5df3977ce5df3872ef9c3999c,0x32492493b24b76cbb76dd29db5bb6925bb6922f32492615aecbb616d89365c93fb57fdb24fed925a49fdb6b76cbb76dd29db5bb6922e49d5f649d925bb2429d,0x88220c4447a3d111fc2c3204181063bcee731987aa3c13f77398cc2f32492615aecbb616d89365c93fb57fdb24fed925a49fdb65c93abec93b24b764853b6a4,0x16fd7af5ffaf3f5fd6a5a9eef3bcf09f84cd4353bc59a8bef3bc224897f6fef3bcef2223c271e13ef0d46fb7c7038cfbcffff279222218188f0830b888afdfa3f,0x1fe22074684e3ffe1eb88888888881c40e2223dbc5a209d3d0faf1bef11e88c8a23f89f8ce6d4af5fd5ebd7afbaebaf7debd77d7afde104e65caf5e237debc578,0x4a7e818d7e1d6a5a83bcb1c3963a004c70e1c38747ad4b53cbef1eb8ae3bcef2077783bbcf47a06b87ff03881c40e070381c78a7e8f42e21ffc4440e22077a3f,0xcdcbd911eb2756f5753a746993a9ba9bace7561dadd87d3618ed36c3cad9cf6c72dad1c1d78f14e225e21711115c77a3f888855c444440daf8f9653b516027e8,0x3e6fb7f3ccea2cd459a8a74170d05c329de43a87516bf796df5b7cea1a8753d613f37dbe750ea00113613e9c9e9b73476e68edcde99a3cb2d1cdbcf4e7a723,0x2f6c74ab4ab489373500e7a7269c9ace756556dedb96dedbdb7cad9cf6c72dad1cdeddb586bb66753b6b7ad6b5a0b96b2dacbb5ad6f5ad9dadeb01139b7fd05c,0x2a54bea6226a5f889c44d4aa97fb50eeeeeeec3b55552a6227df7da952a54a9f7d4bef747befbf7d4bfb8a956e6fbaa550ef9ee6e679dd5661df3b99e9c8a279,0x1089ffd3fe83542273eaaa367c006a9001aa4680d9f1a036e00f7c006cf800d53df6a7bee226a67d4c44d4a9ed4a9ed7b552aaa54aaa95ed5ef8a97e7d4bfda9,0x543aabf1105550f0746e5550fdaa8752aa1d48750e503a8755511438d9f0001a0346cf8d1bff41b14341540146f6b14a3567c68d0898000d7c2315141131bff4,0x98cdb0be1a5855718dbe6d6df4368da40436b6c25185b616da695b6b6b19df7df7df73e1e7c3f61fb0eaaaaaaaa1d54387f7c3fbe1fdf0fef87103940e1d7df5,0x1cc66d9b65759ceb39ce59d8a08a08318282282ceeedbb7bd334cd2e974ba5d774cd775dd5274a6bbad6b4c5562aaaaaa8daaaaaaeb4a66d3192d84d2da69ecc6,0x21fdf00bf707b82f807f7fdff7d487f6b81c2f87521d7b7ba21c2f85f50ea548788b5b5ab6633195f6732bd9cc66d9b6759d673988b5b5ab6633195f6732bd9,0x39b6b5ad6739ce7390f39ccf6ca90be17d485f0be25f0e25f0ea43a90ef847b7c63df6a54f61fb12f870fef87f7d4fbfefa90feffbe1c40e25f0e1c389efbe51,0x1cafb39952b398cbf36cdb3aceb39cb170e5ab5b175ad6b5e44f226c5f226b5ad6b5f7e5ac1b56bce16b7bd710b5c2e16b3318b8579cad799f3396bd11e9c8ed6,0x235ef8c5454f87e932c10e1ef800701a1e283fbe1c40f2c10e1c389efbe710fef800d7da2001d48007521c039f5c0e01d4003bfd1050f700762ebb5b5ab6632b,0x1d28d8deb4379e6b5896b5ad67f4ce7e7d6b5ad6befcb5836ad79c2d6f5c42d70b85accc62ebaf75e7a669892b8f39e62488d6822000346871a1e5821e2838d00,0x443821c3870a1c6662822820c60a08a0b2b13bb6edac4f4cd33437a1bd0de86f4283a66aedd1627a10b13ac4f4589eb5ad306c6d83636363636036363636a37a,0x692f6d6e9db3e676cf0c39e70ce769db3c276e6769da769da76f7bdbbe72ef9cbbe72ef9cbbe72ef9cbbe70e5df387043821c10e1da7043821c10ed28704104,0xdb0baede76f35ea0492650739415ea58d55b9abb67393e4ce6736f391db3b7639ad1c5da4161ef003ed10941b7a05ad015ea5dd8f69a4b0095282d6b6769b2d2,0x1d2f47347359ceb470e68e596734d7a6734ce69e7272c50e14d3b1439ad14399c39141cc67fcc66dace75ad67b95e7b9ee739edb36ce759d7739f5adad773938b,0x5765d8a5ad365802ca5a6d252c50a5ac165dad366c4ec258a5ad66c4ecd89ac016000165000b28002805ac0b34b76cd179544f2bcdbc9a2ecbb14b5bb77b6d1c,0xdacbb5a54ab5b3bad6ed82d6b5ad4acb8f6b5ad69b5ad63198c13333fa1fd3b6318c63180dac677e643d8cce190c6433362e18c636b6b1999fd18c6575e6000b,0xe6de61ce730db36ce759d18cc676cef227913ed8c6318c6036b19df990f7b199c3218c867918b863180c636b6b190e44d8c668961aeb4dd6bae7de374fdaec7,0x55555541556e555ed554aaa945555559f660cfb307b52a5982a69198252914aaaaaafbeb48aaad1c61c917f319959f67fcc5ad9b6b5ace75ad648bf95e793c9c,0x1888cfa467d016913e8f47a223cdb0da36906f436c1a1911e8f44444442e1b486d221b46d213e86986d1b48ed4f7da97f233fdf73ea67d4a952a54aaaaaaaaa9,0x310da36c1a5b486d6d379b5b7d0ac105b124695609a4d2ac13318686d1b48f36b6f81682dcfa67d3c84482d19123f2791866181682d6fb7df0f8cc16f9089fff,0x9979e09980605e3178065a2f0dd81bbf07c1574600324968ae8b45a2ba198c31978bc318de34f9b5b5b7d124698618cc37a1b59ba990c330cdbe8f36c436c6ea,0x10633d07d059df83e0f6c6318c562b158ac5562aaaaaa8daaaaab3be82cefbe0f69293a5293aac62aaaaf600b4efc1efc1ed800c618cc31980c06318661978bc,0x9126319b4c6318cda63102392204c6318dea18c6318cf318c6318c6318c6318c633cc6318cf318c6318c66d318816fcedf1cedf929dbe6318c6318ccefd07c1,0x1f703ad29d6b5ad07cf5af6644e835a66b5ad7b3d37fcff37dbf9e7c0a922549138530cc3615e4e07819c4c89e07d613f37dbfc0f03613224018cf798df637f81,0x3d8000d1a3468dec6c50d51aaa0aaaaaa35546828ded546a9551aa46a8d283546aaa8d001bdc54542b8369215c294835555546fbeb48aa375dd69ecd67c0f75a,0x403dd3f7070a47ba21d4f6a43d252290f481cd821d4879f59f5ed7b50eb481fdff7fdf7ce21fdf0e27bef9443fbe1c4f7c3881cd821c3aa8750feffbebefa8d,0x54a9a2ea54829a2e1db75152a5fc8f60ddc7b8523014414f6df45217d4a97c07c80620a68bbe517a2ea7b7c7fe2f9db4919fedff8c011360879f0e6c10fd87,0x11a037b081220037b9f8a8a9fec06b7910508562106441468dedbe83406be04071001a17e2a29f006fbe105440068da2ef945e8b8dedf2008be2e26d2c5a68d17,0x1521d54a9a54948752a4387f7c3c529103a90fefd253effbe1d487521c387f7c3fbe035a58834d1005200036e0001aa46d171a0368ba91b45e28680d52368b8d0,0x67e282fa9f7e929a5efa9534a92952a54a952a55313ed403b5b1b94c55c1e0988298aa4a62a9298af7fdfa5141d487521d487521d487521e9078aefb8aed4a87,0x1f7c3a6c3a6c3870fef87f7c2935d1b94c55d4a0b88298aa4a62a9298a5558a52a6294a953494d252a54a9a4a69298aed6168f6aa7b52a54aaa955a4aa5629313,0x375d8ea6eb83dc1e058dc1763e3c07104d87b83dc1d48700f8e1d361d361e7ee50f7075b831f1c27e7e7e7c3a6d361c003807bb1c3df00fef87]) (by decide +kernel)) (A (f7 n35d7_3 (Y n35h 400 1024 [0x1c7c7812209bbaec7bb1d4dc9b0c7bb1c1369b4da6c0000154157b9f585a3dae3aa6d5f58dd763dd8fefdc1763e3d1683e31a2dee8b5369b4da6d369b5a2d9f5,0x1537063e3829a5494f772d2ba92dc18f8e0a695253494a95217eeba95d4bdfb831f1c14d2a4a54a952a54a9ee7e9dcfd1555d78dca6ebb1eec781e3740d1b82e,0xb186330de676cdd4c66ea6199d9bc6f78de677edd5e677df8d3df800de6d1b4f31f3816491a5f0d2697c33186f3e77e5c4eebb1c029052bb1c14829baea5752,0x7dad6b46331b4cc318cda6333ffd8c31986330cc1318c330c6318c6330c61198631846318c6318c667ffb37f26725e4dccc618c631bb9ff1a7cda76da7992469,0x3df77bda973bdf77beef7bd667ef1cdb18b2e2cb8cf2ea5d5e67bccf7bdecc583ecf3f699a669756bd3d7353fa160cfe9434bed77baeb35dd7b59f4583aeebba,0x3b89799f87e66bfff5ffffffaf7df7dd73e2167ecfdec2bdecf3f798bec5ff7bdef7bdef77bea973bef66c5ff798bec5ff1b5c62ff6c5fa4efcbdeafbddefbdd,0x57dc92e55cb4da6d05600b00005a1568285214beed0569683f9f8bfcfc59bf3f0fc37ebfff7febdf75ee7e2d7faff5ac421088b9f82adcd7ffff896237e237eb,0x158da8da80daa8dbf510555a8dad7d05cab9db4f43a1d594e9428b5e8da8f800000002c00016854645a15695ac160b58761dc95a6d325dac0001600000fcc43b0,0x1cf739cf72733db66d9ceb3a86bc672097e7319ce7b9ec3111110be8895e8888b5a2d9b5a1bae7a17519ec5a3316b2c7c0016b00580002d6b5c645da56aaab51b,0xad600b00005858176296b4d95556a36b1b51b501b551b7ee20ab651bb5bb65dbb6edbb6ed8a58a5ad6ed973872a89e633fe63b9cfb36b5b59ceb5ad6b3dcaf3d,0xd78ce72fcc6739ee7b9ee7915dda4661cc5ac5c7d23be79e7b95e70e746bc2bce1cd8c30ae1ff71c5bdf3dcf73cc3c51cc35ebe6d6b6b59cdbcaacdb2b1f000,0x10dc4fc1f05f1800c5a2d1f168b47ced8c7cf037c1be6f37dbe0df6fb7dbedf86fc37c1be16bf07a8236fea0837de679803c8df6fb7e221bf0df6fea0ee79de9,0x309a133dbec886184efdcb6e5be0af178bcf040001a7880002f168bc05a2d3c15a782b40602d018c0ed780c05e32dd3c165ba782c70a21db0180c676cec178bc,0x81d4b4159a8b3538b8040310226936d26de2e44802d7c5df166f4583e1a9e6d6df18c687c42db0945b6131bb87b3be77d677d677fb84eff7dc5cb4cf858631bb,0x160006ea677e66ea6d19babcc70e2737db37533b66ea676c34f7ee06118fbcda369e677d381e07be8c349a781349a781ed8ce041b5b400295d49f00257e07170,0xc309a8c5c89225866198b9130c2b5b17856b84d46c23a82df6422c5f6a85eb8912b585fd4f7bd0847ddf7e1fadf1a7c69349a7c69f3683eda78d2c349a4d2c,0x130842133ffd839ebe9d89ce3331866d06d0a57527c00b80031f1f75dcb0df7de936d26d0080e213f3f3e00b5f7bbefe6d6df317d417c3e2185cd8c2c5e1350d4,0xfa7f37c1bfef37c3c39dbfebf276f99bef318cdada637e667edac318c3e66dec4db4df884210bf67e45ff63046608cc118c2618cc7123f99826198c330c66d6d,0x1b7bdbefbdb7b5d740b1ba7e7e7e92d25b8de96b5bb6eefbfae3783c6f18def50c1ef078deffd75d77bd4f0007bc01ef18cf37bc0637a9ef0181fe799e6f37ee,0x8da8d8db146d837e0b06fc160db06d9e83e82c1b1b1b1bdc4fc1f05f168b47c5a2d1f06d8c1baf19b17cfa7b98bb1eec77cbae5f6ec705be14bad0654a9575d6,0x6c77ec77fb31bbee2e5aaf874a63430e7b9884efdcb6e5ac1b1b1b1b631a78fa0f820cf046fc11b067a0ad3d05803636363636b45a782b4f0568c1b6306d8c,0x2fbb600b4b9768d8d8df63636f7bdfa7e9fa57e95fa7e9fa7e9faf44f576e86f437a7e9fa13d1369735e89eb5ad36b6c64d5df10fa54af770e616219fecef9df,0xf4da690ed348769a5d348769b0eca3b0fa6c3b52b52ee95a692f4d25ee952a54ac3a56b46276b4dba6dd36a568c4ec3b0ed6b52b462636363636f7bdef7bdef,0x6c010544089a56b2dacbb5ad67cb58160ba41481770520580c1765d876a560a4014a0988760b0a4ba54a952b0e95ac160b05976a5637a58761dad6a5637a7494,0xe72f8ce6567d9b17ee7316b5b39b6b5ace7598ce7316ce6d65be17e5ca5feb5c762d65ae32bb2f427801cf4ba5e6be56b5dbb6b02ed69560e2e1db5ae0b5ad6,0x134b07e95a3f461a7c69349a7c69f3683eda799db19db180a1ba98be64fb68c9ff6ea676c34f6cefa0fd07e9df467b384e3ef368da78d269ccd269cfb6333cd7,0xdbb6edbb6edbb61d876b5bb658afbd77c42be0fa4a952a25cf6f0db2f8df788882740fa6974b9ee7bbefbae16c63d3d872b0bb3bf787d8c1ff7b75333f7bd5be,0x611d0e6be72f8ce6567cc5e17e7316b66dad6b39d6579ce61b67a73e9b4d21da690ed34ba690ed361d955463b521da92d2529495693fb128ab49692d9695add,0x1ec3d0bafac5eddb856b1d08e85b2894d8b94d918b1786118d8bc30df059e44439f188470ec9c962e3a1847423b20e9e9c2b3c85be175b7d8bdbb70ae1856b58e,0x2bc08042e042f2178ebf1791e03d47a979e5e1ea79ea83d41107a8f54492170f521710b87a870b67129b17861978c431deafb1108e1c38e1c5efbaf20e9e9c2b,0x6dd7ce7398b5b36d6b5ac8d5672bce44e4f39287339ee6de739c8b39ce76ce6d9ceb3af2f178f5e7979e80f418c67bfcbc5e43d7910bc80885e79780bcf2f1ef,0x139ace75a3873472cb39c9ad6d4c6ddb0bace727c99cc917f2bcf279399b798662bb2ec50e58a7276296b76861b68e697a2873450e68e68e6b39d68e1cd1cb5b,0x15aa1ad70d45e98e99a62477a2e8c550e77623ed39339c99c9a3b73476ce72734e65c99b79e4f27333723b761d8672c3e4ec3b4db4e3b68e68e68a1cd1439a39a,0x3ed066869d5706d545da8cd9a374230e44d324d34ca7a6d573246ed457bc4115cd9a318c6389a338cf1635d3d0d074f471a34f49b933727246ef446bde01d3,0x3ace75ace739ce73934e9cbc91ccdb59ec8e6d9ce6dad6b56d505f3dc7b62b550d473dc8b79c8d5439ee3db16aa269891d18c3b15efbacd34f2ab758e278b8f1,0x15eab709273b5bb4a0ca0e8e68e4a0af50c6b5cd9ab55959ce4f933999b346b58c631c23edb2b0b5c34d1cd1cc91e739ce7269d2f3472f2c7336d67b239b66da,0x9cd35e99cd339a79c9c5d976296b76ef6c50e58a69db4734bd1cd1cd673ad1439a2873470e68e5976c2ebb6cc46de72b1aab73576ce727c99cce66e7235ea5ea,0x730f4739b7978e390bbc110be55439b5ad9b6b5ad661ce739ff3985df8c39550e6d9cdad9b6b5ad2cd2ddb345e5513caf36f268b]) (by decide +kernel)) (f7 n35d7_4 (Y n35h 400 1024 [0x66cdcaa54b39c9f26732b9a39b3463cc7db656e6b869a39a39923b76edaadd56f6ede6dcd1aab6b39c9f2672dcdcad52ab7befbe649edb2b64b900e8e68e3937,0xc2449a831e556579e4f27333723cae6e739b5a1cdb36d6b59ceb5ab76f23559caf391393ce4a1cce66e6daace739b79cdad9e6d9b6b4c9e759c94ceb5a18d52a,0x4d40bc3091244cdc99b92449121722489353274f4e19f5066ef3618613c3c9e185acd4001c443a510884d4352186159a90acd49e184f0f0892266e4cd8672261,0x2ea461877dd7beebdf7df7de13c3c9bbcd8482700b91c90c2e4df274f4f275075066ef3620885f505d38ed4d5c42eb5bb718722b74e217585cd43521861350d4,0x7471c9be9efa7933779b10473cf70bc030d7152a5add5885e1df7df7df7dc2f9ef3779b92413805c8e40b835c726fa7be9c33779b0e79ef0c30aa550b5ee003,0xefbef6dec78784e900b91c9a39a38e4df755baa87e39e6bceea86b87e27393e4ce2a54f0c7772a30dc73b5657befbefbefb8f7b4eed37b67ba35c805c8e4d1c,0xaa1ae208943900f26272712e1cce7787a39ce66e47befbefbdb7b67b93a402e47268e68e3937dd56eaa1cf35f4f150d7094390f26272709cce778739c8f23df7,0x3346b1db9a35e4e9e9e4ac2e1758e6cd18c6b1e9ad63585d6b18d639ab84639a12e69cd34c9585f2425c9ab9b366cd9b93372579239a35eeab75510473cd6ab7,0x139a39634eac4d35f74e6f563b7346bee9e9f579e6b1cd9a31f563d35ac6bcd6b1ae6afbdef44d39a69d5e7357366cd9b37266e4af247346b34d35ed5cd35cdd3,0x1d3d1a64eb274bd4dd4dd673ad648f43b749ce9393476e68ed9ce99a7339e6de7a727333723b761d8672c3e9b0ed36ddedb473473450e68a1cd1cd1cd673ad1c,0x46bce793c9c9e1ee73be72119ce7390ce7316b439b6739b66dad6b39d6b5a6bd35cdd39a358edcd1af3a79e9c85f2bccdc8c63b0f4ecbb2ec3b4db1e1e5b5801,0x74bd4dd4dd673ad648f43b749ce9393476e68ed9ce99a7339e6de7a727333723b761d8672c3e9b0ed36ddedb473473450e68a1cd1cd1cd673ad1c39a396cf739,0x3938d5c4d49b9cef9c85d79ce730ec6d68736cdb5ad673ad6b4d7a6b9ba7346b1db9a35e74f3d390be5799b918c761e9d9765d8769b68476d60074f46993ac9,0x239a31ee7557668d54d1dbeee4dedb54aadf77373a39b3476d52ab63eee0f73a39b347def66aa9aaba26e4d34ecd9b366cdc99b93372473463caace46bce793,0x1b7a7f359ceb4733d1cb6e2a55b9346aa68edcddc9a3b6a955bcf737331cd9a3b6a955b18f707b831cd9a3cc639aaa6aa9ab5737269a67366cd9b37266e4cdc9,0x1c958e1d6ed8e1c396171c3870e1cb1c3870e5e9e9ad79dbb6175dbd3d3cf39ef90baf3a79e9cdbcc4915d976cf3b67a76ced6eddb67395b5be97a7f34f59e7a,0x5b48e41594f4d653b7a7a653c82b64e2c9465edac2fa6b29e9ac635b5910bdb17a69e98bd1679085e75bb91b76e268add6885c2e175e411da7a63b20af2470e,0x15b6b1c82b29e9ad6d646ddb975dbd3d3c82bdedad6ccc77dc2eb17a69e98bd17d842f92ddd8dbb713c472f71dbaf208ed3d31d90567070e38b1d6ed8e1c3870e,0x57a7a6b58d6b97]) (by decide +kernel)))))
  have e7:280 = n35d7.length:=by decide +kernel
  have f8:=S n35cfg (nx:=n35x7) q7 e7 rfl
  have q8:L n35T 8 n35d8:=(A (A (f8 n35d8_0 (G 680 n35g (Y n35j 400 1024 [0x27c978ca99c7ccce3a3163ccce326671813bc7483bc6d590db2a6c072126aa6f1f2fa23cf06ac06b9796d44f0b6042e16d72f2ee336789ed66e282b30ced9335,0x1f77c967f77c86329d9774e9d28994c4c6531274e98994c4c650c0c24e9ddd94c493197777654874e9d3a7c313a25ca773c773c773c773c773c49d277661d1b96,0xd3fddf937d3d95da3e4f727b937d3f7ef9cdf207c9be9fbf7df207c9959bd80c09bd959b7c9ee4df7deedf7df7dd4793dc9ee4dfed3fdc9ee4f727b93dc9ee4,0x8f71d8e48f363dc7253f3dd591f66dcf253c6229f9eea3e9e75c87f929e4e437b26f907dc3e9f9641f4f24fe45354bfb26ebf35956648af6b9d69e5643aaf93d,0x119f20f2618fd8d1b191b2bbdea779564cb623f699a781e91a9a1428c81f20fcce1e4c3ce1c326465568f36436c725a3f2a321e3feda326478e7639218fe725f,0xae4e662639b37bcda0de64eee64e8449d08e78e9dcd762cfcfcb30ef81263b7596f8d87c9e327c05cee22e4f19d53932a325b23b3d01f5b25b4508742887932,0x1026249d1a6249da6364f2779dd3b466ef24cc3bbbc9d027493b483a49d259ddb33b257bb22e4e605cf20e11c3937777423a117a473b8d5c6b3c4b39b2573a49d,0x98ee9d3acfec9ccc4c73259adee9dddccc4c736636cbeda1db3dbdd3a49d2774c49312777773dd3a74e9d3af48989d12f33b9e3b9e3b9e3b9e3b9e24eeeee9d,0xdc7fb8ff77b771c3a2443872d169c50f8b448f1f17c7e3e2ed0f8bb43c0891e3c1c7e3c06ae95b8b83170335a4db4bb020b771eb07bb177347bba0ba0b8c4e9d,0x1ac1eb641c3dd95cd16eead5b17738a1f177c3c7c5f1f8f7c3707ba0bab5682e803980a6e3c06ba0ba03406c839ab01bab71eeadedd90751dd8b5d59caddd5bd,0xf3c3867c7c5e2f8f995c3bffc7e39c5b1f16c7298fcb1ff050631ca63e64e2c929abdf7fbbcf1c951e24b1c9cd8f7070ed26ee6977771eead59123771c3df087,0x2488d8e4fc5f61d831f32793d8e4e64e62311b1f808e5ec09118dec25119c493f9279223249fc88cd846488fc0c46488e5279223cc9f288f9c5f39fe33e7f18b,0x1ec09119223cfb027927f2236af64944f27f61d866493f9119223e49fbbd813d8702793f991e2232446488f8e2311f1fb011d508c9e2333588c911f3993d8e23,0x6801e8101c719e926ec8b340b8a050130c4fd771c387019cb5ca7033027984a161e8055facb4cb1cc2cf063b397977396b36ca3d9e2713dc09c4e276009d818b,0x3992cd3dab56b36cb5a7c07367b55354be3e5f4454d52f809cb46ac0b3dae5e5b5b885dc31d985b5cbcbb8d51daa3b513dc09c4e66ac0b3dab020200249f3c13,0x24ef13e5e5df651ecfe4b4259bc59f67d9e27e1c2de16f36fe39e8f867cfe33fc7e39b73d20b9dbc33fc52fc71edceda59d5555cffa5ceef3692689cc9cc9cc9,0x13571ab9043a0b1eeceede835b7db720e5e5929989365a3c071cd77fe5de0b426ee53bf968e12dddde4d56cc94e06604f7d9febf5d9e5a562719ebb84ec7de27,0x119cb4836a0a0da83920e483920e48282402020da1d8e18c7e394c7c98f90763a0e683020c0839a0da33a0e45a41e6b483c7b794163b1d0720e82402020da6ad,0x1be9d9e2727363b5dbcd8f9d663d2cf7a703299e0de9efb3fd7ebb3c25bc4f9ef13e78cf5ddbcb4ad97977d91389d80c0977d9f2d9e27412064836a09038e4041,0x51d1f3de8fca3e32ecaecf7e2c0ac747474727363b73bcd8f9d663dd5a0ba0bb7a3de2f15ab6f4747acc7ad97979a666b766cb478068b66bb3cbbc1686ae253,0x8671fbf410e836b21c3b1d9cbcb66e46acfb3ecf41643d9febf596967d9f678177d540d7ee0277a3de1a3dc17555d78bc1ab89474cf06f800b4b3de8f8cc66f,0x73e3f1f3b43e75554cdffa48f8bbfeb07bb3bb3bb3bb3bb2f2ed4c81c720658780c9050724f2f5a0870e83920e49c1eb4f3643facb4c878587414c8040cb0e12,0x44f584f59053201013f5dc13c7cf8fc725043a089eb5613e5e59980c06020dc07f5dc30181483ad1870eb4790ceb475a0f9ad1d2cf8f4b33574ad9343e6b47c7,0x10fbc9e3e7c7e392821d077a0d6adbd050480404194f7beb56ad95d907b90720f5ab65e5da99038e40cb0f01720a0dd968397ad07241b9380b44c4ec0b8b813d6,0x1474747adcdd589bb7d6bc5e10481920da8240e390107787de83720a0dc837648396f41c907241b906041b9077a0d6c9043ef41adbd06b6f41ac8282402020ef,0xeeb73bcc963ef02ef4702814947c66337a3eec04c1ca3a3a3d6adc782effceebc632edf8cb89bc13773981734747277a3a3b1f7f3bbbbc9aad9c174174adb47,0x392f6b78fcf1ff1f8fc72438b298e99f16531caefd8fc9858fcf0e018c763f2c763f1c318ebd8318f9938b24a6d7755b67bb89deda6ee279dde78e4fd22494c7,0xcfca713be5edde17b3d7bc12caf9ba361f278fa12b9d9ff6bf4e33bce2f9ceaa0c5c18baa0ca050033f19f3f8c5f3c3831d8ec7cf8f8bc5f1f32b85117b5bc7,0x92509da9ddd909bb212276cb69df4fd7704f24f3bac763af6dde3f1f32d16b3c4b5dbe9992758e49d24ae8c7ccc4c7329179f3c33258fcb1f3c74ee7c259f,0xe32ec8d3370d36f7dbbcd5ef0e272d5013be994ce33199b22763efaac4e61cdbfdf7f687cf7a6664c9daca3ffb28f0bbc65eb2d328e5328ee2ce2f77327836bb,0x249aad9ac305c6586e0c47ffba56dde253ddd5bfeebc5e37a6664c9e6cd2cf7a703299e0de989e92666db664dacdb38cc6136784b7b71b478069766ca926c0,0x58e507639858ff8298f68763c1741715ffbef1beb07baf178ffbf67bfff999b7d9893136735cd26cd77fe7759cd59ee35c6ae273bf99b338c4b57bcdc0db6bb,0x1e1c7e7f1f8e71605c5925c317cfe317f8fc73c7c5b3af160502dc6df6db6f9809838f029058317035fb832832cff19c1f8838072acd5c191abcc3872d5031605,0x9a0bf0124af57e2f9dddde4d60e0e2e090029fe09f9a40d7f9824098240ff0640fb609fe0ac704847bb8243902a67a5f8fc70e1c7675f1c0ad86d33f1f8eceb,0x125bed93ceef3c727e9126034848417f934836fb336db3417e024d2121c9a0260e55eafe59d7832121c7c19080d82d8ee03520afc135824e0f2d6ecd21218b,0x127a727409d24ed20e9277921e4848533a672169f7c1badfe3f1cfe3f1c38184317b71f8ebdb8e42bdb871d7b71d7b71f9e3fe3f1f8e484912c9b8e06dbfdb7bb,0x49e9c9d24ea7b74c4931e08be73dd5ec7493a49de39d3bc7313a25e677a1dcf1dcf1dcf1dcf12749e781d026249d1a6249db84f4a437d093b496fa12753c49d,0x20563941d8e6163b87b298f68763c174175561cabaf1beb07baf17812cc493a49d2131253dc9d70364b7fb459898e6d56fa127493ade6fa6662639b51b45b77b,0x7f19c1f8838072af8f0654b30e1cb540cc0b9941f330e7f8efed0f9c1741715ff8ca21575e37d60f75e2f19419674b381c2dc1c03956e0ee0ca9661c396a818b,0x23d91e323c1e0f1587870fd8dc5c48adfb8bd8f21ec99a63c641c0e4785bfc8f1273c1e24f8b647871438f561e6c838735f5bfbf91b2bf7cf15e3fe527ca0cb3,0x1c587c7cce2dca5ce2994c5b16c59c57177551c57140c735febf8e6bf348d9f1b3e343cf9767f751b3f269767c7e7cff1c9f3fcffe5d9070e3d587adf870e781e,0x1fcaca0fac3cd7efdfc16fe66be3e63fa834d768d7663f9bdd7ee2b8b938ae2eebcc8eebcc8b8a1dc552d52d50d269b54b54c594c5b2c5b234e2d8b283716dd54,0x30cccda56f49ba4c3da2dd630f561f82cc260b3c541ea0f5260a1a50d286aec5ab2861ea4c14c5941b8b60aa62c3e3f7c7b93b365afefa806fa982df53f0d269,0x135f877d9b7efdf356d26da5dc387943c9620cb110cd93343b343b8fbb59b918b45a7143f49ba5cbd996221f4c387d3687e93819ce32be70699377fe78c3343,0x8f3c1878d1e0d64787236693ed18f127d8ec4c3fa6e73377187b8a1fa4c3f16339fbbe3d6221f4c387d368f749879ae35c61f7f236463f8f1a6bb4dfb31fcd27,0x7ef298b0f8fcc27c6cfce3bc8ff97e1a46e55e0e1fb18d9ffbc367f21b94f8fcf9e1a4ddcd2eeb641cf175630f588ba1dc61f0e1e50f258830f026877c7e5b1,0x6b40680c0530f680d7417403e634b83bb839a5ced9b20e1c3870f30ec7f7a61f7b2349a40870e6934878e6bf8e0f9a4d26934e2ca4c321baff5f87c58d23716,0x72aca1a5cdddd5ab399bb87b5652e500dd5ab0f6be1716f8728e6bf8e0fdca5ca5ca5ca5ca56329729756c5ae53165316506e2c3d94c587c7cff77e1fe39756,0x6e0e1c387b83e9af20e1c0e55ab070e1ebc1ebc1c3870e1c3b8b9070f8b655ab070fd8dc5848e9adc5ec61c39ff2af07af56ac1c3814da6b80d941940680d756,0xd61fbe737b51ed3f8f1d4ea7593806e75b50f93c9e4f2dc3f7ded977ca6c6d28136e68f5a87c9cf127938df7793ef6a3ad78eb6a3ada8ebbc9e53ada87ee6af2,0x1e5e35f2a4799bce92975e10caf0bf2fcbde17bc2fe5e70a736d933a71d47b26674987ccb1f25e3e663cd2d63ccce3e66718179c74879c63f7cc0f415ad3aef27,0x1a3275b743372a32a325342851bcaaaf90c87dfd01e858685255135eeab30d10f9a19a550550551d0f92bc4f3c4f4bcbc97a557494bb2f078d7a7b94f732f3c25,0x1c60f15156f1e6ae3576f2aa142468e3cc371187dfc8cab78fb94ffdd7891e7429df45d591e887be835be8df46fa295141d7dd0a2951421d0a37f30f7d0cd52cd,0x15278ffb54e478e7634431fcd17c7b8ec688fb63dc68a03d4d0a123c8f1be47be80fde3f9b8d5dbc79aa2843a123471e786577be478c2a1e35233541e378fda,0xb8fb35b4187bc5bad5168f75b7bd4ef1ef0eed5263c3359a7830f0af63433762a6850a2d0e70f538f45867438675b41c3d9a3cea2d1e706b6830fa55aa2d1f44,0x4e36363809b1db9c3cd87ee51a4f27ca4f27938df7793806f68fdcf1bf23f70275de4f28fdcd87eea6864a6d91d9e86c4d6fb68a10e8510ed2d1687a2c3d88f,0x51d93ddacd66b342bb5e4dda75af06ce3ac9f637168ebbc9eb0fdf39b8ce5a349e4ecd352793c9dc8dfbbc9de3dfbbda3f7de3f7023f7027593d61fbef687,0x81f40fa77a6debb1bdf7de7ddb67bf67bed36ecfbddedda67a366b5dcdbb7bdef4ef785660aece6b6f9c6f239c653982b767673d7b797675ae2eefba7bad3adb,0x1dd47b9ab7356fbac37b56f9cce5d9a6da3d9cd9c3fbb1a34677f79c7ab79877768e04ca73673306f239c05dad9cf66de6d9d6737acd35bb8dbddd4dfb6fbbfd,0xf07805af79486bde6fbda5acf27b766ab5bd7b735546b7ce6e3396bddcd5befb806e6adf7df7ce5ce5ce6fbdb2e529b1b4a04da5df7356e6adf71bbefbee6a,0x97909097f2f7ef835e9ee53dc3870e0d7bc30f0785ef3a3c3f225ef084bde17e5f97bc2f785fcbce14dedb13dcbca9364a7b9780783c1bc1e7079a5f0e131af,0x152b0d193b1ba1f7de546546541541d1475418e8a3a309d1c147541d6542c2551366eab30d071cd1236e8525507541d51d0bc87a3c4f3c4f35ef13ccbedf0df4,0x4d67b6cf0226136d811b66fd1ce329cc26bf1b39fedbf9b3ad3a044e32c3bccb0da714afd2b657d9ad91366b4d4ad35a63961a0c706a161a0c706a0dc9c1a838,0x6923813fdaad56ab55aaed2e72cdfcbbe502fcee57ff6feee5581a96c6f56c6bb5daec012c6cdec8bbf7700e6f3697fef7eb74b7d2de26984db39ada48efdeed,0x15d5de1334f805bf77b2a4988ab1334f80779de4d75e0216875a5960300249c066c87a042cb4cc2e1772e42d4b52c4195d54d85bf6c8a6a9a12859a923d2bf546,0x23cc8fcafb0fc931f7d87df6658171eb4e03364b5ebb80f7d99a7c01c44e2299855fadff7f7d87afb7aee19a6ae14b52d4b52c7dc1e190ea6a9ad69ed7d0493,0xda6abcd5aab7f5575aa2755aefdfe6ad5e575e0216d5ab891b86b5df3f11f9ad701aa885ac42d67f56d67daa9f896335ac9235ad4d52d4d52ed4ce22b7e711cb,0x12fd6fcbf2f785e22fe5e085cb820042080d0821c1e517be44293df2202020202005e08521aff57dd5cdfaa6755535535afd3ab93705d6a89d555d556fd580b66,0xc2e16a04a8284976ad5ae5e5e96d4a85dacdc42e56a2081044a7b96bd757811e10886e88bc2042fe5e35febd705d420b82eaf04772204bc13c5bf08f084bdaf,0x595e7d74fbf59026d92244b4d1f583f1594b94bcfaf3ebf2b94bac2a2512da6d0e5c962af3eb94be4b0a8945715f2b1ac07b660217f35dd530935e0d5ae5e5b5,0x7e67e85a9aa32a6eb3ea6ea98494654bad489645d95e7d74d7e682f2bb2b95f5d644da6d0c5a2ec032fea67eb9fa7eae5409b6433ef75faf94717e0b862f917,0x1dd67d4dd4854e54dd54583fbadd6a5d7f36411b257260bdb62e067c6ae367c0afa5c0db8177c172833e02a5217a428057669ed4a6a5404035f94bbad3faeb9f,0x372cce251fed4594851612b27c867c87969f6d46f98277056f99f9f215d98daf03ed79f5e7f97bf7c1781b702eeebfaebfaebbafebae7febfdfc334ddd54dd54,0x5a9d9cccec95866561974d7debb3f44b4d1f583f1592b89708bcfafd1739758744a25b4da1cbcb7b9560d9f592d6d7e57])) (by decide +kernel)) (f8 n35d8_1 (Y n35h 400 1024 [0x186dadf4bd3f9a7a7f201d5bd3f9ace75a7f1edd3db6f36175d1b12817d31329312513d3299a3236c791db0be77df352c5ed0bda808940be993cb26c9bf9a299,0x165b6cf386d9e70dac2e8acbb76ddb76dd7b72b5bb6eef9597a7a6b5b551b76c2ebb7a7a700eecd477df2175e74f3d39b7983a2bb2ecf6bdb67b74ecf6dadda1,0xdaddb757d54d6bcc9249857d54d53eaecbb67db08a9da7b126cbdf75f4454d53cfb3924933da91edb77ab8623dcfa258410454fb6cc923b0c930d996da1b676,0xd8410454fb6cc923b0c930da15db35db3ed8454ed3d893686c3b6761d97beebe88a9aa79f6724926786d9e79e70dad48f6db2ef77b7576edbb6edbbbe567b72,0xcb8c738c708e5c6af41cf8f83b5e93ce318e9e176623872bd211cbcb8df0f1f0f273c19e427909e4bcf3ce7939e2faa9ad79924930afaa9aa7def570bc7b9f44,0x67856ed461a4877aa1dea8615ae5e5d70acf0f21dcf16f8a9aa679092492790afa790c3d5cbc30c27909e4e37c194e77e23af47c29be433b5719e5e5c72ef83,0x19c93b8c9399255354f3cc635bf31ec2a988b1048553eaf7dc930ac6b9758d72f9ae5d535cb8d7392570ac6b9758d70ac76eaf4de15e6395354c7673ce49248e,0xdb7275b7edb77db6dedbda1276f6ded09389c4e2713ba23ed2767d2713049c4c1b6e4eb6f95b7b77b977b6edbb6edbbbe56b76dd7c5ebd1537c54e158d6d5c77,0x93ba23ed2767d2713049c4c1b6e4eb6f9582ddb076ddb76ddb777cad6edbbdef447dbdb6f6ef5f6f49dd1efbd876877df72713a1dfafb5f6f77b0edbd876df7,0x1ee5dcba8f964259772cbbdef447dbdb6f6ef5f6f49dd1efbd876877df72713a1dfafb5f6f77b32db6f665b6dec4eb6fdb6efb6dbdb7b424ededbda1271389c4e,0x18881ff4424fd11bc444311c4371ee20b23e237e44351814409d13b0cf9e73c3d104ec39e70f4413b3cf3cf0e79c3d104104bb3cf3cf22e5248b9499772ef7bd,0x1fe37e444ef6c40ffa2127e8888881c3db1dc3e2bc44447a3d111fc4fc6a3b9cc06633881c40662225e22bc7870b888ae3bd1f8c61110388f47a223f81c320703,0x181381bc6f1d10edc7b1cf878de3f4f3fa781bc6f9e2279e06318c63edefec7e080f77031c0456c0e021ef78c6f87bfb83c1cf0319e444009c479ed8b443f9e8,0x622bd788fff88df93c0c61115b10388088f47a2202205103880887c0e190790381f87e07e1f81ff414fd036b2303f0c63f3c6f9de378e206387e238f0eede3fe,0x23e3ad64232e3979e718e1a2fc18e1c380e239e2bd781c43591881c47a3d1103fe8849fa22222bd78f0e17fc7f10381c43181c457af03bd1fff10eec63b2c90f,0x47039f81c0e1fa88f94ca6531f97971cbcb8e5e5c710465c70263874098e1f81377223874098e1cbcb8c7e729ce0273c3919c72f3cbcb8c74f0273fa83298fd4,0x36a5a83bc592004c71641c59204e172f2eb01389ebc3b1af3c7ad4b53d1de7790b97ef25e5d63bbc813ef0715a26423021c4bc67e8f670381423cb8e23ffff9f,0x1dc75eb8b302cd786bc57af5ebf6b857b5bfaf3fad57ee735ca703f5ca75c7e0638013f414fd12f035cbac712fe5cbda8b8971ac04d63881381d5e04eb8e8f0e,0x463956ce518c76ebdf618defb2d9ef7d947db4e3b0ed97476af5f8275ebf875ebc5787a35e2bd787635ebef5eb8f7debdabd9f5ebf689265cafef4888af1bf37,0x7827fbc7fbc7fbc6f1ff61d863b0c761becf7d9fdbff7dd4e09bc7fb7bdef7d86f7dadbf2dfdb7e5b7e0ecfb0f7e0ec3b44511cf6b59f6df81610c560fd6c24a,0x11faddb836b76de1f7a3b77d653ace0dad6edbaa77b7b6fe92fdbbdf0ece0d94eb0ecbd8dd86d4e5b0c76f7bdef7bde104120aefdd8ffbb6b787ecbe53bcb6ffb,0x6cf6dad6edbbdeaf3f0ec3f497ec3b3db6cec3b2e63761bcd6dbef65fbcbf7bde0007f33f679fbb6b7b3b6766be49e79f96de53bde53bdeb676f5876f679fbc3,0x3defa81ef7cbdef86fabeef7bef7bdef7bda777b49df77beefbbeefb3babe49f7be5f2f3f7a4beb5d976f58a4d97beebf149293eb4fbdb6dfbddedd5dbb6f5b3,0x1eac6faabef7abf797ef7bc1ded277ddefbbeefbab5f77cabf67ef29def0f3f7863f7b3cfde18fc3ee907eef7ddf77a3ef7bded03def7bdee7eefb7f77ca777c3,0x1eca63fdcb8fcb8eefbec7fb53bb1fed79fbca72d6b5afcb292b5efbafc524a4f973f48beafbddfbdf77be5f7be6fabef7bdcfab53bdd58fdd58d7d5f9b5f56bd,0x3e558000eefdd8ffb3f67ed4eb47e5c639718e5c72e3ec7c631dde97dde8f63b4bfd8fb971a9c31a9d25f53a238a9c39753a5e5c7da9da5fefbf5063f53b1f1f,0x19ff0daddf8c97d7bf741c37a5f55afb975c97d6a76f5bba9cbf149293e92fafb9c4913a9d5ae5f397975f79e97f31f5f7e1ff76bf67ef67e1f5e70faf926531f,0x18144e27e191fc447a3d111115e3b8d477398df30111bc406606baddc7fdb8fc31af7dfd2eb1ae5d635cbf972e52572eb1ae5d635e97d7defa5fdfb5fa7ca4949,0x3ae96d74dedbda258ef0dad615b5d02dd10ac1bada55d2acbbef67eefb43b88565b3c4fb2efdb06f6ded9777b4445a23ce0c475c82bd1fc442e0c4447a3d110b,0x3e9512bcb0387c3e070f7bd46f87bd63a39e063ec5c215dbee2143be775d9ee2b0856df7b6f75b7b6f6108421224b855b98a7c53f6dc56dec2b6fae96badae96,0x3de8e27def557bd7f557bdeaaac7bd0381c46e38f47a204210a07eb8777a1ef7be204f8f6306e78ffa1ef878de3810a3d75de87be06318c63edefcc205028085,0xe78577de1436a36a36a36afd706d46e917bd5cfab85757bd5ef54713ea849d5cfbdef7b8577bdef7bde8e27deaaf7aaabd5ef5573ef7a2ef7b8577bd7f7bd29d,0xc3e2bbebc784aa2f42abd61eaf58af5e3d2a57a1ef82909861309855ef5144e2143e1ef85f4a895e58558fc428fc428557c3deb1d10a3f17633cf3cf0acf3cf3,0x1d469574be85d469756cd7cc6573ecbf3199ec5336ceb3a085c8a172be5caf973dac0ecb92965caae9eb98af5e050288c48bf8f47a22bd78efd2a132bd0987fef,0x1ce736ceb39cf72ab9cca959ce797e6d9b65759ce7ace73908ce731673ec86633fe6d9b6759ce5f9cae739e72b9cc57af11dc4771e8f445abc2fad296d167c457,0x1eccf319e633fb31a9e6799e6336b69bb7bcf213c84f279cf074e78f3c7bde786ecc0603766efb799efecc10f669963d8187df661dd8cc787867bdf9c36b6b42,0x2799ee7b08e61e30f0221eeb9ab6bf6106f007a1ef8088561cce1187b58cafb1cb3c3c630c66d798dd99b6298b69bb9fefb3368e6d30eedfdbfb86487426ecc6,0x1062b1ec562b15558abdb155ec551b154a3155559d62abd8aada66d33e7c5d89e633deab0ca952a1510a19f9f87b1c3bb86c3acf33cddf66369615afc3a584f21,0x1555555551b5557aaa8daaa8daaaaaaf5555eaaac55633b10bb62aaab04262aaca55effffb06318ac62ab1558abfb158ac56744c5555cbbff72cba532eaf58c55,0x1555555eaaabd55555652ac3de79f70aca5555873ce155594abdf7df6aaaaaaaab9caaaaaaaaaabd3de9eaaaca55e9ef4f7a72e94e9eaf555546d5546d555544,0x1d2aaabfbcdfdc2aaab0e79c2aab2957b7bfb555cd55555557b5555528aaaab9772eaaaae5d7f72cba532eaf5555415544aaaaa22aaaae72aaf6aaaf5551aaa94,0x1d097fbf7bdef7bde12f8ffa0a1ff08209aeebcfef5faefb585760ad775ad6b585747f5ec2bc2d0bc737aef7d85615056b0ac28a6974fd3f4ba5f0feb0af2e9ef,0xd7157febc47a0a888d77e88f47a22222d10545788fe22182b3dcc44447a3d110b876b90b0c85881464510b197c7b0af7b0af7b3cfde7bfdacf5ed3f5e12febb,0x1b4ae2e992dc5f8bcab0c76b5ba6bd7f578af15ebc445a2d9b83aafaec3ae5782b3cd7cf6b9f557af9b833aeb8abe455ebc5915e575ebaf3ae15ebd75d762eb9f,0x18284104e9e98b622414271718f8bd9c1706d6d3ada75ba6dd23d3b4e1db4ed3ac259c1b5ada75b4e0e2f75aee2e1613a655a574896d3b4ed3876706dc5ec3,0xe779c2f99fa44c89d253396594f3cf9707237e596e473d9c1ccf3cf665b99f4c9e67d14cf489d220f8bf171f17e2e3e9e911c1b3836114e10761d865c82865c,0x63a4d3a4d073ce39e71f4f4cf966e398be39e9cf4e5f38df98ba33b836706ce0b836707a6c3b0ed9656d415a82b50574ea0a34d0f53eb39d6a0a7074e0da79f7,0x2534ba7e9fa5d672e7ecf52a473cfcba10b5111f488f3f93fe888d44447a3d111687f23f88e2fc44efe67b98885f444af4444440e1fc8587c2c43e32f8858cd7,0x1f78e6d8c1099e5d4babda6699a5d5af4b0753fa960cfb3de67bdef679f9fccfc0002ef45aeb35dd7b59f5fcd775ad6b59f73d7bbd667e7e9fe39bd679bf9acf3,0x1cc59c8467219f67fcc5ad9b6b5ace75ad659ce4bce74f3d39b79cb39ce56cdb39d675dcc731ee72274e739e479cf390ce459c86739db39ced9ceb3acef9cb33,0x2119441fc0deb969b4bf967b5edb069c01605d82c16b4db4eb0967b6d6b69d6d380171dc400255849400168de201618058760b3db60b4a00b2640956b82d9c39,0x3a62652624a27a65331c46d8f23b617ca3a3e797b73b8b2cb723cecf6e6a58bdb9d996e4a6993cb27a2995802d6d6c400160000bb2ec1983db6b4d9600b0000,0x15adae8dbb6175dbd3d3cf226723b8b2175e74f3d39b798ce2bb2ecf6e767b74ecf6daddb2cadadf4bd3f9a7a7f33d5bd3f9ace75a7f1edd3db6cb25c7512817,0x74fe5dacf3d4fea7f53fab644216579bb3d393eac9f5673b3db9b6759d7562c89619ce5cfa65644959dcb9cf37e5f9c591cf6c19ced96574fcbf4b910b2bd3d3,0x1ee71b51b51b51b51b51b5cbb9772ee5dcb2ec6d1cbabd1b511445114451339441144555ce5eaf556212d798851a4579dd766bb2ed9e767b6eb3db662f6d0b4b,0x15d2ae957fd294d2e95742d334ba5d7fa309eb330994d184d75acf5a0d2b1fa562e845555d672aaf7a557e9547a5529a5555d774bacf4ba867cf39e1873ce19fb,0x17f7bdef72ff7bdef7beef7bdf67eef85eefb0aef8a77becbfdef97bdf3fabece5efbbe9563def97ddef58aac6662176c55556084c55594abdffff61a66959a5,0x1132ee5d49899772ecf9643cb21e597681cb2e94cb2eb27965df67ef615ef679fbcf7fbd9bfde7bfd6d71fdbe93bf7bdef7bdeef7d97fbe093bdf77beefbbd,0xc7fff604e89d1cf98e787a20fb0e79c3d104ecef1bc73c23cc740f46209d18c63ef7b0e79c3d104132ff6718e751729145ca41d2525034830be59777cb2ec6d1,0x1fe22bd78f393100cfd1fff0bd5283dd717aa0135ebff1e00f671ffffc679826388e609cc13982422717f0f8eff0be9512bcb0011fff9c7ff8e17f7c3ff58efe2,0x7ffca0da8da8da8da8da8da8773ee16f7fe948623d8ea31cc7abd1b5050505050ce597220b1545557397abd58af5e023f88c487f1e8f4457af19f8237887a3f,0x3d67bbe67bdef77bead5df077bd677a2ef7ddefbbded6aef7ac677ddef7becfacc2bdd63fdd614ef595abbd62b3ac7b158beeb3be5677bd01ffff1f00cf301f,0xcfa2e5268b948ba4a4f3748b7b72589dc9627725cf6f258ede4bdf2c86bc97e6d792ca6592d93cb25b33f7b0a63042679752eaf318c6317533c5d7193eca49f,0x72ccca952b2b9309e4c279cecfe66cb9d6574ab95f74d6b9eddb9d7dd3d3eac5b8b75f74f4fb3dbb73ad6b5f9beac4d35cebb6bef7abdf75f44d3d3ad5d9eddb,0xb1998851e458b2a52b2c2b66b67f2559fcb776d334cd522eb35d2e974bab0644c7e7ac5c892b3952b39cb9ac571cbf37e73cd96e73b3f991d973dd3f2bac8842,0xeb3cf5febfd4feac199c5f89f9efffae4495fdd2b39cbff4867bfbf3ffffe73b7f91d972fd3f2bac88122167fff3767a7fcff9fffce769fe39b6759d085962ca,0x15ea867bd7e7bd0cf6c19ed973dd3f2bacf7a2cf573dee57ab9ee7b9eda513cdb3dd0de74ab9b842bbffc42ffffeebbffec2b679da3d8dd6fedfdb42d0b4e546e,0x397e9f95d677e677e67a73d23cefcc8f7e64761e6d9d67439f3d5ea8662100757a1d50b0add5b076c3f6eeda5d2e8175d5d2e974bab067bd959ef573def7b9ce,0xe7a4f13e93c4c6318c631f4f48c761d863b0fa6c3b0edaba9aba9aba9d3aba8789e87a1e87ab0644316406b91250fa65673947d2cb73ddf8fc8c7964767e7b65,0x1b6e16dedfdb5be834890348933d7fa449adf560cf75d059005cca09595e9df2ffdf9877cb3bd859ed972fd3f2ba0ceba6403219e9cff9d74cef6df36ceb3a00,0xac3d5ea10281404672f7e95024aefcb0ab03ef2fc77d8e155f0f7ac457af1e952bd3c3fb7c4f388b997e711715ef57c75fdf7d800000dfffe10fc0330b6f6df7,0x187c770f8087bfb87bc70f79bcdadbe9e1ef7be7889e781cf38e9c667bcddc3def79e4457af11dc4771e8f4457af1dfa565f95ecbf0fedf115ebc7bb55efd0aaf,0x185885c3e1f115ebc43df11c5f9e271d0f7c1bcdb0ff1a3bf44831f43e7e3bf368e6df0e87bdef928818e8f3cc67f9f13bcc67bdf1d99ef8799e67f821feee1ef,0x19e4874e3874e67bcc67bcd15ebc3e227e21f11e8f4442fa2257a22222bd78f0e87be2063a22bd787fa3f834321615f0f87c47710f88088f47a221f10b10f8,0x312438168e1c0b4cc61a1ef87ee266d90e2da61c66d1cda61d243a48c6a318d467bc3131a9e6799e6f50c637a867d698d4f33c71873cd3ce6336b69a3e93c851,0xc944ff9b4736fa248743e0cc7b0d0c9f3327fcf89f61a9ec8619867c5688d027c1a33f47b387c0a2be6a7c43e7e073e3ffcd1f489faf3f5e78f36b6fa01682d,0xbd95d8ac57b158f62b158b5d58b5dec5aef62d77b16bbd8b5d558caf5d8aaab5defae39e12938d58c55afd63d8b5db60d5db6b9a1ef89ff447d3d03a27ebcfd7,0xb2bd7631f5ebbd8b5d6bb2bd762aaca55aef7d77b18c5631558aac55]) (by decide +kernel))) (A (f8 n35d8_2 (G 680 n35g (Y n35j 400 1024 [0x7315e0e1e46d9a0f5edf7dfce7bfddf315e0ea3df7df700df7af6fbeea3dd47bee37ddf7debdbd7b7af6f5edf7df7cb9f377cc57a5ca530ca04a977df7e6a8f7,0x3afc7ff2550d3f9bee1c387df7dfce7bfddf315e0ea3df7df7df751efbd7b7af6fbefbef5edebdbd7b7af6fbefbf2dcddebd2e596e303339bcddf75857b7df7,0xfe7e4bcde6efb870e1f7df7f26b7ef9cdc3878e47239f9bc72bd1c34fe6e69dcd3bfe0df77fc00dcd3b9a7734ee69df71fd92537a9f9f8693495b24054d92fc,0x1aaaaa55a039a892e512525121a520151263ad4491c8e472384eb53f0d960a7e1a7f25582c39b26cab0e6e3af9a90f9cdcd49544949495448a24c75a9cdfcfc1f,0xc38721c3993343b343bc5bb59a5a873219e1cad2c21d61b6952b667dd2b5e234ad874ad66d2b64d0f2688c93647dc9b0e439361c3936d0f5a93695b55554b3,0x692768f4f383cd3a43d6d4bd4e77d88ca49c9de234938749335f1183e4dbbfee9347a61d31183e5ce48da5728f8721e70e1e768f669d5266affe943a5952ca1c,0x11b146c6c95b1a78ffba9277649e478ac9c31f0e5dff74383e1a7952c93863c0c390e1811f96c47e5b11e34783499e1e3d88c93ed334f127873623e1cb696c53,0xefbefcd356f016db0db63b947725ee4cdde378de378de378de378c4fb6537286e49dc4db7577276e40dde378de378c65b1b27ec6c5bb1b26ec6de3788dbc6f1,0x9b13befbf36ef77cc6fbd6ac6bb7ce6f5ab6f9cded26d27ddcd5befb806fbefbeea3dcd5bee37ddf7ded5bd7b7b56f6adf7dee96e9739bef6cb6ca49b4a04da5,0x3c6078d61befbf3547befbdd956ca53ddd78df7ad5b7ce6fbc3efdf7bbddf7df7bb7df7debdbee55dbefbefbef77bba8f7bbddeedf7deb56df7de1f7926d981,0x54f35a8779ac0a9e6bf47ee1ffc954b94fcdf7ad5adbb7deb56df39bda4da4fbbddbefbefbefbeea3deef77df7df7bbddd47bddeef76fbef74b74bbef332d96,0x180dd3f5dc187303dffbbeeccb5edd9df7ad58ebb7deb56df39bda4da4a9bdd1c8e7e6f1c8e4723869dee537fcdff37b94dcd3bdca6f729bee3f729729f9f9e6b,0xd797c970eb95f7de226ebfabc57f9019771705a5c65e5968c0f53f731961daeea380df7cbdd46cefbdc7acdc7acfa9facfa9facdc7acdc7bebdfd7bb3eeecd6,0x1cc070e1ebca3fbdf1af8dbdfbef1ffd97d97d92f7075cca35c69fe41d75b57abcc50ebe41d736fb25f9d37f3f147afff3f3f3f1311c5f25fd8af6497d925cfd7,0x150d2fadf8cba4b98bcd5d2245c039b4974992e93c05d438eb62e9bf9f837f25fcfcfcfc4c4717c97fccd8ac5e6ae917f79b498aba45d438eb226ebfabc57f998,0x15f7b97caec973ab2e77d72fce9bf9f977e5df9f9f9f8988e2f92ff972f72f5973f5fd5f7afe6b5cef87b11375fd5e2bfce6f36aaaa967cd3e7373fb3fb9bf0d,0x12724071eff1f2d1c25bbcdc7b8cdfeb5a7c05fcb47096eeef24b32ef47959e39c6414ecc662b563aece662efaef8dbdf87b1ffc3dbedff64c5acbd6f573f3f3f,0xdd31224cb65b2cb149884cce3cb2c521331271dd2a9aa59acf6b67309f2f2c254f139299893264b28e2733255c27b8309fd4cfd93f4fd66ffaf7b011f9b3d4d,0x1977f3bbbbc9aad9c12dd2eed6289940b2989ad58c4ac0fe03f816051391396eeed6adbb2c04c12eeeeca92b563e4177fcb71ab8d6577a4e577a4dc689b89dde3,0x1de6de55d78cae323fbbcfe03f83dde6c66337a3de39bab23eec04c1cef4747bc56df589bab71e0bbff3baf18cbbdc65dede09bb9df5b7e605cd1d1c9df2ef47,0x3c37f0dfccbc0bbc252ac3d0254996796f94bb9529720e1d4655a8f92d157c37cbc691273c794ccb2c526273338f2cb149ccc49c794b056837a3d695b68e8e05,0xe420e20fea9e2c96fcd952b7207c990bdc9964f7d157ea9e2b6f9d903e4109721592512ebc042d0e76f3e4b40df40df295729af1cddc9b7ac0ff93fe561c0387,0x11a3dd0be37c347f6ff868f3fa6672af977ca1cfecfea97608cfeec1a3f868c54f12eb4f10cb26592d770ae15afdc87e23fc9eaeb9321659042d7ead7c175b5e4,0x4a15ff59a3d9c5befe728aefae757c01547ff0d3fccdefd5597d96f9677f5afe757d55f020df023edff5ff85ba2cf05bf5553c51f05cbef73cb3f7b01008f97c,0x72e1a5e97a59437e37ea199f02c0b4e105a7082ca1b286c0b69719ecaa1b6510953d8a8bb652fcd13be572b8781caf33997134b5e6152f21837fc8df82c54e1,0x7d09697a5c2e9f0037ead13282437e6185f8012946ff134b0c959308dfe9650df9437e50df86334f80568ad138136cafcf7eb9dba7427b9611dcf8d9f9ed2ac,0x149c7c6cd3da94d4a672f2cccb01806640212da67ec8d3f9ec9fac95026d95354bd2d3e74b5689e96c986172b34099dfb5a7c002cad15a02c984a1771e82d94e1,0x25d58065028018767cd573a5cbc9765eff877f2a43aa8e3e1741694ae1442647d36c8991f4db93636d2cdb9999648932dc7ccccb2c5262697338f2cb149a5cc,0x543650eabb4636097268ed92b884b0810e8bf68b3bd78025e6132e21cbcc14a253a8444a11aba74441c34f929873309c7ce6531d7677666380210dca7e5d3f,0x1e326609224e3df9614c4989464ce3f4b14946718b8f8db2d9c6657265dd92ba77d3b3c4ebb167e7e58337c0ebb74ea328ca31422a1150ccfaaed5d1f5747d5d,0xa030c7114a6f452394296fcb6bb8570ad6b03f11f9bd11544165bca15afd5ae8c96d634c36d755891c493d6e88f97eaeca523d105e9b6493c7df46c6d461b7a,0x5c5c501c3e9e9864219c219473cbb870d019d92445b0f2488b61f30ee5cb9c90f494e271d253895dfb8f261716c38a71a536714e3cf0e018e2e3cb8b8c30c71,0x2bcc14a2f4a771138c339019ddff4f27053f9b21e938e938a6d7655a426e9374da421940a00618e7cf6f8ee69dcbfb31d72e7373a79b9c98781d7399f3773971,0x4e5ccca9f9b9cdcb970a3b10efa7dd9d73e71713a1a033a1c32a1a8f36ce36a41ca1db1d8c3b8d8238a25c696d92714271210810e29167360979874b4fece,0x2bac9875798b0c579f5e62f31759322512da6d3a487a4ee5b5d92513cd5707f7729d3e367ce9774cc9dff919ddffe49836664e4efa7ebb8332bbe9b39f2dcf7b,0xed07e2bda0f821758757257315e7d7cd7cd7599c4a25b4da3167d762f2b0e24e32cb965cb0e5d65d9161c658662afbd7c8711161c44ec22457b41f8af683e08,0x1f8a97b76a561a3e347c5494747455063a98f67541d1d508a707470707541d7c685c99f5d8bcac98b64cc1b32eb2ec8bcbbb25640bcfafbe2f90e22761122b,0x3d3c3e2dee9bee26be51c8e738df7171338994ee34a6ce7139c4e71586831c1a80ca0cb0d070b0d0b0d06383506453832c34229c22a93852b0d1f179f744fdb,0x355df98f744de51d96f394f7cebee2e2e251dbe23dcc41a66d9ade53f274d3b3b93a1cdd5755946539a1f0e5eefc8fb988c8eb4ec8e538623c85b28ca7539ade,0x19190efc3dc390ad87948cb452321a3c387230567870e1c8c919eae5c16e1be7461b1389d34ee68db88b7c47384a715c15c3aa6ddc9f377050ce91875a75fbea7,0x985c6e14e368771a56ba1bdc36b3831c1ad11c6fbe71b87217fb25bff647655ccb7dc159ed67065d441b8dd9f7dcb82b86755ae20dc3fbb821737dc752eaea10,0xb8e447a7cae274b90939c696d9ce275671a21b2586da57ce2f95ffbee5a6b86e6e1565500dcdc364cd364cd19ca0ecd0f67b59b918b540e9bee2507713389c6,0xe4cb21d933df90d9e453e438d90e364ad90e279c9ff93927ff334d5b3130eef26faae9e49d932badc99643ab399b35dff9e43578354f394f764b8d5c49aff4df,0x1b99057378975f42190adc9964b4574335dff9e435783592e159cd53e21d6f46ae1469b138e4ffc8e22cefe7911f20b33bd5ccee5c11aad9dfb721b21d06590a,0xc333d1b870eb9137372e73d37fa492e1d26e999b66e6e74dcb9cc3e9788e9b5db90d92d1642ffbbff25d964b82cf7e436793910ffb59c5aeb6435aee662b96b,0xdafa4d356cd6bbf7c9257abfa6d6b19a74ddff573a6e5c143e9788e938e6f9c1c401bbe717ff0dbedb6dd2b972e70b9c0dcdc343788877e4bd9c4386f110f843,0x3cdfbf7efdae01d9af9f8869fdfb5c17ed62171d4eab86b821715e2b5885c15aed70ccf117dd57efc99b34333c44357abe1c3b5bd5b31f98fb18fb18ffd5cb82,0x4e37908310838350338bf296ce281bafb4790f720ecd67b3d9e81988473e81908e9bfd2b1147e93749c621071d27071d314efa681f4daefdfb5dadb7d99b6ddf,0xd2de53ddbdf72de6e5c30dce77f373190c67a433941e1877a776c3cb796a816865a507aacaaaf90cb9df8ce5a38df7ce0e29523267b3ef383831c18841c1c6f,0xda2b9b48b7dcdebafade2c856ef0fbc5943da72a433ef0e683891ed91de1fd0ce2de2aaca4715bb4ed3b47bc3ef123fa2b68ee142b43ed1d1067586da56ef38,0x6cf6c9f187564ea75669f007e7e9faee22bdb32e75a959261e70e193273aef15bb4d2da778b217fddbef01f78b19b4e59ef0e2dfb48b7ed2247471085c16f15c,0x4e713ab38b34f6bff75acb02d67d4e03df5faee18051ad6402d4cfd91a7f6a7eb3bb2a6a976a67f0cfd386c96ae218489ad42ee079e19d8fbb14ecfdf79d59b8,0x1f4b46029aa5ffa704dbb81387b767942738244cf3b3b96b4f80737705dff966af0699b8f4ecaef4b435712cb8d3dc6000a99d679c273332ef53cac92738d33b,0x1357834cdc7a6b2bbd6446ae1334f8002a76789e2cdb32e73b6e6edcac8ae6772e08d56cd9a7b5ffb8a65807339a7019b3712b8b2c028c732007267ec8d3f393,0x4e0a9560a3669ed7feeff6581719cd380cfd65a42d8051ae3201fe99fb234fce13f4b46004bd42ee262b900ae322b82737ac57050b6e454d6e472404382effcb,0x1af59fd66a8d46a351a8f387f765398a0e7184e87dfd7946b6bb7f9bdbb655e2b185196d763835db9ccc55d03d38dd6d5eaf57abd5eaf6e92ed2e72952e529865,0x13652e45630a35294c34d29b9ccc55d00f86ca94b9679183872d50122434bc7c7965b8e9cdf1f1e52d2ce59f319ccabc5630a352ce433fbb7268c55d03d66eecd,0x775ca62ae91750f72244da6d37fb9d78ac6557e8d51efe73de01ccf5b03ef21cabaf6ee96f70051a8d46a3df2e72ac39a54b94a61969dd952ac1474a530d324,0x2b0bb2e92e62f357489172bde6d555159f34f9cd487ebe4ba4cfecfee6fc3542a1f017ee4575095f5ba6fe7e0dfc95611c5f25fd1ffcfcfcf98abf35748bfbcd,0x67efae52fbd739c573bea7f644da6d2fdfc8d90ce5630a352b4d39ecdc9b9b39b90e55b9db365486719cc1c396a81d37dc4ce2718a0ee26171a7b6538da1dc65,0xafecf98a4738dbefe72de17c97539becfe89379fd3a6cdf1df780bcf7b5efe57dbf4dcd4328e7ecca491bcf28e2f92fe8fef50a53a753e32ee2e2b99c4cb997,0x3764c6645e75d8b78aec9bf259c48f01b79aab198c47474747fb7fdc0437894cd4b7a23a23ef6775e0d3158b929fbf20d1f0bf7f262b8b8dcb94638deae7e63f,0x785feff7fbfdfeafd56daaaf1b546cfd5937636d1a7daa9ffd7f3fab56ad5aa01d5ec58fe57fd3ff4ff237ebfac757958d63faff7fecabf2c7d93f2cfcb9097,0x2338ce60e1cb540b6f9c65398a0e7184eb9dfda1ce9f1b3eaf37ce16e0e55f07d39ecdcabefe34ff99f3ffa72d8de67eaf2afabcabeacfd5e56358eaabfebf8d,0xe5233d148c47862b973d6e8b70df3a31d8a53a7bdcf1b945be239d70570ea9f7727dddc1433a461d4af9c5fc8d90ce5630a35cb4d70dc9b9b86e439570cd952,0x2eab5e42b842e1146b82007477b84fc434fce0defa6e368f705befee1c8571396fb82b5883a842e5c15c33aad710ec437dc148c1132309148c877e1ee1c85ec3,0x2b0e6b157f6ed0014e324817c98bcd4976fa0f94302f02ea1e6fd028697dbf4dfc584717c97f47e0fc97f3f3f3f3e3315749bafeb157dd8ac55d430d811369b4,0x3bf3998283e661cf8fdfd794704b74b91576555cb0652efadbe94b00d825e4395776571f20ca94a1c396a81be5ba548938f2cb71d47be3e3ca53f5d25cc548b0,0x3026783de439575edd33ee00a351a8d47be5ba558734a97294c32a672a55828f3198a215765ff55e7147beb6fa59ce3e6390e55d7b7357b9abf546a351a8f7d6,0x18375ba3ed827ff41f1fe0e0e0e0e0c8406c193f701a903582697cc1faffc6fa40cb19be37d07cb1fcb1fdbadd7660fcb1c1edded10abb2ffaafd8147beb6f00,0x1ab56ad5e6af249016ac1556380d8382682fc1cd5abcf0e1c2dab561230481f9a0f8ffe029b0704dc817e83e9b7701a43066ad9a0bf06ea0fa0fafe6fb07e809,0x1539b78619d0e19df88240fcd0553faa05360e09afd5355903726aa6ab07205ab055e60360e09a0e60e6ad5e4fb553fab0553fab5706ae0c1560355947705b055,0x3a5e97a5956cd364cd66befbc8d94fdbd48b3720ecdcacf7ecf7d9b67669abb3ef87a9134336f0b343ef0c387943cb78619b7861c336a46f9ccd0e733e039c6,0x8121bae06dc0bbe78697ce97ce97a5f3a5e97ce97c34be4c21930ae1a5e97c27082d384169c20b02d38416219c3c0169c20b4e105a91384082d489c20416e416,0xd1829ec433d88796eb6ddef9a13742ef921e4860edb3dba23741ec867b4f62181b702ef9e1456f96c85b64b2db2687db6505b85760614d908d9ed90367b4f6,0x234201141bbe8209e6c113bb467aa33d519460a8c082a305d04729e608428c5d7d6e8a222ae84095744b88845d5d888abb111576902035769111007d55da328c,0x88204f4de6d16d82e8102096d8227768fd9225840825c0fb45d07b0436080841a2])) (by decide +kernel)) (f8 n35d8_3 (Y n35h 400 1024 [0x9a14ca66904c463a122177d634ac42f2f2e397971cb8c72e31cbcb8ea68cb8e79e71d43870ea1c683a870c63870ea7ae23870ea1cc131cc131c31d2f2f2e3,0x158d70c308ea58edc756e3963a8769e98e341d43addb1c39935bd910b941cc98e64c75145b04c7304c72c74bcbcbaca6334194cd1fe89a14ca65334d4dc08b7f1,0x42fa622d26214f4ca2f7ded85d6cfc77a5e3b85d669a7a6690546ddba162175bed10bd4510b85d72eb1ae5d635cbcbae5f4d72e35cbdb5cbad1e5c6ba9e21797,0x118eccb723c8c761da6db2cadac9d5bd5d4e9d1a64b27a1e47929ad4dd4dd673ad648f43b14d669a653d33458d6e04776fe36f71db806de9e9c026831adff894,0x11e5c38ee3b63cd3d10b8ed8f293107d23cd3b1283e99a3b73476e6f4cd1e594dcb411cdbcf4e7a46e0e596e479471a3e4791cdc8e8988edd87618ec3e9b4451,0x1cb431cdbcf4e7a46e0e4791cd1d1511dbb0ec31d87d3688a231d8769b69c76d64eadeaea74e8d325931b27a1e479a062329ad4dd4dd673ad648f43b74e4f4db,0x36cb2b327adf3be4a6b4ab4ab489373500e7a7269c9ace75a726fadedd393d36c797123b8ed8f350c42e3b63ca4c41f48f35044a0fa668edcd1db9bd334631cd,0xe4a6e6e2a55b83df7c8f34cc77df754aa968ef9ee6e660f6e596e77ca3ee8f90ceeab2147477cee67a733e6868c4b1df7b32dcef9dc76decaadbef6df72dbdb7,0x1cef9dd56f47c77cee67a72f84734446258efbdb7b2ab6fbdb7dcb6f6ded9ef664f5be77c94d69569569126e6a01cf4e4d39359ceb4e4df5bdb2c9509b9be77,0x8e6cd1e631b2734734734a4d9aaa6aa9b8c1dc9a699cd9b366cdc99b93372473463df75426e6f9df253737152adc1efbe479a6a3befbaa554bc77cf73733dded,0x3a98f75426e0e68e694dcdc54ab70639a39a355b8edcddc9a383e231cd1cda4623b6a955bcf737331cd9a318c73473463b6a955b18f707b83]) (by decide +kernel))))
  have e8:199 = n35d8.length:=by decide +kernel
  have f9:=S n35cfg (nx:=n35x8) q8 e8 rfl
  have q9:L n35T 9 n35d9:=(f9 n35d9 (G 680 n35g (Y n35j 400 1024 [0x65806c12944944d6ac7c82eff96e3571ab8d5c4ffcc58dd31224cb65b2dc6c8ef8f8ee97fe65c372c7c978ca99c654ce3c499c7106e671c33bbb8f6ae9996e3,0x1bbdceb679ccc327bcedcc985ce16149f6b7bb5b57000df46fa011ceed2bd2adfff7109fff6149c4f76bffd999fffb02ef399ec12dd29c55628e940b293589ff,0x26acaa5ffff4a31db55b6a77f8ff69b7f869766acd5ff95fed0ecacc662dffacca6fff399826b13ff9c85cc4293693b5b576d5dffbed6fb5edcc96fddabbdbbd,0x6edabb6aeffba66fffba06def9971548aa4ceee97e1acda67fc337b0cfc1ab65f699cd5b47ba46ac31a2dfe38e6aff148a4ce506067e199d94d76da7d94cfeca,0xddff71abb9a4dd6663705dff9dd783571ab896837bcabbfeeaaf302e6523e64b35bcdafdb51b24d56cc32e5b4036e1b02daeb3ffefc4dfff7443bdf897431b,0x6e5b0052315e94600c4300641b13d85f7e806d7a01c60103ef2deffc14aeffba941ff55957355bff6a768e05cd9edeffc5dff77e37ffe7035bb80967368e49ab,0x1411851b0b0a376b2368ba5dff1a61b72daed4ab5232daed48d76ac65b5db20ded226d24ff6adf2375b5aad56ab55da5bb9b90900294b6ca4e44b91912ac0d45d,0x78db2db2fb6636dcedb5db6db85411854118541185411dadadadadadadada411dada4116d3635b8d8d6cf635b7d8d411851b0b0a37686ed0dc81b9037206e40d,0x65e439579e5be52ee54a50e1cb540df2f1a44854c58e5332dc6ddef8f8f2963edd9e66fe39237ff337cc3e658f92f195332c499c7116e671c23bcb8f6b29996,0x547bcd1adf9ccc141fbf0c85efebca38f7767aacaf649dffd5657a0037d1be95e9544c430fb0a61f768af66067a1933dde7c9722b19559f32977f39efa52f25d,0x6ab2bd5b15e9772c430fb9061f610dfa57bb5e95ef195e9596f73198a2158c6f36deeeabce28f7f26b7d2ce42e6390e55b25bf76b2df6b7daf4adaca8857aa3,0x274ccb7807f8df6885631c4dffd5634a2ee457bbf9cf780739037de439575edf2370051a8d46a3df2e7294b02b9a54b94a619720a9560a38f37ff5595ec95bff,0x171f655d10ab19cd9365b3654867283b91bc8b540329cd6df38a0e7184e72b7dfda1ce8c776728cb630dc869a885513139a2447be68907ef2a26d6544987510a,0x78ca99c654ce3f0162ebef1163c70b338fc0e671d9e671ffac4f9963e4bc654ce32a671e22c616671ed2c72dc77efffd574428d443654ad373fe6a5699c9d9b9,0xfabd4e96e63abb983660d9854c2a6623afbc48599e073069f2538aaa28e94bb29d547621f0bb286061d5471f0bb0b28606621b621b3a3b99c6eb6d627ccb1f25,0x23795b52f5187bf85e769fb6d730b0b3397376e5ee08df330a1b903720a6676cd6ca74f6ea6ca2ee47abd5ea1b8837d41989e070be070be070a5d8585f030c85,0x79c4e7d5cfa8c389cf7f89cbf6857ed0afda1615fb42d27ecfdb97edcc2f3eae5d9d94ef6caa45640670eff10af5730a53f62acfcffb21bffe6ceec6d6dc8dc8,0x3fffef1ede0dd2a4f16fd5eaf542e08e08c2ffadbfd6d496d496d8991890b0ab6c11855b642db216d914b22938fbe59bdb39be5dcdbbbb76b6edef9a5cd2c4,0xc29dceb3bd465b186986996c687f7bca3557673627f930a4ed1b6898534c26ce682764cc3526777ff49e4dbcbbf57abd5eac11ffc1185c11a58230beaf53c3b,0x20617d850389eac7ddada3635fbecf6d1ece6df7fffd44ff93886f51b10c4e22393ceb313ceb24dceb85bf0bffceb478527d449b74dff7ce79b68e7138877a89,0x30b9c85cc42d6809af4d6fb5bed7b6fb6fa07d03ebd9b986a66733054cb660185990b0b336963b46d33db39afff7fcd59fd001be8df4020adda57a55af5efdc4,0x1baca9854c1b306cc296218b10c98fb6ca9854c2a6067f9419672830ba5d5b15316218e6eca0cc4283368a0c7af6181998cc5acfecd5af6edeede73310a68d01,0x563e974af4ba005d002ee27a37d001be80174f9486d228303030ba53cdbbadf4ddd6f06e90d7d7636eb0c0c688b27b688be7b688b67b2ebe5ba4181975eead11,0x99fede7b46dacece6ffffcc6fa37db695552a457a34bbeffd501001a5df6956809fed5b8ddc00d46a351a869f0f930f996f469f252ecb90365581a8ba005d00,0xe7a48477df608c1749008ff58ffe730c36fcc291e6021d1dcc7ef6fcee63d9b99a4898b13405b5b59cc34d9036ce65b1a01def28d55d9cd899d9cd126f3c4,0x3332def1ed2c6ceb1f7fd63e8df667a37d99e94b1f4a58fb88b1f61563eed4cf66719afdf68368f6736fbf99aa8cf0ef333f5b366eced1c106aa366da6efbf1b,0x11bc7c790378f8ca58e24ce389f7338df1dcce3da58e5b8f319838aaa28ece660eaa3a173837305568a3bdcf71bbed7b6fb6fa07d03ef1f1ac39b332d96e385,0x3eccf76bd99eac4f87c94e2aa8a3a52eca7551cf16cf85d943030eaa38f85d7ff7286066966da3c4db8f8d22458f1953163c7006f8f8f8ecf338ffe671bfbb,0x4e2aa8a3bd1a5d2bd3aa8e001a5df4aad147fb56e37700351a8d46a9996cb7b30f9332d96cb71e471ac0d5feb1f7fd63e8d99e94b1f4a58fb88b1f72163ebe1b,0x134a523946aa31f2fc07b94a472a8c36c9e26d30dc7feb148938f7e5b8e04df1f1f1d9e6186e58f92f1d57c755f1e24ce38a77338defdcce3da99c6b13e00177d,0x1cbffdffcacfe800df46fa01b5b5962650bec2e589e867afbecd1a2b3998283940614a85852abca37af7eccca1cde532ed29a53148e51a5bf29aa8cf1ee530d,0x19722500a52db281859616165581a8038e1dde5bdcc661c8de4d16cd6506ee0edc17b83379c51c29a340617390b98850e072af6fb5bed7bb5915e95b5928d4767,0x1a40148fe91f807fd50100bc4fe14fef1f6956809a8d40190376bd1bb5e9a8d5789fed578fbff9807fe600b600a5695e95680620100850389e977dce5ce500c8,0x3b578de3b5b578de3feb6ff5b525b525b5e30ab68585bc76b2369f8dffffc07b7cb74a93ffbbc616161616f1dadadada5b3d3b84f6b6ff3f00ff3f00b695552,0xdc57a55d67f712e85f616ec4f76bfeed58d9ccc3e7b47380c29d0b0a77b5bdb3fb32e87b774cf69347bffa50a6e15dc2de3ff78c2de34af1dadadadadadada,0x1c4f57a9d7de22c711630b0b489948a442cc3fce5d9a4dd6b39b387f76ac685ce42e62151c0ed5dffeed6d5deed6fb5eddeddeddeddeed6d5c0037d1be803d5b,0xe20df506624c58d2216910b48852ec2c2d2032176a910b0bb5488585c485f57a9fbdbf3b64773254dc59b813733206e44cc81b9131f6d94ddee64a5b2a00dcc,0x12a5b6500e3903796f40e44b91912ac0d437206e414d3eda8d95156e2bd945dc8b3b9fbff6577ff16eecf146d6d905d2eadb21cddb99b0c0c89b712efd5eaf50d,0x1f46fb4ada555176ffe9522bd1a5d286ffe601ff980067a34bbff5404006e40df695680806201c803896ab56f91b801a8d400e16fddaf400d46ace5cf9a5242bd,0x176b6546fb2ae59ee461bb8cd6d7670cd8537499ade6c320ddc17b66b81b6fb726ed9b67b90d9b72914705060659ca8bf655c74f654a1b8ab653dbb299a50d,0x2cdb9673147465b38a352be7148e759cd30e90b674c35c753674a3b8af673ddb399a7389b2a915176e938bba4711b6ce29357b6ab6d4ede4dd2b91a6ce2e3b9b,0x370cf2ee91a35d9ae3bbb76f7be38defb9673625c91b767c43334cca6ffd9acdb3999adb6efc2bba4cd6f768f076e0cded19c1dd9dbfdd9f6acfb4cdb39ae43,0xef99558d9836614181933229626199296ca9968798706a463835231466ab7fed4ef7ffd57ffbefffd20c338db5b59cc34d9036ce65b1bffff7d9cd72e467bff,0x3ff55d1241dd9eaba2640d28bb947fb5b1433958c2b1834b4b1cb7f321ef7d2b79913637977f7cd128989c0395633e31b7d8dca95bb5951289096f20e1cb540,0x25a2d1544dfce26fc4b79f5187139efe8856215633e321467a56ed6544a242e56c88728396a81bcaaaed0cb4326654498181fbf0cc4efc672d6fb46efa2361b,0x7700006eb7eed7ab6b55aad56abb4b04ab0e68071c8fbcb7b4a5df281c89723225581ab7db4b7d11b1dffd5744917767aae8836d1b92dada2158c8df71c6eab,0x39ccbbfd62340b30a9854c25d6dcc9537166e61aad3069803fc698ba65b2daed480b48dedff4af6940540b6bb014cb6bb641bd00c483220c4f6923813fdab7c8,0x2b602d680a3bfee2ae8eb6a7ffad196cecc0b9bcfb2712effbb1376b13ff9c125ee025ded92513b577fddb57435bad5ab371b82effcee3571ab8d5c4ffd9f3ff,0x93899c189013884e213b577fddb5742dd4f8ad4f8bab42c177fe771ab8d5c6ae25fcde732effba65556aa02e6fa6f390f7993899fa89355b358dc3605b5c36e,0x30654b3c838719cc39ccca89333df5b7e605cca0f9987395b7dfda1f3f55c3605b5c36e5b016b4057fffdc55d1deffffffeb467bffcc0b9ffe213fe4e25dea,0x11b226c6fa86fa86c28d3ec35abd95ff70d82883725b016b4055128855dfe56320cb37a37cd128989cefadbe9670499b8392ae81b59512890dec3dd95d9373b,0x1a442d22171217d5ea1b903721c9db59b6b77266e34dc6bbc82ee47abd591eaf57a8fb429f685853ed0a5d85b7910b0a7da14fb42fabd4fd6c6c97b1a5d2ebebb,0xe4646464395b6bb6d7ee56dca1b947791919190e86d96dcabb93f791919190e76dc3dca7b93b7eaf57abd5eaf57a9d7dfaa910b4885a442c2d221616910b4885])) (by decide +kernel))
  have e9:39 = n35d9.length:=by decide +kernel
  have f10:=S n35cfg (nx:=n35x9) q9 e9 rfl
  have q10:L n35T 10 n35d10:=(f10 n35d10 (U 512 56 [0x1feb33c0dd98373a3f06ed47e0dce037600d0a64429aa0a6547e14d4ea029970a69c1a280a0374590d969b423f1fe974196d7e901b9bcd6db560dcf85029a3,0x1fe507fb1cce4b27b4d6ebb303f]) (by decide +kernel))
  exact AF n35B q10 (by decide +kernel)

def raw:Nat:=374367466734893626
def wit:Circuit:=⟨[⟨.and,[2,1]⟩,⟨.and,[5,3]⟩,⟨.or,[7,6]⟩,⟨.or,[2,0]⟩,⟨.and,[4,1]⟩,⟨.and,[9,8]⟩,⟨.not,[11]⟩,⟨.or,[9,8]⟩,⟨.not,[10]⟩,⟨.or,[14,3]⟩,⟨.or,[13,10]⟩,⟨.and,[15,12]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal:PEqualNP.MetaComplexity.FanInTwo wit:=by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,CH legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t:Nat) (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t):13 ≤ t:=by
  by_contra! hlt
  exact BG (T:=raw) (Tp:=n35T) (V:=13) (p0:=1) (p1:=19) (p2:=27) (p3:=31)
    (by decide +kernel) (by decide +kernel) n35B n35L h hlt
end PEqualNP.Outside.V_meta_130919__k13

theorem PEqualNP.Outside.V_meta_130919__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (374367466734893626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (374367466734893626 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130919__k13.upper, PEqualNP.Outside.V_meta_130919__k13.lower⟩
