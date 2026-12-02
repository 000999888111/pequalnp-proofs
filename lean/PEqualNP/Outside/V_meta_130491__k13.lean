import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130491__k13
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
theorem allowed_four {u d} (h:allowed u d):d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3):=by
  rcases h with h | ⟨h,j⟩
  · omega
  · have:d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3:=by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h:allowed u d) (a b:Sig):bin d a b = bin (flipOp d) b a:=by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h:allowed u d):allowed u (flipOp d) ∧ flipOp (flipOp d) = d:=by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u:Bool) (target:Sig):Nat → Finset Sig → Prop
  | 0,S => S = {target} ∧ proper target
  | k + 1,S => ∃ (U:Finset Sig) (a b:Sig) (d:Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target:Sig} (hp:proper target):Live u target 0 {target}:=⟨rfl,hp⟩
theorem Live.binary {u} {target:Sig} {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
    (ha:proper a) (hb:proper b) (hab:a ≠ b)
    (hfresh:bin d a b ∉ insert a (insert b U)) (tail:Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target:Sig} {motive : ∀ (k:Nat) (S:Finset Sig),Live u target k S → Prop}
    (stop : ∀ (hp:proper target),motive 0 {target} (Live.stop hp))
    (binary : ∀ {k:Nat} {U:Finset Sig} {a b:Sig} {d:Nat} (hd:allowed u d)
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
private lemma live_proper {u target k S} (h:Live u target k S) : ∀ a ∈ S,proper a:=by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h:Live u target k S):S.card ≤ k + 1:=by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu:bin d a b ∉ U:=fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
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
theorem bit_ext {a b:Sig} (h : ∀ i,bit i a = bit i b):a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u:Bool) (a:Sig):Sig:=if u && bit 0 a then neg a else a
theorem nrm_false (a:Sig):nrm false a = a:=rfl
theorem nrm_bit (a:Sig):bit 0 (nrm true a) = false:=by
  cases h:bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a:Sig} (h:bit 0 a = false):nrm u a = a:=by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a:Sig):neg (neg a) = a:=by simp only [neg,BitVec.not_not]
theorem nrm_neg (a:Sig):nrm true (neg a) = nrm true a:=by
  cases h:bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem proper_neg {a:Sig} (h:proper (neg a)):proper a:=by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a:Sig} (h:proper (nrm u a)):proper a:=by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d:Bool) (a b:Sig):=if d then a ||| b else a &&& b
theorem bit_prime (i) (d:Bool) (a b:Sig):bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b):=by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem nrm_prime (d:Bool) (a b:Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b):=by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha:bit 0 a <;> cases hb:bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w:List Sig) (g:Gate):Sig :=
  let xs:=g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute:List Gate → List Sig → List Sig
  | [],w => w
  | g :: gs,w => execute gs (w ++ [gv w g])
def represented (w:List Sig) (v:Sig):Prop:=v ∈ w ∨ ¬proper v
def Repr (u:Bool) (w:List Sig) (v:Sig):Prop:=represented w (nrm u v)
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
private lemma operand_cases {w:List Sig} {a:Sig} (h:represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a:=by
  by_cases hz:a = zero
  · exact Or.inl hz
  by_cases ho:a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u:Bool) (w:List Sig) (z:Sig):Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d:Nat) (hd:allowed u d) (ha:represented w a) (hb:represented w b)
    (no:u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b):=by
  have rz:represented w zero:=Or.inr (fun h => h.1 rfl)
  have ro:represented w one:=Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩:=bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩:=bin_laws b
  by_cases he:a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham,hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm,hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d,a,b,hd,ham,hbm,hap,hbp,he,rfl⟩
theorem norm_ne_one (a:Sig):nrm true a ≠ one:=by
  intro h
  have:=nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d:Bool) (ha:Repr u w a) (hb:Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)):=by
  cases u
  · have e:prime d a b = bin (if d then 1 else 0) a b:=by cases d <;> rfl
    have h:=bin_rep (u:=false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩:=nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v:Sig} (h:v = zero ∨ v = one):Repr u w v:=by
  refine Or.inr fun hp => ?_
  have:=proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w:List Sig) (i:Nat):Repr u (w.map (nrm u)) (w.getD i zero):=by
  simp only [List.getD_eq_getElem?_getD]
  cases h:w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h:Repr true w a):Repr true w (neg a):=by
  unfold Repr
  rwa [nrm_neg]
def isNot (g:Gate):Bool:=match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u:Bool) (w:List Sig) (g:Gate)
    (h:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩:=h
  have prim (d:Bool):Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))):=by
    have unit (v:Sig):prime d v (if d then zero else one) = v:=by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false,Bool.false_eq_true,bit_prime,bit_one,Bool.and_true]; simp only [ite_true,bit_prime,bit_zero,Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl,h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl,h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv,List.map_nil,List.headD_nil,neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w:List Sig} {z:Sig} {k S c} (h:Live u target k S)
    (hz:represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w:=by
  by_cases hm:z ∈ S
  · by_cases hw:z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu:a ∈ w ∨ a = z:=List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp:=live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U:=S.erase (bin d a b)
        have ht:Live u target k (insert (bin d a b) U):=(Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w:=by
          intro v hv
          obtain ⟨hne,hm⟩:=Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf:bin d a b ∉ insert a (insert b U):=by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn:a ≠ z:=fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs:List Gate) (w:List Sig)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono:u = false → ∀ g ∈ gs,isNot g = false)
    (hp:proper target) (hout:target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u):=by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩:=ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep:=gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep':represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩:=pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn:isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w:List Sig) (j:Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero):=by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g:Gate) (w:List Sig)
    (hg:g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false):=by
  obtain ⟨o,l⟩:=g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hg
  simp only [gv,b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg,bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs:List Gate) (i) (w:List Sig)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l:List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)):=by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R:Type):=R → Bool
def inv {R} (a:Wire R):Wire R:=fun r => !(a r)
def combine {R} (isOr:Bool) (a b:Wire R):Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d:Nat) (a b:Wire R):Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a:Wire R):Prop := ∃ b:Bool,a = fun _ => b
noncomputable def cost {R} (a:Wire R):Nat:=by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs:List (Wire R)):Nat:=(xs.map cost).sum
def Available {R} (u:Bool) (pool:List (Wire R)) (v:Wire R):Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u:Bool) (pool xs:List (Wire R)) := ∀ a ∈ xs,Available u pool a
def Reach {R} (u:Bool) (roots:List (Wire R)):Nat → List (Wire R) → Prop
  | 0,b => b = roots
  | p + 1,c => ∃ (op:Bool) (bank:List (Wire R)) (a b:Wire R),Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots:List (Wire R)}:Reach u roots 0 roots:=rfl
theorem Reach.two {R u} {roots:List (Wire R)} {p bank a b} (op:Bool) (h:Reach u roots p bank)
    (ha:Available u bank a) (hb:Available u bank b):Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots:List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start:motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op:Bool) (h:Reach u roots p bank) (ha:Available u bank a)
      (hb:Available u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h:Reach u roots p bank):motive p bank h:=by
  induction p generalizing bank with
  | zero => obtain rfl:=h; exact start
  | succ p ih => obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩:=h; exact two op h ha hb (ih h)
def kept {α:Type} (save:Bool) (x : α) (xs:List α):=if save then x :: xs else xs
def Run {R} (u:Bool) (goal:Wire R):Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s + 1,zs => ∃ (op:Nat) (ka kb:Bool) (a b:Wire R) (rest:List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal:Wire R}:Run u goal 0 [goal]:=List.Perm.refl _
theorem Run.perm {R u} {goal:Wire R} {s:Nat} {xs zs:List (Wire R)} (p:xs.Perm zs)
    (h:Run u goal s xs):Run u goal s zs:=by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩:=h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal:Wire R} {s:Nat} {a b:Wire R} {rest:List (Wire R)} (op:Nat) (hd:allowed u op) (ka kb:Bool)
    (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))):Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal:Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop:motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p:List.Perm xs zs) (h:Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op:Nat) (hd:allowed u op) (ka kb:Bool) (h:Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h:Run u goal s ws):motive s ws h:=by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩:=h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a:Wire R) (xs):mass (a :: xs) = cost a + mass xs:=by simp only [mass,List.map_cons,List.sum_cons]
theorem mass_kept {R} (a:Wire R) (xs) (k:Bool):mass xs ≤ mass (kept k a xs):=by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a:Wire R} (h:Constant a):Constant (inv a):=by obtain ⟨v,rfl⟩:=h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a:Wire R):inv (inv a) = a:=by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a:Wire R):cost (inv a) = cost a:=by
  have:Constant (inv a) ↔ Constant a:=⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h:Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x => h (this.mp x),ite_false]
theorem avail_inv {R u} {bank:List (Wire R)} {a} (hu:u = true) (h:Available u bank a):Available u bank (inv a):=by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b:Wire R} (op) (h:Constant a) (g:Constant b):Constant (combine op a b):=by
  obtain ⟨v,rfl⟩:=h; obtain ⟨w,rfl⟩:=g; cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b:Wire R} {bank}
    (h:Constant a ∨ Constant b) (ha:Available u bank a) (hb:Available u bank b):Available u bank (combine op a b):=by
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
theorem available_cons {R u} {bank v} (w:Wire R) (h:Available u bank v):Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots:List (Wire R)) {p bank a b} (op) (hp:Reach u roots p bank)
    (ha:Available u bank a) (hb:Available u bank b) :
    ∃ q next,Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v,Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b):=by
  classical
  by_cases c:Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca:Constant a <;> by_cases cb:Constant b
    · simp only [cost,ca,cb,both_constant op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a:=fun h => c (Or.inl h)
    have cb : ¬Constant b:=fun h => c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h => available_cons _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem comb_prime {R u} {bank:List (Wire R)} {d a b} (hd:allowed u d) (ha:Available u bank a) (hb:Available u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b:=by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots:List (Wire R)) {p bank a b} (d) (hd:allowed u d) (hp:Reach u roots p bank)
    (ha:Available u bank a) (hb:Available u bank b) :
    ∃ q next,Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v,Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b):=by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩:=comb_prime hd ha hb
  rw [e,← cx,← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α:Type} {k:Bool} {x a : α} {xs} (h:x ∈ kept k a xs):x = a ∨ x ∈ xs:=by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal:Wire R} (nc : ¬Constant goal) {s ws}
    (h:Run u goal s ws) (roots:List (Wire R)) {p bank}
    (hp:Reach u roots p bank) (hs:supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s:=by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub:supply u bank _:=fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩:=ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩:=extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht:supply u T (comb op a b :: kept ka a (kept kb b rest)):=by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩:=ih hT ht
    have hlen:=mass_kept a (kept kb b rest) ka
    have hlen':=mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def observe (a:Sig):Wire Row:=fun r => bit r a
def table (f:Wire Row):Sig:=(BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f:Wire Row) (r:Row):bit r (table f) = f r:=by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem table_observe (v:Sig):table (observe v) = v:=by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f:Wire Row):observe (table f) = f:=by funext r; exact bit_table f r
theorem obs_neg (a:Sig):observe (neg a) = inv (observe a):=by funext r; exact bit_neg _ _
theorem obs_bin (d:Nat) (a b:Sig):observe (bin d a b) = comb d (observe a) (observe b):=by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β:Type} (f : α → β) (d:Bool) (a : α) (l:List α) :
    (kept d a l).map f = kept d (f a) (l.map f):=by cases d <;> rfl
theorem kept_nd {α:Type} (k:Bool) (a : α) (l:List α)
    (hn:l.Nodup) (ha:a ∉ l):(kept k a l).Nodup:=by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k:Bool) (a:Sig) (l:List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset:=by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b:Sig) (U:Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U:=by
  ext j
  by_cases aa:a ∈ U <;> by_cases bb:b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha:j = a then Or.inl ha else if hb:j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha:j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb:j = b then Or.inl hb else Or.inr ⟨hb,fun ha => aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩ => hj,fun hj => ⟨fun hb => bb (hb ▸ hj),fun ha => aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T:Sig} {k S} (h:Live u T k S) (v:List Sig)
    (hv:v.Nodup) (eqv:v.toFinset = S):Run u (observe T) k (v.map observe):=by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq:[T].Perm v:=by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest:=((U.erase a).erase b).toList
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let mid:=kept kb b rest
    let tail:=kept ka a mid
    have er:rest.toFinset = (U.erase a).erase b:=Finset.toList_toFinset _
    have ar:a ∉ rest:=fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br:b ∉ rest:=fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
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
      exact kept_insert_erase a b U
    have hf:bin d a b ∉ tail:=fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress:=ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm:(a :: b :: rest).Perm v:=by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha':j = a then Or.inl ha' else if hb':j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f:Wire Row):table (inv f) = neg (table f):=by
  rw [← table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d:Bool) (f g:Wire Row):table (combine d f g) = prime d (table f) (table g):=by
  apply bit_ext; intro r; rw [bit_table,bit_prime,bit_table,bit_table]; cases d <;> rfl
theorem available_rep {u} {bank:List (Wire Row)} {a} (h:Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a):=by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have:=table_inv a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots:List (Wire Row)} {p bank}
    (h:Reach u roots p bank) {T k S} (run:Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u):=by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep:=prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩:=pull_gate (c:=1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩:=ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a:Sig):Bool := !(bit 0 a)
theorem nrm_map {u} {w:List Sig} (h:w.all plainWord = true):w.map (nrm u) = w:=by
  have e:w.map (nrm u) = w.map id:=by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw:=List.all_eq_true.mp h a ha; simp only [plainWord,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem reach_live {u} {roots:List Sig} {p bank T} (hp:proper T) (nT:plainWord T = true) (nR:roots.all plainWord = true)
    (h:Reach u (roots.map observe) p bank) (hit:Available u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots:=by
  have hm:=available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem:=hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩:=reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e:(roots.map observe).map table = roots:=by simp only [List.map_map,Function.comp_def,table_observe,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h:Live u T k S) {r s:Row}
    (diff:bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a:=by
  induction h using Live.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq:bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h:Live u T k S) (roots:List Sig) (a:Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s:Row) (diff:bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v):a ∈ S:=by
  obtain ⟨v,hv,hd⟩:=live_row_difference h diff
  by_cases veq:v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h:Live u T k S) (none:u = false) {r s:Row}
    (pos:bit r T = true) (negRow:bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false:=by
  induction h using Live.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩:=ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h,_⟩ | ⟨h,_⟩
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
  ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u:Bool) (T:Sig) (cap:Nat) (S:Finset Sig):Prop := ∀ k,k ≤ cap → ¬Live u T k S
def Essential (T:Sig) (roots:List Sig) (a:Sig):Prop :=
  ∃ r s:Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp:proper T) (nT:plainWord T = true) (nR:roots.all plainWord = true)
    (essential : ∀ a ∈ roots,Essential T roots a)
    (noRun:Impossible u T L roots.toFinset):Lower u roots T (L + 1):=by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩:=reach_live hp nT nR h ha
  have he:roots.toFinset = S:=by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩:=essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v:Sig} (hv:proper v) : ¬Constant (observe v):=by
  rintro ⟨b,h⟩
  have hr:Repr false [] v:=by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a:Nat):Sig:=BitVec.ofNat 64 a
def full:Nat:=18446744073709551615
def tbF (w p:Nat):Bool:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p:Nat):tbF w p = w.testBit p:=by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r:Nat):Nat.beq (Nat.mod r 2) 1 = r.testBit 0:=by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m:Nat):Bool := !(Nat.beq (Nat.land w m) 0)
def xN:Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b:Nat):Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r:Row) (a:Nat):bit r (W a) = a.testBit r.val:=by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i:Nat):(Nat.land a b).testBit i = (a.testBit i && b.testBit i):=Nat.testBit_and ..
theorem tb_lor (a b i:Nat):(Nat.lor a b).testBit i = (a.testBit i || b.testBit i):=Nat.testBit_or ..
theorem tb_xor (a b i:Nat):(Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i):=Nat.testBit_xor ..
theorem nbeq {a b:Nat} (h:a ≠ b):Nat.beq a b = false:=by
  cases e:Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p:Nat):tbMask w (Nat.pow 2 p) = w.testBit p:=by
  unfold tbMask
  cases hw:w.testBit p
  · have hz:Nat.land w (Nat.pow 2 p) = 0:=Nat.eq_of_testBit_eq fun i => by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi:p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz:Nat.land w (Nat.pow 2 p) ≠ 0:=by
      intro hz
      have htb:=congrArg (fun z => z.testBit p) hz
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
theorem bin_four (u:Bool) (o:Nat) (h:(u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b:=by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h:o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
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
def rootsW (R:List Nat):List Sig:=R.map fun i => W (xN i)
def LowN (u:Bool) (R:List Nat) (T L:Nat):Prop:=Lower u (rootsW R) (W T) L
def baseOK (T:Nat) (R:List Nat) (E:List (Nat × Nat × Nat)):Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T:Nat) (R:List Nat):Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R,Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h:baseOK T R E = true):BaseP T R:=by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩:=h
  have ess : ∀ a ∈ rootsW R,Essential (W T) (rootsW R) a:=by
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
  · have:bit 0 (W T) = false:=(bit_W 0 T).trans h0; simp only [plainWord,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have:bit 0 (W (xN i)) = false:=(bit_W 0 _).trans (by have hp:=pr i hi; cases he:(xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord,this,Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩:=ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB:baseOK T R E = true) (h:Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1):=by
  have b:=baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB:baseOK T R E = true) (h:K + 2 ≤ R.length):LowN u R T (K + 1):=by
  apply lowOf hB
  intro k hk run
  have b:=baseOK_ok hB
  have:=live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1,rootsW,List.length_map] at this
  omega
theorem xN_tb : ∀ (i:Fin 6) (q:Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val:=by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws:List Sig) (a b:Sig) (d:Nat) (ka kb:Bool):List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l:List Sig} (h:l.Nodup) (a:Sig):(l.erase a).toFinset = l.toFinset.erase a:=by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem enum_step {u} {T:Sig} {cap:Nat} {ws:List Sig} (hn:ws.Nodup) (out:T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset:=by
  classical
  intro k hk h
  generalize he:ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am:a ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm:b ∈ ws:=List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh:bin d a b ∉ ws:=fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz:=live_proper tail _ (Finset.mem_insert_self _ _)
    let ka:=decide (a ∈ U)
    let kb:=decide (b ∈ U)
    let rest:=(ws.erase a).erase b
    have er:rest.toFinset = (ws.toFinset.erase a).erase b:=by
      rw [show rest = (ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,erase_fin hn a]
    have her:((insert a (insert b U)).erase a).erase b = (U.erase a).erase b:=by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke:(kept ka a (kept kb b rest)).toFinset = U:=by
      rw [kept_fin,kept_fin,er,he,her]
      exact kept_insert_erase a b U
    have rn:rest.Nodup:=(hn.erase _).erase _
    have ar:a ∉ rest:=fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br:b ∉ rest:=(hn.erase a).not_mem_erase
    have nk:=kept_nd kb b rest rn br
    have ax:a ∉ kept kb b rest:=by cases hkb:kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd:(childTwo ws a b d ka kb).Nodup:=by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq:(childTwo ws a b d ka kb).toFinset = insert (bin d a b) U:=by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc:=live_size tail
    have len:(childTwo ws a b d ka kb).length ≤ cap:=by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u:Bool) (o:Nat):Bool:=u || Nat.blt o 2
def bl (b:Bool):Nat:=bif b then 1 else 0
def kidW (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Sig:=W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z:Nat) (l:List Nat):Bool:=l.any fun x => Nat.beq x z
def kidRaw (rest:List Nat) (a b z:Nat) (ka kb:Bool):List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset:=by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem kidRaw_len (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length:=by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem mem_kidRaw {rest:List Nat} {a b z x:Nat} {ka kb:Bool} (hx:x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest:=by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest:List Nat} {a b z:Nat} {ka kb:Bool} (nk:(kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup:=by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1:((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length:=by
    rw [kidRaw_fin,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,kidRaw_len]
def nth:List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n + 1 => nth xs n
theorem nth_mem : ∀ {l:List α} {n:Nat} {x : α},nth l n = some x → x ∈ l
  | [],_,_,h => by cases h
  | _ :: _,0,_,h => by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h => List.mem_cons_of_mem _ (nth_mem h)
def asc:List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l:List Nat} (h:asc l = true):l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64:=by
  induction l with
  | nil => exact ⟨List.Pairwise.nil,fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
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
theorem asc_nodup {l:List Nat} (h:asc l = true):l.Nodup ∧ (l.map W).Nodup:=by
  obtain ⟨h1,h2⟩:=asc_ok h
  have nd:l.Nodup:=h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u:Bool) (T k:Nat) (Ws:List (List Nat)):Prop :=
  ∀ s ∈ Ws,Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1 ++ D2):=by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z:Nat} {s:List Nat} (hnot0:W z ≠ zero) (hnot1:W z ≠ one) (hfresh:W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false:=by
  cases h:Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩:=List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB:baseOK T R E = true) (hI:LevelN u T K W')
    (h:W'.contains (R.map xN) = true):LowN u R T (K + 1):=by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have:=hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def restrictRows {R S:Type} (rows:S → R) (a:Wire R):Wire S:=fun r => a (rows r)
theorem restrict_kept {R S:Type} (rows:S → R) (k:Bool) (a:Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)):=by cases k <;> rfl
theorem restrict_comb {R S:Type} (rows:S → R) (d) (a b:Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b):=by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)):=by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S:Type} {u} (rows:S → R) {goal s ws} (h:Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots:List (Wire S)} {p bank L}
    (hp:Reach u roots p bank) (hs:supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs,Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s:=by
  obtain ⟨q,bs,hq,ht,hle⟩:=contraction nc (restrict_run rows h) roots hp hs
  have hqle:=hl q bs hq ht
  omega
abbrev SliceD:=Nat × Nat × List Nat × Bool
def SliceProp (u:Bool) (R:List Nat) (T:Nat) (s:SliceD):Prop :=
  (∃ (f:Row → Row) (roots:List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def nodupB:List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l:List Nat} (h:nodupB l = true):l.Nodup:=by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB,Bool.and_eq_true,Bool.not_eq_true',List.contains_eq_mem,decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩
def rowOf:List Nat → Nat → Nat → Nat
  | [],w,_ => w
  | v :: vs,w,r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i:Nat) (b:Bool) :
    (if b = true then Nat.pow 2 v else 0:Nat).testBit i = (b && decide (i = v)):=by
  cases b
  · simp only [Bool.false_eq_true,↓reduceIte,Nat.zero_testBit,Bool.false_and]
  · simp only [↓reduceIte,Bool.true_and,show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h:i = v
    · subst h; rw [Nat.testBit_two_pow_self,decide_eq_true rfl]
    · rw [Nat.testBit_two_pow,decide_eq_false (Ne.symm h),decide_eq_false h]
theorem rowOf_lt (vs:List Nat) (w r:Nat) (hw:w < 64) (hv : ∀ v ∈ vs,v < 6) :
    rowOf vs w r < 64:=by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6:v < 6:=hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs:List Nat) (w r i:Nat) (hi:i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i:=by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne:i ≠ v:=fun h => hi (h ▸ List.mem_cons_self ..)
    have hni:i ∉ vs:=fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf,ih _ _ hni,tb_lor,tb_bit_add,decide_eq_false hne,Bool.and_false,Bool.or_false]
theorem rowOf_tb_get (vs:List Nat) (w r j:Nat) (hj:j < vs.length) (nd:vs.Nodup)
    (hw : ∀ v ∈ vs,w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j:=by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not,nd_vs⟩:=List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf,List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not,tb_lor,tb_bit_add,hw v (List.mem_cons_self ..),mod2_eq_tb,decide_eq_true rfl,Bool.and_true,Bool.false_or]
    | succ j =>
      simp only [rowOf,List.getElem_cons_succ]
      have hj':j < vs.length:=by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs,(Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false:=by
        intro x hx
        have hxv:x ≠ v:=fun h => hv_not (h ▸ hx)
        rw [tb_lor,tb_bit_add,hw x (List.mem_cons_of_mem v hx),decide_eq_false hxv,Bool.and_false,Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw',← Nat.pow_one 2,← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
def sliceChk (u:Bool) (R:List Nat) (T:Nat) (R':List Nat) (G d:Nat) (vs:List Nat) (w:Nat) (flip:Bool):Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q:=rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB:baseOK T R E = true) (hB':baseOK G R' E' = true)
    (hL:LowN u R' G L) (h:sliceChk u R T R' G d vs w flip = true):SliceProp u R T (d,L,vs,flip):=by
  have b':=baseOK_ok hB'
  simp only [sliceChk,tbF_eq,Bool.and_eq_true,List.all_eq_true,List.mem_range,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',Nat.blt_eq,List.contains_eq_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu,hw64⟩,hR6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
  have hv6 : ∀ v ∈ vs,v < 6:=fun v hv' => hR6 v (hvs v hv').1
  have nd_vs:vs.Nodup:=nodupB_ok hnd
  let f:Row → Row:=fun r => ⟨rowOf vs w r.val,rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r:Row) (a:Nat):bit (f r) (W a) = a.testBit (f r).val:=bit_W _ _
  have hdom : ∀ r,bit (f r) (W d) = true:=fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R,Available u ((rootsW R').map observe) (restrictRows f (observe a)):=by
    intro a ha
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ha
    have hi6:i < 6:=hR6 i hi
    by_cases hiv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=List.mem_iff_getElem.mp hiv
      obtain ⟨hj6,hjR'⟩:=hR' j hj
      have e:restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)):=by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe,bit_W,xN_tb ⟨vs[j],hi6⟩ (f r),xN_tb ⟨j,hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e:restrictRows f (observe (W (xN i))) = fun _ => w.testBit i:=by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe,xN_tb ⟨i,hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i,e⟩)
  refine ⟨⟨f,rootsW R',hdom,hav,?_,?_⟩,fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs:restrictRows f (observe (W T)) = observe (W G):=by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe,bit_W]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu:u = true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs:restrictRows f (observe (W T)) = inv (observe (W G)):=by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe,bit_W]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs:restrictRows f (observe (W T)) = observe (W G):=by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe,bit_W]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu:u = true:=hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs:restrictRows f (observe (W T)) = inv (observe (W G)):=by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe,bit_W]
        have hq:=(hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq,Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha':=avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u:Bool) (d:Nat) (P:List Nat) (v:Nat):Bool :=
  let m:=Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v:Nat):Nat :=
  let m:=Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d:Nat):List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u:Bool) (P:List Nat):List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d:Nat) (vs:List Nat):List Nat:=vs.map fun v => Nat.land (xN v) d
abbrev RF (f:Row → Row) (v:Nat):Wire Row:=restrictRows f (observe (W v))
def PS (u:Bool) (f:Row → Row) (bank:List (Wire Row)) (P:List Nat):Prop := ∀ v ∈ P,Available u bank (RF f v)
theorem rf_apply (f:Row → Row) (v:Nat) (r:Row):RF f v r = v.testBit (f r).val:=bit_W _ _
theorem rf_land {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):RF f (Nat.land v d) = RF f v:=by
  funext r; have h:=dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have:(Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val):=Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f:Row → Row}:RF f 0 = fun _ => false:=by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true):RF f d = fun _ => true:=by funext r; exact dom r
theorem rf_xor {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (m:Nat):RF f (Nat.xor d m) = inv (RF f m):=by
  funext r; have h:=dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have:(Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)):=Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (v:Nat):cn d v ≤ cost (RF f v):=by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c:Constant (RF f v):=by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P v} (hP:PS u f bank P)
    (h:av u d P v = true):Available u bank (RF f v):=by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e:=hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e':=avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f:Row → Row} {roots bank p P} (o a b:Nat) (ho:opOK u o = true) (hr:Reach u roots p bank) (hP:PS u f bank P)
    (ha:Available u bank (RF f a)) (hb:Available u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v,Available u bank v → Available u next v:=by
  obtain ⟨e,he,heq⟩:=bin_four u o ho
  have hn:RF f (nb o a b) = comb e (RF f a) (RF f b):=by unfold RF; rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=comb_prime (d:=e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f:Row → Row} {bank P} (hP:PS u f bank P) (i:Nat):Available u bank (RF f (P.getD i 0)):=by
  rw [List.getD_eq_getElem?_getD]
  cases h:P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f:Row → Row} {roots} (cs:List (Nat × Nat × Nat)) {bank p P} (hr:Reach u roots p bank)
    (hP:PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs):=by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P):=by
      cases ho:opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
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
def avD (u:Bool) (d:Nat) (P:List Nat) (m:Nat):Bool :=
  let dm:=Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u:Bool) (d:Nat) (P:List Nat):List Nat → Nat → Option Nat
  | [],acc => some acc
  | v :: vs,acc =>
    let m:=Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d:Nat) (ka:Bool) (a:Nat):Nat:=bif ka then cn d a else 0
def cutEval (u:Bool) (k:Nat) (rest:List Nat) (a b z:Nat) (ka kb:Bool) (c:CutV):Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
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
theorem avD_ok {u} {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) {v}
    (h:(Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av,avD] using h)
theorem cutRest_ok {u} {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP:PS u f bank P) :
    ∀ (l:List Nat) (acc s0:Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h => by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h => by
    unfold cutRest at h; dsimp only at h
    cases hc:Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha:avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h; cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩:=cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩:=cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (l:List Nat) :
    sumc d l ≤ mass (l.map (RF f)):=by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons,mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f:Row → Row} {d:Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka:Bool) (a:Nat) (l:List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l):=by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f:Row → Row) (rest:List Nat) (a b z:Nat) (ka kb:Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))):=by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u:Bool) (_R:List Nat) (T:Nat) (c:CutV):Prop :=
  ∃ (f:Row → Row) (roots:List Sig) (bank:List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc:CutP u R T c) (ho:opOK u o = true)
    (nd:(kidW rest a b (nb o a b) ka kb).Nodup)
    (h:cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset:=by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩:=hc
  unfold cutEval at h
  cases hr0:cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩:=cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma:=Nat.land a c.1
    set ca:=Nat.beq ma 0 || Nat.beq ma c.1
    set mb:=Nat.land b c.1
    set cb:=Nat.beq mb 0 || Nat.beq mb c.1
    set mz:=Nat.land (nb o a b) c.1
    set cz:=Nat.beq mz 0 || Nat.beq mz c.1
    have hka:ka = true → (ca || avD u c.1 c.2.2.2 ma) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx:(ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb:kb = true → (cb || avD u c.1 c.2.2.2 mb) = true:=by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx:(cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum:s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b):=by
      have e1:(bif cz then 1 else 0) = cn c.1 (nb o a b):=rfl
      have e2:(bif ka && ca then 1 else 0) = keepC c.1 ka a:=by cases ka <;> rfl
      have e3:(bif kb && cb then 1 else 0) = keepC c.1 kb b:=by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v,Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)):=by
      cases hz:cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩:=h
        obtain ⟨next,n1,n2,n3,n4⟩:=pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h => h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩:=key
    intro k' hk run
    have supp:supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)):=by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),Available u bank' v:=by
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
    have bound:=projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,mass_cons] at bound
    have m1:=mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2:=mass_keep dom kb b (rest.map (RF f))
    have m3:=sumc_ok dom rest
    have m4:=cn_ok dom (nb o a b)
    omega
def mkCut (u:Bool) (Z:List SliceD) (c:Nat × List (Nat × Nat × Nat)):CutV :=
  let s:=Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:List SliceD} {C:List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,SliceProp u R T s)
    (hC:C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c:=by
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
  obtain ⟨bank,b1,b2⟩:=mkPool_ok q.2 (Reach.start (u:=u) (roots:=roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def rename (f:Row → Row) (a:Sig):=table fun r => bit (f r) a
theorem bit_rename (f:Row → Row) (a:Sig) (r:Row):bit r (rename f a) = bit (f r) a:=bit_table _ _
theorem rename_bin (f:Row → Row) (d:Nat) (a b:Sig):rename f (bin d a b) = bin d (rename f a) (rename f b):=by
  apply bit_ext; intro r; simp only [bit_rename,bit_bin]
theorem rename_inj (f:Row → Row) (onto:Function.Surjective f):Function.Injective (rename f):=by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩:=onto ⟨j,hj⟩
  have he:=congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f:Row → Row):rename f zero = zero ∧ rename f one = one:=by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h:Live u T k S) (f:Row → Row) (onto:Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)):=by
  have inj:=rename_inj f onto
  obtain ⟨fz,fo⟩:=rename_constants f
  have pp (v) (p:proper v):proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh:rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f):=by
      intro hm; obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM:Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM:Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM:Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM:Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v:Nat):Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i:Nat) (r:Row):Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i:Nat) (r:Row):Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i:Fin 5) (r:Row),swapFacts i.val r ∧ sig i.val (sig i.val r) = r:=by
  unfold swapFacts; decide +kernel
theorem swap_ok (i:Nat) (hi:i < 5) (v:Nat):W (swapN i v) = rename (sig i) (W v):=by
  apply bit_ext; intro r; rw [bit_W,bit_rename,bit_W]
  have e:(swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))):=by
    have s1:((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)):=by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2:((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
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
def permN (l:List Nat) (v:Nat):Nat:=l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l:List Nat) (_hl : ∀ i ∈ l,i < 5) {a b:Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h => h
  | i :: l,hl,a,b,h => by
    have hi:i < 5:=hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5:=fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e:W (swapN i a) = W (swapN i b):=permN_inj l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e':=congrArg (bit (sig i r)) e
    rw [bit_rename,bit_rename,(swap_facts ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T:Nat) (l:List Nat):Bool:=l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l:List Nat) (hT:symOK T l = true) (s:List Nat)
    (h:Impossible u (W T) k ((s.map (permN l)).map W).toFinset):Impossible u (W T) k (s.map W).toFinset:=by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l:List Nat) (hl : ∀ i ∈ l,i < 5) (T:Nat) (s:List Nat)
      (h:Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset:=by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi:i < 5:=hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5:=fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs':Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset:=by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1:(s.map (swapN i)).map (permN l) = s.map (permN (i :: l)):=by rw [List.map_map]; rfl
        have e2:permN l (swapN i T) = permN (i :: l) T:=rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto:Function.Surjective (sig i):=fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
      have r2:=live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e:((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)):=by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S:Finset Sig) (T:Sig) (owns:Sig → Row → Row → Prop):Prop :=
  (∀ p n,bit p T = true → bit n T = false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n,owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S:Finset Sig) (T:Sig):={o:Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H:KWRooms S T):Sig → Row → Row → Prop:=H.1
theorem KWRooms.total {S T} (H:KWRooms S T) : ∀ p n,bit p T = true → bit n T = false → ∃ v,H.owns v p n:=H.2.1
theorem KWRooms.valid {S T} (H:KWRooms S T) {v p n}:H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false:=H.2.2.1 v p n
theorem KWRooms.unique {S T} (H:KWRooms S T) {v w p n}:H.owns v p n → H.owns w p n → v = w:=H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H:KWRooms S T) {v p n p' n'}:H.owns v p n → H.owns v p' n' → H.owns v p n':=H.2.2.2.2 v p n p' n'
theorem kwLeaf (T:Sig):Nonempty (KWRooms {T} T):=by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn; exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩; exact ⟨Finset.mem_singleton_self _,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩; exact ⟨rfl,hp,hn⟩
theorem kwFork {T:Sig} {U:Finset Sig} {a b:Sig} {d:Nat} (d01:d = 0 ∨ d = 1) (_hab:a ≠ b) (ha:a ∉ U) (hb:b ∉ U)
    (hz:bin d a b ∉ U) (H:KWRooms (insert (bin d a b) U) T):Nonempty (KWRooms (insert a (insert b U)) T):=by
  classical
  let z:=bin d a b
  let own:Sig → Row → Row → Prop:=fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n:Row),(if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U:=by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩:=H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩:=H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true,Bool.and_eq_true] at hp hn ⊢
        cases hna:bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hp.1,hna⟩
        · rw [hna] at hn; simp only [Bool.true_and,Bool.true_eq_false,ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa:bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true,ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.elim False.elim id,hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hpa,hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,rfl⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU,hv⟩ | ⟨hv,e1⟩ <;> rcases h2 with ⟨wU,hw⟩ | ⟨hw,e2⟩
    · exact Or.inl ⟨vU,H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw,?_⟩
      by_cases h:d = 0
      · simp only [h,ite_true] at e2 ⊢; exact e2
      · simp only [h,ite_false] at e1 ⊢; exact e1
theorem kwTight {T:Sig} {k:Nat} {S:Finset Sig} (run:Live false T k S) (tight:S.card = k + 1) :
    Nonempty (KWRooms S T):=by
  induction k generalizing S with
  | zero => obtain ⟨rfl,_⟩:=run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩:=run
    have fresh:bin d a b ∉ U:=fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li:=live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1:=Finset.card_insert_le a (insert b U)
    have le2:=Finset.card_insert_le b U
    have ha:a ∉ U:=by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h:a ∈ insert b U)] at tight; omega
    have hb:b ∉ U:=by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq:(insert (bin d a b) U).card = k + 1:=by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩:=ih tail eq
    have d01:d = 0 ∨ d = 1:=by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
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
def kwScan (m1 e1 m2 e2:Nat):Nat → List Nat → Bool × Nat
  | a,[] => (true,a)
  | a,w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false,0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T:Nat) (q:KwD):Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l:List Nat) (q:KwM):Bool :=
  let r1:=kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2:=kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l:List Nat} {T p n a:Nat} (H:KWRooms ((l.map W).toFinset) (W T))
    (h:only l p n a = true) (tp:T.testBit p = true) (tn:T.testBit n = false) :
    ∃ (hp:p < 64) (hn:n < 64),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩:=by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩:=h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩:=H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩:=H.valid hv
  obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p:Nat):(Nat.pow 2 p).testBit p = true:=by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i:Nat} (h:i ≠ p):(Nat.pow 2 p).testBit i = false:=by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not,Ne.symm h,not_false_eq_true]
theorem shl1_ne_zero (p:Nat):Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q:Nat} (hpq:p ≠ q) (w:Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)):=by
  cases hwp:w.testBit p <;> cases hwq:w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and,Bool.not_false]
    have heq:Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p:=by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land,tb_lor]
      by_cases hip:i = p
      · subst hip; rw [hwp,shl1_tb_self]; rfl
      · by_cases hiq:i = q
        · subst hiq; rw [hwq,shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip,shl1_tb_ne hiq,Bool.or_false,Bool.and_false]
    rw [heq,Nat.beq_refl]
  · simp only [Bool.true_and,Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e:=congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,tb_lor,hwq,shl1_tb_self,Bool.or_true,Bool.true_and,shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2:Nat} (he1:e1 ≠ 0) (he2:e2 ≠ 0) :
    ∀ (ws:List Nat) (a:Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws,(Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws):=by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl,fun _ hw => False.elim (by cases hw),Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc:(Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h ⊢
      have hc':Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false:=Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1,ih2,ih3⟩:=ih a h
      refine ⟨ih1,fun x hx hcx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc,↓reduceIte] at h ⊢
      have hw0:w ≠ 0:=by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e:=Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e:=Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0:Nat.beq a 0
      · simp only [ha0,Bool.false_eq_true,↓reduceIte] at h ⊢
        cases haw:Nat.beq a w
        · simp only [haw,Bool.false_eq_true,↓reduceIte] at h
        · simp only [haw,↓reduceIte] at h ⊢
          have eaw:a = w:=Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1,ih2,ih3⟩:=ih a h
          refine ⟨ih1,fun x hx hcx => ?_,?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0,Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0,↓reduceIte] at h ⊢
        have ea0:a = 0:=Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1,ih2,_⟩:=ih w h
        have hrw:(kwScan m1 e1 m2 e2 w ws).2 = w:=ih1 hw0
        refine ⟨fun ha => absurd ea0 ha,fun x hx hcx => ?_,Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a:Nat} (hp:p < 64) (hn:n < 64) (hpn:p ≠ n) (l:List Nat)
    (h : ∀ w ∈ l,Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true:=by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨hp,hn⟩,fun w hw => ?_⟩
  cases hwp:w.testBit p
  · left; left; rfl
  · cases hwn:w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn,hwp,hwn]; rfl),Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k:Nat} {l:List Nat} (nd:(l.map W).Nodup) (size:l.length = k + 1) (lt : ∀ x ∈ l,x < 2 ^ 64) (q:KwD)
    (hT:kwOK T q = true) (h:kwFast l (mkKwM q) = true):Impossible false (W T) k (l.map W).toFinset:=by
  intro k' hk run
  have lb:=live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩:=kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,tbF_eq,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,hq1⟩,hp1⟩,hq2⟩,hp2⟩,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩:=hT
  have ne_T : ∀ x y,T.testBit x = true → T.testBit y = false → x ≠ y:=fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1:q.1 ≠ q.2.2.1:=ne_T _ _ t1 t5
  have p1n:q.2.2.2.1 ≠ q.2.1:=ne_T _ _ t2 t4
  have pq2:q.1 ≠ q.2.2.2.2.1:=ne_T _ _ t1 t6
  have p2n:q.2.2.2.2.2 ≠ q.2.1:=ne_T _ _ t3 t4
  have pn:q.1 ≠ q.2.1:=ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1,hrest⟩:=h
  obtain ⟨_,cov1,mem1_r⟩:=kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1:=only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2:=only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_,_,o1⟩:=only_own H ho1 t1 t5
  obtain ⟨_,_,o2⟩:=only_own H ho2 t2 t4
  have own:=H.rect o1 o2
  have r1_lt:(kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64:=by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc:(Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true'] at hrest
    obtain ⟨hr2,hneq⟩:=hrest
    obtain ⟨_,cov2,mem2_r⟩:=kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3:=only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4:=only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_,_,o3⟩:=only_own H ho3 t1 t6
    obtain ⟨_,_,o4⟩:=only_own H ho4 t3 t4
    have ee:=H.unique own (H.rect o3 o4)
    have r2_lt:(kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64:=by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have:=W_inj r1_lt r2_lt ee
    rw [this,Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc,Bool.cond_true,Bool.not_eq_true',bitPair_eq pn] at hrest
    have v:=(H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at hrest
    exact Bool.noConfusion hrest
def ofL:List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y:Nat) (h:x &&& y = 0):x + y = x ^^^ y:=by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx:x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0:x.testBit 0 = false ∨ y.testBit 0 = false:=by
        have hb:=congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv:(x &&& y) / 2 = (x / 2) &&& (y / 2):=by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih':=ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv:(x ^^^ y) / 2 = x / 2 ^^^ y / 2:=by
        apply Nat.eq_of_testBit_eq; intro i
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
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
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
theorem and_sub_eq_xor (a b:Nat):b - (a &&& b) = (a &&& b) ^^^ b:=by
  have h0:(a &&& b) &&& ((a &&& b) ^^^ b) = 0:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1:(a &&& b) ^^^ ((a &&& b) ^^^ b) = b:=by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd:=disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K:Nat} (ha:a < 2 ^ K):Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i:Nat):(Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)):=by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he:=and_sub_eq_xor b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v:Nat}:Nat.sub (2 ^ K - 1) v < 2 ^ K:=by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos:0 < 2 ^ K:=Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v:Nat} (hv:v < 2 ^ K):Nat.land (2 ^ K - 1) v = v:=by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi:i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0:v.testBit i = false:=Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem sub_allM_tb {K v:Nat} (hv:v < 2 ^ K) {i:Nat} (hi:i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i):=by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m:Nat} (hm:m < 2 ^ K) (hne:Nat.beq m (2 ^ K - 1) = false) :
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
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_ => by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx => by
    have ih:=mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1:x * mkRep N m + 1 ≤ 2 ^ (m * N):=ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N:=Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N:=Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N:=by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N:=Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N):=Nat.mul_comm _ _
theorem mul_mkRep_tb (N:Nat) : ∀ (m x:Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_ => by omega
  | m + 1,x,hx,i,j,hi,hj => by
    have e:Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x:=by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N):=by
        have h1:N ≤ Nat.succ i' * N:=Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N:Nat) (w:Nat):List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w:Nat) : ∀ P:List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps => by
    have ih:=packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w:Nat) : ∀ (P:List Nat) i j (hi:i < P.length) (_hj:j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_ => by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj => by
    simp only [List.map_cons,packU,tb_lor,tbMask_pow2]
    have hblk:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N:=by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2:(Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false:=by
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
      have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false:=by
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
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w:Nat) : ∀ Q:List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs => by
    have ih:=packVraw_lt w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1:(bif w.testBit q then 1 else 0) < 2 ^ 1:=by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w:Nat) : ∀ (Q:List Nat) j (hj:j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj => by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj => by
    simp only [List.map_cons,packVraw,tb_lor,tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2:(Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false:=by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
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
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k:Nat} {uB:Bool} {P Q l:List Nat} {mask:Nat}
    (hP:P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ:Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt:mask < 2 ^ (P.length * Q.length))
    (hne:Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset:=by
  obtain ⟨idx,hidx,htb⟩:=exists_false_tb_of_lt_ne_all hlt hne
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
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩:=mono_row_difference run rfl (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx:=hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩:=live_row_difference run (r:=⟨P[i],hpi.1⟩) (s:=⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
def grp16:Nat → List α → List α → List (List α)
  | _,acc,[] => bif acc.isEmpty then [] else [acc.reverse]
  | 0,acc,x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1,acc,x :: xs => grp16 n (x :: acc) xs
def toC16 (l:List α):List (List α):=grp16 16 [] l
theorem grp16_mem {l:List α} : ∀ {k:Nat} {acc:List α} {b:List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l:=by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he:acc.isEmpty
    · rw [he,Bool.cond_false,List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he,Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b:List α} {x : α} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs:List (List α)) (i:Nat):Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l:List α} {i:Nat} {x : α} (h:get16 (toC16 l) i = some x):x ∈ l:=by
  unfold get16 at h
  cases hb:nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs:=List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t:Tabs):List CutV:=t.1
def Tabs.kws (t:Tabs):List KwD:=t.2.1
def Tabs.perms (t:Tabs):List (List Nat):=t.2.2.1
def Tabs.mts (t:Tabs):List Nat:=t.2.2.2.1
def Tabs.xts (t:Tabs):List Nat:=t.2.2.2.2
def hintOK (u:Bool) (k n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (rest:List Nat) (a b z:Nat) (ka kb:Bool) (i:Nat):Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d:=Nat.sub i n1
    match nth perms (Nat.div d nl),get16 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd:=kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _,_ => false
def suffOr:List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_,_,_,kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (prefWs bsWs:List Nat) (a b z:Nat) (ka kb:Bool) (m:Nat) (hs:List Nat):Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (a b z kaM kbM kRest kz:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  let m0:=Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM b ub vb kbM kRest:Nat) (prefWs bsWs hs:List Nat):Option (List Nat) :=
  bif u then
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1:=Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2:=Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3:=Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0:=Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1:=Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (a ua va kaM:Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs => some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter:=match sfs with | x :: _ => x | [] => 0
    let kRest:=Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs => some hs
def goAK (u:Bool) (allM k rlen n0 n1 nl:Nat) (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s:List Nat) (prefWs:List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs => some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs => some hs
def mkWI (u:Bool) (blkM pow2N repM allM:Nat) (PM QM:List Nat) (w:Nat):Nat × Nat × Nat × Nat :=
  let uw:=packU blkM pow2N w PM
  let vw:=Nat.mul (packVraw w QM) repM
  let vw':=bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u:Bool) (T:Nat) (k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:List (List CutV)) (kwms:List (List KwM))
    (perms:List (List Nat)) (nx:List (List (List Nat)))
    (s hs:List Nat):Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo:=s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u:Bool) (T k n0 n1 nl blkM pow2N repM allM:Nat) (PM QM:List Nat)
    (cuts:List (List CutV)) (kwms:List (List KwM)) (perms:List (List Nat)) (nx:List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [],_ => true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u:Bool) (R:List Nat) (T:Nat) (t:Tabs):Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T:Nat) (t:Tabs):Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h:tabsRestOK T t = true):TabsP u R T t:=by
  simp only [tabsRestOK,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht:TabsP u R T t)
    (hn : ∀ s ∈ next,Impossible u (W T) k (s.map W).toFinset)
    (ho4:opOK u o = true) (nk:(kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset:=by
  unfold hintOK at hi
  dsimp only at hi
  cases h1:Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2:Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1:nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1:get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1,hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩:=hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true:=by
            cases hel:l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0:l = []:=by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym:=List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l,j < 5:=by
            simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub:(((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset:=by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩:=hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩:=hy
            have hm:=hall x hx
            obtain ⟨y,hy,he⟩:=List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp:(((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup:=by
            have hgen : ∀ kr:List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup:=by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons,List.nodup_cons,List.mem_map] at hd ⊢
                refine ⟨?_,ih hd.2⟩
                rintro ⟨_,⟨y,hy,rfl⟩,he⟩
                exact hd.1 ⟨y,hy,permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard:(s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card:=by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle:=List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu:(!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu,ite_true] at hi
        cases hg:get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q,hq,rfl⟩:=List.mem_map.mp (get16_mem hg)
          have hqok:kwOK T q = true:=List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩:=hkwu
          have hlen':(kidRaw rest a b (nb o a b) ja jb).length = k + 1:=by
            rw [kidRaw_len]
            have e:=Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg:get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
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
theorem kmCov_zero (u:Bool) (P Q:List Nat):KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1:KMaskCov u P Q m1 l1) (h2:KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2):=by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx:WInv u P Q x):KMaskCov u P Q x.2.2.2 [x.1]:=by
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
    let vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'):=by
  set M:=P.length; set N:=Q.length
  set uw:=packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw:=Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw':=bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw:uw < 2 ^ (M * N):=packU_lt N w P
  have hvw:vw < 2 ^ (M * N):=mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall:Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1:=rfl
  have hvw':vw' < 2 ^ (M * N):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,hall]; exact sub_allM_lt
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw:(bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N):=by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu:=packU_tb N w P i j hi hj
  have etv:vw.testBit (i * N + j) = w.testBit Q[j]:=by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj,packVraw_tb w Q j hj]
  have hlt_idx:i * N + j < M * N:=by
    calc i * N + j < i * N + N:=Nat.add_lt_add_left hj _
      _ = (i + 1) * N:=by rw [Nat.succ_mul]
      _ ≤ M * N:=Nat.mul_le_mul_right N hi
  have etv':vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])):=by
    cases hu:u
    · simp only [vw',hu,Bool.cond_false,Bool.false_eq_true,↓reduceIte]
      rw [hall,sub_allM_tb hvw hlt_idx,etv]
    · simp only [vw',hu,Bool.cond_true,↓reduceIte]; exact etv
  refine ⟨etu,etv',?_⟩
  cases u
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_false,tb_land,etu,etv']
    simp only [Bool.false_eq_true,↓reduceIte]
  · dsimp only [M,N,vw'] at etu etv' ⊢
    rw [Bool.cond_true,tb_xor,etu,etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u:Bool) (P Q:List Nat) : ∀ (ws:List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_ => kmCov_zero u P Q
  | x :: xs,hxs => by
    have ih:=suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx:=kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs:suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz:Nat.lor x.2.2.2 0 = x.2.2.2:=Nat.eq_of_testBit_eq fun i => by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u:Bool} {P Q:List Nat} {z kz:Nat}
    (hk_lt:kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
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
    (hz_bit : ∀ i j (_hi:i < P.length) (_hj:j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z]:=by
  set K:=P.length * Q.length
  have hk_lt:(bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K:=by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩:=hz_bit i j hi hj
  have hlt_idx:i * Q.length + j < K:=by
    calc i * Q.length + j < i * Q.length + Q.length:=Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length:=by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length:=Nat.mul_le_mul_right Q.length hi
  cases hu:u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,sub_allM_tb hv_lt hlt_idx,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1:w.testBit P[i] <;> cases h2:w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem kidW_append_fin (rest:List Nat) (a b z:Nat) (ja jb:Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset:=by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {m:Nat} {prefWs bsWs hs hs':List Nat} {extra:List Nat}
    (ht:TabsP u R T0 t) (hn : ∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ho4:opOK u o = true) (nk:(kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq:s.length - 2 = (prefWs ++ bsWs).length) (hfit:(prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc:KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin:(((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr:chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  unfold chkBr at hbr
  cases hc:Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi:hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u:Bool} {R:List Nat} {T0:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a b o:Nat} {ja jb:Bool}
    {kaM kbM kRest kz:Nat} {prefWs bsWs hs hs':List Nat}
    (ht:TabsP u R T0 t) (hn : ∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm:(a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit:(prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt:a < 2 ^ 64) (hb_lt:b < 2 ^ 64)
    (hfresh:W (nb o a b) ∉ s.map W)
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka:KMaskCov u t.mts t.xts kaM [a]) (hkb:KMaskCov u t.mts t.xts kbM [b])
    (hkz:KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk:chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have _:=R
  set z:=nb o a b
  have opk:opOK u o = true:=by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp:((a :: b :: (prefWs ++ bsWs)).map W).Nodup:=(hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk:(kidW (prefWs ++ bsWs) a b z ja jb).Nodup:=by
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
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64:=by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la:Nat.land a b < 2 ^ 64:=Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq:s.length - 2 = (prefWs ++ bsWs).length:=by
    have hp:=hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM:=2 ^ (t.mts.length * t.xts.length) - 1
  set n0:=t.cuts.length
  set n1:=t.cuts.length + t.kws.length
  set nl:=next.length
  set cuts:=toC16 t.cuts
  set kwms:=toC16 (t.kws.map mkKwM)
  set nx:=toC16 next
  set m0:=Nat.lor kRest kz
  cases h1:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3:chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h:=kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h:=kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h:=kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u:Bool} {R:List Nat} {T:Nat} {t:Tabs} {k:Nat}
    {next:List (List Nat)} {s:List Nat} {a ua va kaM b ub vb kbM kRest o:Nat} {ja jb:Bool}
    {prefWs bsWs hs hs_out:List Nat}
    (ht:TabsP u R T t) (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (ndW:(s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4:allowed u o)
    (hperm:(a :: b :: (prefWs ++ bsWs)).Perm s) (hfit:(prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha:WInv u t.mts t.xts (a,ua,va,kaM)) (hb:WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR:KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh:W (nb o a b) ∉ s.map W) (hnot0:W (nb o a b) ≠ zero) (hnot1:W (nb o a b) ≠ one)
    (hpk:pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset:=by
  have chk1:=fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz:=kz) hkz (hs:=hs1) (hs':=hs2) hchk
  have ha_u:=fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v:=fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u:=fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v:=fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01:o = 0 ∨ o = 1:=by omega
        rcases ho01 with rfl | rfl
        · have hns:=not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz:=kz_cov_raw (u:=false) (z:=nb 0 a b) (kz:=Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns:=not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz:=kz_cov_raw (u:=false) (z:=nb 1 a b) (kz:=Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0:(if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1:(if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2:(if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03:o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3:=by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz:=kz_cov (u:=true) (z:=nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz:=kz_cov (u:=true) (z:=nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz:=kz_cov (u:=true) (z:=nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb,sub_land_tb,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns:=not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz:=kz_cov (u:=true) (z:=nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb,sub_land_tb,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List CutV)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat}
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
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,WInv u P Q x:=fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf:=suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst:suffOr tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov:KMaskCov u P Q sf (tl.map Prod.fst):=by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR:=kmCov_lor hkP hsf_cov
        cases hpk_eq:pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP':KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs):=by
              have hc:=kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'':goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u:Bool} {allM k rlen n0 n1 nl:Nat} {cuts:List (List CutV)} {kwms:List (List KwM)}
    {perms:List (List Nat)} {nx:List (List (List Nat))} {s:List Nat} {P Q:List Nat} :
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
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs:tlWs = tl.map Prod.fst:=(List.cons.inj hwsWs).2
      have hhd:WInv u P Q hd:=hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,WInv u P Q z:=fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst:suffOr tl with
      | nil =>
        have : ∀ l:List (Nat × Nat × Nat × Nat),suffOr l ≠ []:=fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq:suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs:=by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0:goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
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
              have hc:=kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo':goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out:=by rw [hst]; exact hgo
            have res:=ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm:((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst):=by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (h:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset:=by
  have b:=baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre:asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩:=hpre
    obtain ⟨nd,ndW⟩:=asc_nodup ha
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
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,WInv u t.mts t.xts x:=by
      intro x hx
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩:=List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩:=List.mem_map.mp hb'
    have hac:a ≠ c:=fun h => hab (by rw [h])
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
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out:=by rw [← allM_eq]; exact h
    have hpairs:=goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset:=by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e1:=(hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl ka + bl kb) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r:=runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e:(childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset:=by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp:(((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W):=by
        have e:=((List.Perm.swap _ _ _).trans hperm).map W
        have e1:=e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2:=e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr:(((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length:=by rw [rp.length_eq,List.length_map]
      have fits:(pW ++ bW).length + (bl kb + bl ka) ≤ k:=by
        have h:=hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl:=flip_flip hd
      have r:=runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e:(childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset:=by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws:List (List Nat)) (hs:List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h => by cases h
  | s :: ss,hs,hl,st,hst => by
    unfold levelLoop at hl
    cases h1:stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t:Tabs) (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat):Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u:Bool) (R:List Nat) (T:Nat) (E:List (Nat × Nat × Nat)) (t:Tabs)
    (n0 n1 blkM M N pow2N repM allM:Nat) (PM QM:List Nat) (cuts:List (List CutV)) (kwms:List (List KwM)):Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB:baseOK T R E = true) (ht:TabsP u R T t)
    (hc:cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩:=hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,rfl,rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs:List Nat) (hC:DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI:LevelN u T k next) (hnl:nl = next.length) (hnx:nx = toC16 next)
    (h:levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart:=by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩:=hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs:List (List Nat)) (i:Nat):Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16:List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1:=Nat.div w 16; let w2:=Nat.div w1 16; let w3:=Nat.div w2 16
    let w4:=Nat.div w3 16; let w5:=Nat.div w4 16; let w6:=Nat.div w5 16
    let w7:=Nat.div w6 16; let w8:=Nat.div w7 16; let w9:=Nat.div w8 16
    let w10:=Nat.div w9 16; let w11:=Nat.div w10 16; let w12:=Nat.div w11 16
    let w13:=Nat.div w12 16; let w14:=Nat.div w13 16; let w15:=Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v:Nat):Nat → List Nat → List Nat
  | 0,acc => acc
  | n + 1,acc => pushRep v n (v :: acc)
def rdNib (pal:List (List Nat)) (prev:Nat):Nat → List Nat → List Nat → List Nat
  | 0,_,acc => acc.reverse
  | _ + 1,[],acc => acc.reverse
  | n + 1,b :: bs,acc =>
    if Nat.blt b 11 then
      let h:=get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h:=get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h:=get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h:=Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h:=Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h:=Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal:List (List Nat)) (tokens:Nat) (ws:List Nat):List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T:Nat) (x:Fin 6 → Bool):Bool:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T:Nat):Nat:=if T.testBit 0 then T ^^^ full else T
def theInputs:List Sig:=rootsW [0,1,2,3,4,5]
def sample (r:Row) (i:Fin 6):Bool:=bit r (theInputs.getD i.val zero)
theorem theList:List.ofFn (fun i:Fin 6 => theInputs.getD i.val zero) = theInputs:=rfl
theorem sampled (r:Row):List.ofFn (sample r) = theInputs.map (bit r):=by rw [← theList,List.map_ofFn]; rfl
theorem ti_row : ∀ p:Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6 => (p:Nat).testBit i) = p:=by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp:=p.isLt
  have hb : ∀ (k:Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k:=by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r:Row) (i:Fin 6):sample r i = r.val.testBit i.val:=by
  match i with
  | ⟨0,_⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r:Row):PEqualNP.MetaComplexity.tableIndex (sample r) = r.val:=by
  have he:sample r = fun i:Fin 6 => r.val.testBit i.val:=funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T:Nat) : ∀ r:Row,bit r (W T) = fOf T (sample r):=by
  intro r; rw [bit_W]; simp only [fOf,sample_ti]
theorem theEval (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false:=by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5:Bool):Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5:Bool) (i:Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3 | ⟨4,_⟩ => b4 | ⟨5,_⟩ => b5):=by
  rw [sample_eq]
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
  | ⟨0,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x:Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x:=by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C)
    (heq:((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x:=by
  have heq':(execute C.gates theInputs).getD C.output zero = W T:=eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw:Nat} {E} (hB:baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u:Bool) (C:Circuit) (legal:PEqualNP.MetaComplexity.FanInTwo C)
    (mono:u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0:T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x:Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset:=by
  let Tp:=if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b:=baseOK_ok hB
  have goalEq:(execute C.gates theInputs).getD C.output zero = W T_raw:=by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r:Row:=⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm:nrm u (W T_raw) = W Tp:=by
    cases hb0:T_raw.testBit 0
    · have ht:Tp = T_raw:=by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw:bit 0 (W T_raw) = false:=(bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu:u = true:=h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht:Tp = T_raw ^^^ full:=by simp only [Tp,hb0,ite_true]
      have hbw:bit 0 (W T_raw) = true:=(bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr:full.testBit r.val = true:=by have:=r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out:=get_rep (u:=u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩:=extract (u:=u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq:S = theInputs.toFinset:=by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩:=b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u:Bool} {T L:Nat} {E} (hB:baseOK T [0,1,2,3,4,5] E = true) (low:LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k theInputs.toFinset:=by
  intro k small run
  have nd:theInputs.Nodup:=(baseOK_ok hB).2.2.1
  have steps:=list_run run theInputs nd rfl
  obtain ⟨q,bank,built,hit,_⟩:=contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound:=low q bank built hit
  omega
theorem gate_mono (g:Gate) (hg:g.op = GateOp.and ∨ g.op = GateOp.or) (a b:List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true:=by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem wires_mono (gs:List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b:List Bool) (hlen:a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true:=by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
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
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs:List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or:=by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have:=hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma foldl_split_not (gs:List Gate) (h:gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false):=by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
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
private lemma wires_len (gs:List Gate) (a:List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length:=by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma le_inputs (p q:Nat) (hle:p &&& q = p) :
    ∀ i,(List.ofFn fun j:Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j:Fin 6 => q.testBit j).getD i false = true:=by
  intro i hi
  have hi6:i < 6:=by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he:(p &&& q).testBit i = p.testBit i:=congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb:List Bool} {va vb:Bool} (hlen:wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq:va = vb) :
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
private lemma not_eval_anti (g:Gate) (hg:g.op = GateOp.not) {wa wb:List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true:=by
  intro hv
  rw [hg] at hv ⊢
  cases hin:g.inputs with
  | nil => simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa:wa.getD idx false = true:=by cases hq:wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs:List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length:=by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
    (hnm:nm2OK T p0 p1 p2 p3 = true)
    (hB:baseOK Tp [0,1,2,3,4,5] E = true)
    (hf:LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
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
    let x:=fun p:Nat => List.ofFn fun i:Fin 6 => p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,isNot g = false:=fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw:(C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1:C.gates.countP isNot = 1:=by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩:=foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop:g.op = GateOp.not:=by cases hgo:g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW:=fun (w:List Bool) (q:Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW:=fun p:Nat => pre.foldl stepW (x p)
      let gval:=fun p:Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p:Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]):=by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01:(preW p0).length = (preW p1).length:=by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      have l23:(preW p2).length = (preW p3).length:=by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      cases hv1:gval p1
      · have hv2:gval p2 = false:=by
          by_contra hv2t
          have h2t:gval p2 = true:=by cases hq:gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have:=not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3:gval p3 = false:=by
          by_contra hv3t
          have h3t:gval p3 = true:=by cases hq:gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have:=not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23:=le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw:(C.wires (x p3)).getD C.output false = true:=by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0:C.eval (x p3) = false:=(eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0:gval p0 = true:=not_eval_anti g hgop hpre01 hv1
        have hstep01:=le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw:(C.wires (x p1)).getD C.output false = true:=by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=countP_split C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 2:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def nm1OK (T p0 p1:Nat):Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
    (hnm:nm1OK T p0 p1 = true)
    (hB:baseOK Tp [0,1,2,3,4,5] E = true)
    (hf:LowN true [0,1,2,3,4,5] Tp (V - 1))
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  simp only [nm1OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0,hp1⟩,h01'⟩,ht0⟩,ht1⟩:=hnm
  have h01:p0 &&& p1 = p0:=Nat.eq_of_beq_eq_true h01'
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have oneNot:1 ≤ C.gates.countP isNot:=by
    by_contra hlt1
    have h0:C.gates.countP isNot = 0:=by omega
    let x:=fun p:Nat => List.ofFn fun i:Fin 6 => p.testBit i
    have eval_bit : ∀ (p:Nat) (hp:p < 64),C.eval (x p) = T.testBit p:=by
      intro p hp
      rw [correct]; unfold fOf; have:=ti_row ⟨p,hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates,isNot g = false:=fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw:(C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0:C.eval (x p1) = false:=(eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum:=countP_split C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V - 1:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_zero_not {T Tp V:Nat} {E} (hTp:Nat.beq (plainOf T) Tp = true)
    (hB:baseOK Tp [0,1,2,3,4,5] E = true)
    (hf:LowN true [0,1,2,3,4,5] Tp V)
    {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t < V):False:=by
  classical
  have hTpEq:(if T.testBit 0 then T ^^^ full else T) = Tp:=Nat.eq_of_beq_eq_true hTp
  have hB':baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true:=hTpEq.symm ▸ hB
  obtain ⟨C,legal,hs,correct⟩:=h
  change C.gates.length ≤ t at hs
  have hsum:=countP_split C.gates
  have lt:C.gates.countP (fun q => !isNot q) < V:=by omega
  obtain ⟨k,hk,run⟩:=physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
abbrev LN:=@LevelN
abbrev LF:=@levelStep_fast
abbrev DH:=@decHints
abbrev LA:=@LevelN_append
def rdK (tab : List (List Nat)) : Nat → List Nat → List Nat → List Nat × List Nat
  | 0, bs, acc => (acc.reverse, bs)
  | _ + 1, [], acc => (acc.reverse, [])
  | n + 1, b :: bs, acc =>
    if Nat.blt b 9 then rdK tab n bs (get16D tab b :: acc)
    else if Nat.blt b 13 then
      match bs with
      | x :: r => rdK tab n r (get16D tab (Nat.add 9 (Nat.add (Nat.mul 16 (Nat.sub b 9)) x)) :: acc)
      | [] => (acc.reverse, [])
    else if Nat.blt b 15 then
      match bs with
      | x :: y :: r => rdK tab n r (get16D tab (Nat.add 73 (Nat.add (Nat.mul 256 (Nat.sub b 13)) (Nat.add (Nat.mul 16 x) y))) :: acc)
      | _ => (acc.reverse, [])
    else
      match bs with
      | x :: y :: z :: r =>
        let v := Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z
        rdK tab n r (get16D tab (Nat.add 585 v) :: acc)
      | _ => (acc.reverse, [])
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
abbrev DS := @decS

def w0:=0xcccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xffff0000ffff0000
def w3:=0xff00ff00ff00ff00
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0xffffffff00000000
def w6:=0xff000000ff000000
def w7:=0xf0f0f0f000000000
def w8:=0xeeeeeeeeeeeeeeee
def w9:=0xff00ff0000000000
def w10:=0xff00000000000000
def w11:=0xffaaaaaaffaaaaaa
def w12:=4042322160
def w13:=0xff0000ffff0000
def w14:=0xf0f0f000f0f0f0
def w15:=0xf0f00000f0f0000
def w16:=0xc0c0c0c0c0c0c0c0
def w17:=0xffffff00000000
def w18:=0xfff0f0f0ff000000
def w19:=0xf0f0000ffff0000
def w20:=4294901760
def w21:=4278255360
def w22:=0xeeeeee00eeeeee
def w23:=4278190080
def w24:=0xfafafafaaaaaaaaa
def w25:=0xffaaffaaaaaaaaaa
def w26:=0xf0f0f0f00000f0f0
def w27:=0xffffffffff000000
def w28:=0xf000f0f0f0f0f0
def w29:=0xe0e0e0eeeeeeeee
def w30:=0xffff000000000000
def w31:=0xffff000000ff0000
def w32:=0xf000f00ff00ff00
def w33:=0xf000f000f000f000
def w34:=0xf0000000f0000000
def w35:=0xff00ff000000ff00
def w36:=0xa0a0a0a0a0a0a0a
def w37:=0xc0c0c0c0c0c0c0c
def w38:=0xf0000000f0f0f0f0
def w39:=0xf0f0f0f0f0f0f0
def w40:=0xcc00cc00cc00cc00
def w41:=0xf0f00000f0f00000
def w42:=0xf0f0f0f000f0f0f0
def w43:=0xff000000fff0f0f0
def w44:=0xfcfcfcfcfcfcfcfc
def w45:=0xffaaaaaaaaaaaaaa
def w46:=0xff0f0f0f00000000
def w47:=0x3030303030303030
def w48:=0xee00eeeeeeeeee
def w49:=0xf0f0f000000000
def w50:=0xf000f00ff000f00
def w51:=0x8888888888888888
def w52:=0xf000f00000000000
def w53:=0xff0f00000f0f0000
def w54:=0xcc00cc00cc00cc
def w55:=0xff000000ff0000
def w56:=0xfffffff00000000
def w57:=0xf0f0000000000000
def w58:=0xf0ff000000ff0000
def w59:=0xffff00000f0f0000
def w60:=0xcccc0000cccc
def w61:=0xf000000ff000000
def w62:=0x2a2a2a2a2a2a2a2a
def w63:=0xf0f0f0f0f0000000
def w64:=0xf000f000f000f00
def w65:=0x2222222222222222
def w66:=0xa0a0a0a0a0a0a0a0
def w67:=0xaa00aa00aa00aa00
def w68:=0xf000f0f00000f0f0
def w69:=0xff00ff000f000f00
def w70:=0xff00ff00ff00
def w71:=0xf000f000f000f0
def w72:=0xf0f0000ff0f0000
def w73:=0xa2a2a2a2a2a2a2a2
def w74:=0xcfcf0000cfcf0000
def w75:=0xf0f0f0f000f000f0
def w76:=0xf0f0f0f0fffff0f0
def w77:=0xf3f30000f3f30000
def w78:=0xffffff00ffffff00
def w79:=0xf00000f0f00000
def w80:=0xff0000f0ff0000
def w81:=0xffffffff000000
def w82:=0xf00ff00ff00ff00
def w83:=0x30f030f030f030f0
def w84:=0xf8f8f8f8f8f8f8f8
def w85:=0xfaaaaaaafaaaaaaa
def w86:=0xfcf0fcf0fcf0fcf0
def w87:=0xff0f0000ff0f0000
def w88:=0xfffffffff0f0f0f0
def w89:=0xe0e0e00eeeeee
def w90:=0xf0f0f0ff000000
def w91:=0xf0f0f0f00000000
def w92:=0xf0f0f0ff0f0f0f0
def w93:=0xfff0000ffff0000
def w94:=0x3c3c3c3c3c3c3c3c
def w95:=0x7700770077007700
def w96:=0xf000f0000000f000
def w97:=0xf500f500f500f500
def w98:=0xff000000f0f0f0f0
def w99:=0xfffafafaffaaaaaa
def w100:=0xffffc0c0ffffc0c0
def w101:=0xffffffff00f0f0f0
def w102:=0xfffffffff0000000
def w103:=0xff000000ff00
def w104:=0xe0e0e000e0e0e0
def w105:=0xeeeeeeeeeeeeee
def w106:=0xf000f0f0f000f0
def w107:=0xccc0ccc0ccc0ccc
def w108:=0xf0a0a0affaaaaaa
def w109:=0xffff0f00ffff0f0
def w110:=0x3f003f003f003f00
def w111:=0x5f005f005f005f00
def w112:=0x8a0a8a0a8a0a8a0a
def w113:=0x8a8a8a8a8a8a8a8a
def w114:=0xcf00cf00cf00cf00
def w115:=0xeeeeeeee00eeeeee
def w116:=0xf0f0ffff00000000
def w117:=0xf300f300f300f300
def w118:=0xffaaffaaafaaafaa
def w119:=0xfff0fff0fff0fff0
def w120:=0xffff00ccffff00cc
def w121:=15658734
def w122:=4026593280
def w123:=4042260480
def w124:=0xf0f0f0f0f0f0
def w125:=0xaa00aa00aa00aa
def w126:=0xee00eee0eee0ee
def w127:=0xeeeeee00000000
def w128:=0xff00c000ff00c0
def w129:=0x202020202020202
def w130:=0xa000a000a000a00
def w131:=0xe0e0000eeee0000
def w132:=0xeeeeeee0eeeeeee
def w133:=0xfff00000fff0000
def w134:=0x2200220022002200
def w135:=0x22aa22aa22aa22aa
def w136:=0x3300330033003300
def w137:=0x7070707070707070
def w138:=0xaeaeaeaeaeaeaeae
def w139:=0xbabababababababa
def w140:=0xc0ccc0cc00ccc0cc
def w141:=0xc4c4c4c4c4c4c4c4
def w142:=0xccc0ccc0ccc0ccc0
def w143:=0xcccc0000cccc0000
def w144:=0xeca0eca0eca0eca0
def w145:=0xf000000000000000
def w146:=0xf0c0f0c0f0c0f0c0
def w147:=0xf0fff0ff00000000
def w148:=0xff0000000f000000
def w149:=0xff00c000ff00c000
def w150:=0xff0cff0cff0cff0c
def w151:=0xff30ff30ff30ff30
def w152:=0xff330000ff330000
def w153:=0xffccffccffccffcc
def w154:=0xffffffff0f000f00
def w155:=0xffffffff0f0f0000

def s1_T:Nat:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide +kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s∈s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P_2:List (List Nat):=[]
def s1_d_2:List (List Nat):=[[w4,w0]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s1_l_2:LN true s1_T 2 s1_d_2:=LF (nl:=0) (nx:=[]) (DH s1_P_2 0 []) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:Nat:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide +kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s∈s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,128]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P_2:List (List Nat):=[]
def s2_d_2:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s2_l_2:LN true s2_T 2 s2_d_2:=LF (nl:=0) (nx:=[]) (DH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0xacacacacacacacac
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide +kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s∈s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM:List Nat:=[4,8,32,128]
def s3_QM:List Nat:=[1,2,16,64]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P_2:List (List Nat):=[]
def s3_d_2:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s3_l_2:LN true s3_T 2 s3_d_2:=LF (nl:=0) (nx:=[]) (DH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T:Nat:=0x8e8e8e8e8e8e8e8e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide +kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s∈s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM:List Nat:=[2,4,8,128]
def s4_QM:List Nat:=[1,16,32,64]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P_3:List (List Nat):=[]
def s4_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s4_l_3:LN true s4_T 3 s4_d_3:=LF (nl:=0) (nx:=[]) (DH s4_P_3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x8282828282828282
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide +kernel
def s5_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok:∀ s∈s5_Z,SliceProp true s5_R s5_T s:=by
  unfold s5_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s5_B s1_B s1_L (by decide +kernel),by simp⟩
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM:List Nat:=[2,128]
def s5_QM:List Nat:=[1,4,8,16,32,64]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P_3:List (List Nat):=[[0]]
def s5_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s5_l_3:LN true s5_T 3 s5_d_3:=LF (nl:=0) (nx:=[]) (DH s5_P_3 1 [46]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x6e6e6e6e6e6e6e6e
def s6_R:List Nat:=[0,1,2]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide +kernel
def s6_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok:∀ s∈s6_Z,SliceProp true s6_R s6_T s:=by
  unfold s6_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s6_B s1_B s1_L (by decide +kernel),by simp⟩
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM:List Nat:=[2,4,8,32,64]
def s6_QM:List Nat:=[1,16,128]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P_3:List (List Nat):=[[0]]
def s6_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s6_l_3:LN true s6_T 3 s6_d_3:=LF (nl:=0) (nx:=[]) (DH s6_P_3 1 [46]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T:Nat:=0x2c2c2c2c2c2c2c2c
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide +kernel
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok:∀ s∈s7_Z,SliceProp true s7_R s7_T s:=by
  unfold s7_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s7_B s1_B s1_L (by decide +kernel),by simp⟩
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM:List Nat:=[4,8,32]
def s7_QM:List Nat:=[1,2,16,64,128]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 1057 32767 s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P_3:List (List Nat):=[[0]]
def s7_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s7_l_3:LN true s7_T 3 s7_d_3:=LF (nl:=0) (nx:=[]) (DH s7_P_3 1 [46]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x1818181818181818
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide +kernel
def s8_Z:List SliceD:=[]
theorem s8_Z_ok:∀ s∈s8_Z,SliceProp true s8_R s8_T s:=fun _ h=>by cases h
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM:List Nat:=[8,16]
def s8_QM:List Nat:=[1,2,4,32,64,128]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 0 0 63 2 6 64 65 4095 s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P_3:List (List Nat):=[]
def s8_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s8_l_3:LN true s8_T 3 s8_d_3:=LF (nl:=0) (nx:=[]) (DH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0x9898989898989898
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide +kernel
def s9_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok:∀ s∈s9_Z,SliceProp true s9_R s9_T s:=by
  unfold s9_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s9_B s1_B s1_L (by decide +kernel),by simp⟩
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM:List Nat:=[8,16,128]
def s9_QM:List Nat:=[1,2,4,32,64]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P_3:List (List Nat):=[[0]]
def s9_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s9_l_3:LN true s9_T 3 s9_d_3:=LF (nl:=0) (nx:=[]) (DH s9_P_3 1 [46]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0x6a6a6a6a6a6a6a6a
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide +kernel
def s10_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok:∀ s∈s10_Z,SliceProp true s10_R s10_T s:=by
  unfold s10_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s10_B s1_B s1_L (by decide +kernel),by simp⟩
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM:List Nat:=[2,8,32,64]
def s10_QM:List Nat:=[1,4,16,128]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 4369 65535 s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P_3:List (List Nat):=[[0]]
def s10_d_3:List (List Nat):=[[w4,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s10_l_3:LN true s10_T 3 s10_d_3:=LF (nl:=0) (nx:=[]) (DH s10_P_3 1 [62]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x8a808a808a808a8
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide +kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s∈s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM:List Nat:=[8,32,128,2048]
def s11_QM:List Nat:=[1,2,4,16,64,256,512,1024,4096,8192,16384,32768]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 0 4095 4 12 4096 68736258049 281474976710655 s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P_3:List (List Nat):=[]
def s11_d_3:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s11_l_3:LN true s11_T 3 s11_d_3:=LF (nl:=0) (nx:=[]) (DH s11_P_3 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0x88a088a088a088a0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide +kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s∈s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM:List Nat:=[32,128,2048,32768]
def s12_QM:List Nat:=[1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 4095 4 12 4096 68736258049 281474976710655 s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P_3:List (List Nat):=[]
def s12_d_3:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s12_l_3:LN true s12_T 3 s12_d_3:=LF (nl:=0) (nx:=[]) (DH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x80a880a880a880a8
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide +kernel
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok:∀ s∈s13_Z,SliceProp true s13_R s13_T s:=by
  unfold s13_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s13_B s4_B s4_L (by decide +kernel),by simp⟩
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[3,5,7,15],[0,1,2,4,6,8,9,10,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM:List Nat:=[8,32,128,32768]
def s13_QM:List Nat:=[1,2,4,16,64,256,512,1024,2048,4096,8192,16384]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 4095 4 12 4096 68736258049 281474976710655 s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P_4:List (List Nat):=[[0]]
def s13_d_4:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s13_l_4:LN true s13_T 4 s13_d_4:=LF (nl:=0) (nx:=[]) (DH s13_P_4 1 [78]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T:Nat:=0x2ca02ca02ca02ca
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide +kernel
def s14_Z:List SliceD:=[(0xff00ff00ff00ff,3,[1,0,2],false),(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok:∀ s∈s14_Z,SliceProp true s14_R s14_T s:=by
  unfold s14_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s14_B s3_B s3_L (by decide +kernel),mkSlice (w:=1) s14_B s3_B s3_L (by decide +kernel),by simp⟩
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(1,[]),(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM:List Nat:=[2,8,64,128,512]
def s14_QM:List Nat:=[1,4,16,32,256,1024,2048,4096,8192,16384,32768]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P_3:List (List Nat):=[]
def s14_d_3:List (List Nat):=[[w54,w4,w0,w1],[w36,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_3:LN true s14_T 3 s14_d_3:=LF (nl:=0) (nx:=[]) (DH s14_P_3 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3:=toC16 s14_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_n_3:2=s14_d_3.length:=by decide +kernel
def s14_P_4:List (List Nat):=[[0,1,2,3]]
def s14_d_4:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s14_l_4:LN true s14_T 4 s14_d_4:=LF (nl:=2) (nx:=s14_x_3) (DH s14_P_4 4 [8496]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T:Nat:=0x802a802a802a802a
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide +kernel
def s15_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok:∀ s∈s15_Z,SliceProp true s15_R s15_T s:=by
  unfold s15_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=4) s15_B s5_B s5_L (by decide +kernel),by simp⟩
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,3,5,15],[0,2,4,6,7,8,9,10,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM:List Nat:=[2,8,32,32768]
def s15_QM:List Nat:=[1,4,16,64,128,256,512,1024,2048,4096,8192,16384]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 4095 4 12 4096 68736258049 281474976710655 s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P_4:List (List Nat):=[[0]]
def s15_d_4:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s15_l_4:LN true s15_T 4 s15_d_4:=LF (nl:=0) (nx:=[]) (DH s15_P_4 1 [158]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0x8382838283828382
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide +kernel
def s16_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false),(0xff00ff00ff00ff00,4,[1,2,0],true),(0xaa00aa00aa00aa,3,[1,2],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok:∀ s∈s16_Z,SliceProp true s16_R s16_T s:=by
  unfold s16_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s16_B s5_B s5_L (by decide +kernel),mkSlice (w:=8) s16_B s6_B s6_L (by decide +kernel),mkSlice (w:=1) s16_B s1_B s1_L (by decide +kernel),by simp⟩
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(1,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,7,8,9,15],[0,2,3,4,5,6,10,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM:List Nat:=[2,128,256,512,32768]
def s16_QM:List Nat:=[1,4,8,16,32,64,1024,2048,4096,8192,16384]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P_3:List (List Nat):=[]
def s16_d_3:List (List Nat):=[[w4,w16,w44,w3],[w73,w0,w1,w3],[w113,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_3:LN true s16_T 3 s16_d_3:=LF (nl:=0) (nx:=[]) (DH s16_P_3 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3:=toC16 s16_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_3:3=s16_d_3.length:=by decide +kernel
def s16_P_4:List (List Nat):=[[1,2,0,3,4,5]]
def s16_d_4:List (List Nat):=[[w47,w4,w0,w1,w3],[w37,w4,w0,w1,w3],[w4,w0,w1,w44,w3],[w4,w16,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_4:LN true s16_T 4 s16_d_4:=LF (nl:=3) (nx:=s16_x_3) (DH s16_P_4 14 [0x32121301400150]) s16_cfg s16_l_3 s16_n_3 rfl (by decide +kernel)
def s16_x_4:=toC16 s16_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_n_4:4=s16_d_4.length:=by decide +kernel
def s16_P_5:List (List Nat):=[[1,2,3,4,5,6]]
def s16_d_5:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s16_l_5:LN true s16_T 5 s16_d_5:=LF (nl:=4) (nx:=s16_x_4) (DH s16_P_5 14 [0xe012e01002345be0,0]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:Nat:=0x2c002c002c002c0
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide +kernel
def s17_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok:∀ s∈s17_Z,SliceProp true s17_R s17_T s:=by
  unfold s17_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s17_B s8_B s8_L (by decide +kernel),by simp⟩
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[6,7,9],[0,1,2,3,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM:List Nat:=[64,128,512]
def s17_QM:List Nat:=[1,2,4,8,16,32,256,1024,2048,4096,8192,16384,32768]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 8191 3 13 8192 67117057 549755813887 s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P_2:List (List Nat):=[]
def s17_d_2:List (List Nat):=[[w65,w1,w151],[w36,w0,w150],[w65,w146,w3],[w83,w67,w0],[w129,w16,w3],[w1,0xfdccfdccfdccfdcc,w3],[w0,0xce00ce00ce00ce00,w1],[0x3230323032303230,w1,w3],[w54,w134,w1],[w36,w142,w3],[w107,w67,w1],[w71,w130,w0],[w0,w1,0xf200f200f200f200],[0xe0c0e0c0e0c0e0c,w0,w3],[w0,0xfdf0fdf0fdf0fdf0,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_2:LN true s17_T 2 s17_d_2:=LF (nl:=0) (nx:=[]) (DH s17_P_2 0 []) s17_cfg (LevelN_nil true s17_T 1) rfl rfl (by decide +kernel)
def s17_x_2:=toC16 s17_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_2:15=s17_d_2.length:=by decide +kernel
def s17_P_3:List (List Nat):=[[0,5,9,12,1,2,3,4,10,11,6,7,8,13,14,15]]
def s17_d_3:List (List Nat):=[[w4,w0,w1,w150],[w4,w0,w146,w3],[0xaa88aa88aa88aa88,w0,w1,w3],[w83,w4,w0,w3],[w4,w0,w86,w3],[0xaaa0aaa0aaa0aaa,w0,w1,w3],[w134,w0,w1,w3],[w129,w0,w1,w3],[w0,w1,0xfaf0faf0faf0faf0,w3],[w54,w67,w0,w1],[w36,w16,w0,w3],[w4,w142,w1,w3],[w36,w37,w0,w3],[0xaa22aa22aa22aa22,w0,w1,w3],[w71,w67,w0,w1],[0x3330333033303330,w4,w1,w3],[0xaaa0aaa0aaa0aaa0,w0,w1,w3],[w73,w0,w1,w3],[w135,w0,w1,w3],[w71,w36,w0,w3],[w36,w0,w3,w119],[w0,w1,w97,w3],[w71,w64,w4,w0],[w0,0xcececececececece,w1,w3],[0xaa0aaa0aaa0aaa0a,w0,w1,w3],[w130,w0,w1,w3],[w62,w0,w1,w3],[w65,w16,w1,w3],[w0,0xeecceecceecceecc,w1,w3],[w4,w16,w44,w3],[w67,w40,w0,w1],[w107,w4,w1,w3],[w54,w136,w4,w1],[w0,0xdd00dd00dd00dd00,w1,w3],[w67,w0,w33,w1],[w4,w1,0xfcccfcccfcccfccc,w3],[w113,w0,w1,w3],[w4,w0,w1,w117],[w4,w0,w1,w151],[w4,w0,w114,w1],[w0,w1,0xf2f2f2f2f2f2f2f2,w3],[w65,w1,w3,w153],[0xf0c0f0c0f0c0f0c,w4,w0,w3],[w65,w47,w1,w3],[w54,w65,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_3:LN true s17_T 3 s17_d_3:=LF (nl:=15) (nx:=s17_x_2) (DH s17_P_3 42 [0x335081201b12765,0x970103b130b030a8,0x240602b04904b02]) s17_cfg s17_l_2 s17_n_2 rfl (by decide +kernel)
def s17_x_3:=toC16 s17_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_3:45=s17_d_3.length:=by decide +kernel
def s17_P_4:List (List Nat):=[[0,7,8,26,10,11,13,15,20,21,23,28,30,31,33,35],[42,44,45,1,2,3,4,5,6,9,12,14,16,17,18,19],[22,24,25,27,29,32,34,36,37,38,39,40,41,43]]
def s17_d_4:List (List Nat):=[[w64,w4,w0,w1,w3],[w71,w4,w0,w1,w3],[w36,w0,w1,w3],[w136,w4,w0,w1,w3],[w4,w16,w0,w1,w3],[w4,w0,w1,w44,w3],[w67,w0,w1,w3],[w47,w4,w0,w1,w3],[w65,w0,w1,w3],[w4,w0,w33,w1,w3],[w4,w40,w0,w1,w3],[w4,w0,w1,w3,w153],[w54,w4,w0,w1,w3],[w37,w4,w0,w1,w3],[w4,w0,w1,w3,w119]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_4:LN true s17_T 4 s17_d_4:=LF (nl:=45) (nx:=s17_x_3) (DH s17_P_4 84 [0xc30026ca787c0a03,0xb50b8c03b0189655,0x42b003eb19c1b201,0x1d006b0dfcdc074b,0xbdb07b5b6b0bbc12,0x5bbbcb2b4c0accc4,0x3b47b0c02d9b0ab,0x1cfb02c96ec8b3c]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4:=toC16 s17_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_n_4:15=s17_d_4.length:=by decide +kernel
def s17_P_5:List (List Nat):=[[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]]
def s17_d_5:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s17_l_5:LN true s17_T 5 s17_d_5:=LF (nl:=15) (nx:=s17_x_4) (DH s17_P_5 22 [0xb651e070032e092e,5149718050704259]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T:Nat:=0x82c082c082c082c0
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide +kernel
def s18_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok:∀ s∈s18_Z,SliceProp true s18_R s18_T s:=by
  unfold s18_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s18_B s5_B s5_L (by decide +kernel),mkSlice (w:=1) s18_B s9_B s9_L (by decide +kernel),by simp⟩
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[6,7,9,15],[0,1,2,3,4,5,8,10,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM:List Nat:=[64,128,512,32768]
def s18_QM:List Nat:=[1,2,4,8,16,32,256,1024,2048,4096,8192,16384]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 2 2 4095 4 12 4096 68736258049 281474976710655 s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P_3:List (List Nat):=[]
def s18_d_3:List (List Nat):=[[w4,w16,w44,w3],[w4,w0,w1,w117],[w73,w0,w1,w3],[w4,w0,w114,w1],[w113,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_3:LN true s18_T 3 s18_d_3:=LF (nl:=0) (nx:=[]) (DH s18_P_3 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3:=toC16 s18_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_3:5=s18_d_3.length:=by decide +kernel
def s18_P_4:List (List Nat):=[[0,1,2,3,4,5,6]]
def s18_d_4:List (List Nat):=[[w47,w4,w0,w1,w3],[w37,w4,w0,w1,w3],[w4,w0,w1,w44,w3],[w4,w16,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_4:LN true s18_T 4 s18_d_4:=LF (nl:=5) (nx:=s18_x_3) (DH s18_P_4 10 [146838474849]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4:=toC16 s18_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_n_4:4=s18_d_4.length:=by decide +kernel
def s18_P_5:List (List Nat):=[[1,0,2,3,4,5]]
def s18_d_5:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s18_l_5:LN true s18_T 5 s18_d_5:=LF (nl:=4) (nx:=s18_x_4) (DH s18_P_5 11 [0x5e123451e016e0]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T:Nat:=0x83c083c083c083c0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,14,15),(1,4,6),(2,2,6),(3,0,8)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide +kernel
def s19_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true),(0x5555555555555555,4,[1,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok:∀ s∈s19_Z,SliceProp true s19_R s19_T s:=by
  unfold s19_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s19_B s6_B s6_L (by decide +kernel),mkSlice (w:=0) s19_B s8_B s8_L (by decide +kernel),mkSlice (w:=1) s19_B s9_B s9_L (by decide +kernel),by simp⟩
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[6,7,8,9,15],[0,1,2,3,4,5,10,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM:List Nat:=[64,128,256,512,32768]
def s19_QM:List Nat:=[1,2,4,8,16,32,1024,2048,4096,8192,16384]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 3 3 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P_3:List (List Nat):=[]
def s19_d_3:List (List Nat):=[[w4,w16,w44,w3],[w4,w0,w1,w117],[w4,w0,w114,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_3:LN true s19_T 3 s19_d_3:=LF (nl:=0) (nx:=[]) (DH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3:=toC16 s19_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_3:3=s19_d_3.length:=by decide +kernel
def s19_P_4:List (List Nat):=[[1,2,0,3,4,5]]
def s19_d_4:List (List Nat):=[[w47,w4,w0,w1,w3],[w37,w4,w0,w1,w3],[w4,w0,w1,w44,w3],[w4,w16,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_4:LN true s19_T 4 s19_d_4:=LF (nl:=3) (nx:=s19_x_3) (DH s19_P_4 14 [0x31031042015201]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4:=toC16 s19_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_n_4:4=s19_d_4.length:=by decide +kernel
def s19_P_5:List (List Nat):=[[1,0,2,3,4,5,6]]
def s19_d_5:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s19_l_5:LN true s19_T 5 s19_d_5:=LF (nl:=4) (nx:=s19_x_4) (DH s19_P_5 15 [0x345612e022e022e0,1505]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T:Nat:=0x7a207a207a207a2
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide +kernel
def s20_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0x3333333333333333,3,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,3,[3,1,2],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok:∀ s∈s20_Z,SliceProp true s20_R s20_T s:=by
  unfold s20_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=2) s20_B s8_B s8_L (by decide +kernel),mkSlice (w:=0) s20_B s2_B s2_L (by decide +kernel),mkSlice (w:=0) s20_B s2_B s2_L (by decide +kernel),mkSlice (w:=1) s20_B s3_B s3_L (by decide +kernel),by simp⟩
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(3,[]),(2,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM:List Nat:=[2,32,128,256,512,1024]
def s20_QM:List Nat:=[1,4,8,16,64,2048,4096,8192,16384,32768]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P_3:List (List Nat):=[]
def s20_d_3:List (List Nat):=[[w4,w1,w84,w3],[w4,w0,w1,w97],[w4,w0,w1,0xff0aff0aff0aff0a],[w73,w4,w1,w3],[w125,w51,w1,w3],[w37,w64,w4,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_3:LN true s20_T 3 s20_d_3:=LF (nl:=0) (nx:=[]) (DH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3:=toC16 s20_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_3:6=s20_d_3.length:=by decide +kernel
def s20_P_4:List (List Nat):=[[0,3,8,9,1,2,4,5,6,7]]
def s20_d_4:List (List Nat):=[[w4,w0,w1,w3,w119],[w64,w4,w0,w1,w3],[w125,w4,w0,w1,w3],[w67,w4,w0,w1,w3],[w37,w4,w1,w3],[w36,w4,w0,w1,w3],[w51,w4,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_4:LN true s20_T 4 s20_d_4:=LF (nl:=6) (nx:=s20_x_3) (DH s20_P_4 18 [0x1600780134019123,37]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4:=toC16 s20_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_n_4:7=s20_d_4.length:=by decide +kernel
def s20_P_5:List (List Nat):=[[0,1,2,4,5,6,7,8,9,10]]
def s20_d_5:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s20_l_5:LN true s20_T 5 s20_d_5:=LF (nl:=7) (nx:=s20_x_4) (DH s20_P_5 21 [0x1e0252618211e090,1093742087]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T:Nat:=0x82ca82ca82ca82ca
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide +kernel
def s21_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false),(0xaa00aa00aa00aa00,3,[1,2],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok:∀ s∈s21_Z,SliceProp true s21_R s21_T s:=by
  unfold s21_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s21_B s5_B s5_L (by decide +kernel),mkSlice (w:=2) s21_B s4_B s4_L (by decide +kernel),mkSlice (w:=1) s21_B s7_B s7_L (by decide +kernel),mkSlice (w:=0) s21_B s3_B s3_L (by decide +kernel),mkSlice (w:=9) s21_B s1_B s1_L (by decide +kernel),by simp⟩
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(4,[]),(3,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,7,9,15],[0,2,4,5,8,10,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM:List Nat:=[2,8,64,128,512,32768]
def s21_QM:List Nat:=[1,4,16,32,256,1024,2048,4096,8192,16384]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P_2:List (List Nat):=[]
def s21_d_2:List (List Nat):=[[w112,w16,w40],[w4,w16,w144]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_2:LN true s21_T 2 s21_d_2:=LF (nl:=0) (nx:=[]) (DH s21_P_2 0 []) s21_cfg (LevelN_nil true s21_T 1) rfl rfl (by decide +kernel)
def s21_x_2:=toC16 s21_d_2
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_2:2=s21_d_2.length:=by decide +kernel
def s21_P_3:List (List Nat):=[[5,6]]
def s21_d_3:List (List Nat):=[[w4,w0,w144,w1],[w4,w16,w40,w86],[0x80cc80cc80cc80cc,w4,w0,w1],[w66,w4,w16,w40],[w112,w40,w0,w1],[w36,w4,w16,w40],[w4,w141,w40,w1],[w83,w4,w16,w40],[w36,w51,w16,w3],[w112,w0,w1,w3],[w4,w16,w86,w3],[w36,w111,w0,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_3:LN true s21_T 3 s21_d_3:=LF (nl:=2) (nx:=s21_x_2) (DH s21_P_3 4 [17]) s21_cfg s21_l_2 s21_n_2 rfl (by decide +kernel)
def s21_x_3:=toC16 s21_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_3:12=s21_d_3.length:=by decide +kernel
def s21_P_4:List (List Nat):=[[0,1,4,3,2,8,10,13,16,6,11,12,15,5,7,9],[14]]
def s21_d_4:List (List Nat):=[[w137,w4,w0,w1,w3],[w111,w66,w4,w0,w1],[w36,w51,w0,w1,w3],[w36,w37,w4,w0,w3],[w4,w141,w0,w1,w3],[w37,w66,w4,w0,w3],[0x4c4c4c4c4c4c4c4c,w4,w0,w1,w3],[0x808080808080808,w4,w0,w1,w3],[w37,w4,w16,w1,w3],[w4,w0,w1,w84,w3],[w4,w0,w1,w86,w3],[w36,w4,w40,w0,w1],[w4,w16,w40,w1],[w4,w16,w40,w1,w3],[w83,w4,w0,w1,w3],[w135,w4,w40,w0,w1],[w107,w4,w0,w1,w3],[w66,w4,w40,w0,w1],[w36,w66,w0,w1,w3],[w51,w4,w16,w1,w3],[w36,w4,w16,w0,w3],[w4,w40,w0,w1,w86],[w4,0xc0ccc0ccc0ccc0cc,w0,w1,w3],[w111,w4,w0,w1],[w66,w4,w16,w0,w3],[w83,w4,w40,w0,w1],[w73,w4,w0,w1,w3],[0x8080808080808080,w4,w0,w1,w3],[w62,w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_4:LN true s21_T 4 s21_d_4:=LF (nl:=12) (nx:=s21_x_3) (DH s21_P_4 73 [0xb024002a11371801,0xb91100656a1101,0x522b2033215b41b0,0x223b220109677480,0x200b2134b354183,2]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4:=toC16 s21_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_4:29=s21_d_4.length:=by decide +kernel
def s21_P_5:List (List Nat):=[[3,1,4,0,2,13,23,12,32,7,8,10,16,17,18,22],[24,25,29,5,6,9,11,14,15,19,20,21,26,27,28,30],[31,33]]
def s21_d_5:List (List Nat):=[[w54,w4,w0,w1],[w4,w40,w0,w1,w3],[w4,w40,w0,w1],[w4,w16,w0,w1,w3],[w4,w0,w33,w1,w3],[w37,w4,w0,w1,w3],[w36,w4,w0,w1,w3],[w66,w4,w0,w1,w3],[w64,w4,w0,w1,w3],[w51,w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_5:LN true s21_T 5 s21_d_5:=LF (nl:=29) (nx:=s21_x_4) (DH s21_P_5 179 [0xe11e01e1011e314e,88667826771099137,72356318173733422,0xb14c21c21e01b04b,0x6b7b15b46c481e12,0xb3b1151123320e15,0x20e0220c123e0112,0x3320e155c44721e0,0x4ab117462e15a0b2,0xba6b400e46491e04,0x9b4e0bb118060e01,0x4e04b0b7b06003c0,0xe02020e02002c212,0xe11e08b7cb810110,8075841536]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5:=toC16 s21_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_n_5:10=s21_d_5.length:=by decide +kernel
def s21_P_6:List (List Nat):=[[1,2,3,5,6,7,8,9,10,11,12,13,14]]
def s21_d_6:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s21_l_6:LN true s21_T 6 s21_d_6:=LF (nl:=10) (nx:=s21_x_5) (DH s21_P_6 26 [0x8061212191a1001b,0xb2270320540]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T:Nat:=0x87a287a287a287a2
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide +kernel
def s22_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[2,0,1],true),(0xcccccccccccccccc,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0x3333333333333333,3,[0,3,2],false),(0xcc00cc00cc00cc00,3,[0,2],true),(0xaa00aa00aa00aa00,3,[1,2],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok:∀ s∈s22_Z,SliceProp true s22_R s22_T s:=by
  unfold s22_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s22_B s10_B s10_L (by decide +kernel),mkSlice (w:=2) s22_B s9_B s9_L (by decide +kernel),mkSlice (w:=1) s22_B s7_B s7_L (by decide +kernel),mkSlice (w:=0) s22_B s2_B s2_L (by decide +kernel),mkSlice (w:=0) s22_B s2_B s2_L (by decide +kernel),mkSlice (w:=10) s22_B s1_B s1_L (by decide +kernel),mkSlice (w:=9) s22_B s1_B s1_L (by decide +kernel),by simp⟩
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(2,[]),(1,[]),(6,[]),(5,[]),(4,[]),(3,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,5,7,8,9,10,15],[0,2,3,4,6,11,12,13,14])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM:List Nat:=[2,32,128,256,512,1024,32768]
def s22_QM:List Nat:=[1,4,8,16,64,2048,4096,8192,16384]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 7 7 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P_3:List (List Nat):=[[3]]
def s22_d_3:List (List Nat):=[[w95,w4,w1,w84],[w95,w51,0x88aa88aa88aa88aa,w1]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_3:LN true s22_T 3 s22_d_3:=LF (nl:=0) (nx:=[]) (DH s22_P_3 1 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3:=toC16 s22_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_3:2=s22_d_3.length:=by decide +kernel
def s22_P_4:List (List Nat):=[[3,5,4,1,7,0,8]]
def s22_d_4:List (List Nat):=[[w95,w51,w4,w1],[w137,w51,w4,w1,w3],[w4,w0,w1,w84,w3],[w36,w4,w0,w1,w97],[w51,w4,w1,w84,w3],[w95,w4,w0,w1],[w4,w0,w1,w97],[w73,w4,w0,w1,w3],[w110,w4,w0,w1],[w62,w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_4:LN true s22_T 4 s22_d_4:=LF (nl:=2) (nx:=s22_x_3) (DH s22_P_4 27 [0xe0204531140260e0,335497363718433]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4:=toC16 s22_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_4:10=s22_d_4.length:=by decide +kernel
def s22_P_5:List (List Nat):=[[3,5,1,2,4,6,0,7,8,9,10,11,12,13,14,15],[16]]
def s22_d_5:List (List Nat):=[[w4,w16,w0,w1,w3],[w4,w0,w33,w1,w3],[w37,w4,w0,w1,w3],[w36,w4,w0,w1,w3],[w66,w4,w0,w1,w3],[w65,w4,w1,w3],[w64,w4,w0,w1,w3],[w51,w4,w0,w1,w3],[w51,w4,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_5:LN true s22_T 5 s22_d_5:=LF (nl:=10) (nx:=s22_x_4) (DH s22_P_5 161 [0x1441130e13115b21,0x3e47e04411314b41,0x30e13b12151e0500,0x25443130e1314141,0x5222b0a2e0221331,0x50522153525000e2,0xe25e323205251e20,0x444e05001e45e05,0x6115190e1210e054,0x31021312121b0116,0xe0810b1232313131,128882958962]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5:=toC16 s22_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_n_5:9=s22_d_5.length:=by decide +kernel
def s22_P_6:List (List Nat):=[[1,2,3,4,7,8,9,10,11,12,13,14,15]]
def s22_d_6:List (List Nat):=[[w4,w0,w1,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s22_l_6:LN true s22_T 6 s22_d_6:=LF (nl:=9) (nx:=s22_x_5) (DH s22_P_6 26 [0x202070809101b0b,0xa22512131614]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T:Nat:=0x8382cfca8382cfca
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,3,19)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide +kernel
def s23_Z:List SliceD:=[(0xff00ff00ff00ff,7,[0,1,2,4],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok:∀ s∈s23_Z,SliceProp true s23_R s23_T s:=by
  unfold s23_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) s23_B s21_B s21_L (by decide +kernel),by simp⟩
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[1,3,6,7,8,9,10,11,14,15,17,23,24,25,31],[0,2,4,5,12,13,16,18,19,20,21,22,26,27,28,29,30])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM:List Nat:=[2,8,64,128,256,512,1024,2048,16384,32768,131072,8388608,16777216,33554432,2147483648]
def s23_QM:List Nat:=[1,4,16,32,4096,8192,65536,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P_7:List (List Nat):=[[0]]
def s23_d_7:List (List Nat):=[[w4,w0,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s23_l_7:LN true s23_T 7 s23_d_7:=LF (nl:=0) (nx:=[]) (DH s23_P_7 1 [7678]) s23_cfg (LevelN_nil true s23_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 8 := lowSearch s23_B s23_l_7 (by decide +kernel)

def s24_T:Nat:=0x8382c0c08382c0c0
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,16,17),(1,4,6),(2,2,6),(3,16,24),(4,1,17)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide +kernel
def s24_Z:List SliceD:=[(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x5555555555555555,6,[3,1,2,4],false),(0xaa00aa00aa00aa,4,[1,2,4],false),(0xaa00aa00aa00aa00,4,[1,2,4],false),(0xaa000000aa0000,3,[1,2],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok:∀ s∈s24_Z,SliceProp true s24_R s24_T s:=by
  unfold s24_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=8) s24_B s19_B s19_L (by decide +kernel),mkSlice (w:=16) s24_B s16_B s16_L (by decide +kernel),mkSlice (w:=0) s24_B s18_B s18_L (by decide +kernel),mkSlice (w:=0) s24_B s17_B s17_L (by decide +kernel),mkSlice (w:=1) s24_B s9_B s9_L (by decide +kernel),mkSlice (w:=9) s24_B s9_B s9_L (by decide +kernel),mkSlice (w:=17) s24_B s1_B s1_L (by decide +kernel),by simp⟩
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(3,[]),(1,[]),(2,[]),(4,[]),(3,[(2,1,2)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(2,[(2,1,2)]),(1,[(2,1,2)]),(3,[(2,1,2),(2,3,4)]),(0,[(2,1,2),(2,3,4)]),(2,[(2,1,2),(2,3,4)]),(0,[(0,1,2),(1,1,2)]),(5,[]),(6,[]),(3,[(3,1,2)]),(0,[(3,1,2)]),(2,[(3,1,2)]),(1,[(3,1,2)]),(3,[(3,1,2),(2,3,4)]),(0,[(3,1,2),(2,3,4)]),(2,[(3,1,2),(2,3,4)]),(2,[(0,1,2)]),(1,[(0,1,2)]),(2,[(0,1,2),(1,1,2)]),(1,[(0,1,2),(1,1,2)]),(2,[(1,1,2)]),(1,[(1,1,2)])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[6,7,14,15,17,23,24,25,31],[0,1,2,3,4,5,8,9,10,11,12,13,16,18,19,20,21,22,26,27,28,29,30])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM:List Nat:=[64,128,16384,32768,131072,8388608,16777216,33554432,2147483648]
def s24_QM:List Nat:=[1,2,4,8,16,32,256,512,1024,2048,4096,8192,65536,262144,524288,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 30 30 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P_3:List (List Nat):=[]
def s24_d_3:List (List Nat):=[[w4,w16,0xc3c30000c3c30000,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_3:LN true s24_T 3 s24_d_3:=LF (nl:=0) (nx:=[]) (DH s24_P_3 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3:=toC16 s24_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_3:1=s24_d_3.length:=by decide +kernel
def s24_P_4:List (List Nat):=[[30]]
def s24_d_4:List (List Nat):=[[w138,w0,w1,w77,w3],[w4,w16,w1,w77,w3],[w47,w4,w1,w77,w3],[w4,w16,w0,w74,w3],[0x5151000051510000,w0,w1,w77,w3],[w94,w4,w16,w3,w2],[w94,w4,w44,w3,w2],[0x4545000045450000,w0,w74,w1,w3],[w37,w4,w0,w74,w3],[w94,w4,w0,w3,w2],[w139,w0,w74,w1,w3],[w94,w4,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_4:LN true s24_T 4 s24_d_4:=LF (nl:=1) (nx:=s24_x_3) (DH s24_P_4 1 [0]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4:=toC16 s24_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_4:12=s24_d_4.length:=by decide +kernel
def s24_P_5:List (List Nat):=[[14,26,11,12,13,21,22,23,27,31,33,0,1,2,4,15],[16,30,32,38,39,40,41,34,35,36,37]]
def s24_d_5:List (List Nat):=[[w4,w16,w1,w44,w3,w2],[w47,w139,w0,w1,w3,w2],[w47,w4,w1,w44,w3,w2],[w37,w47,w4,w0,w3,w2],[w4,w16,w44,w3,w2],[w4,w16,w0,w44,w3,w2],[w4,w0,w74,w1,w3],[w47,w4,w0,w74,w1,w3],[w37,w47,w4,w1,w3,w2],[w47,w4,w16,w0,w3,w2],[w37,w138,w0,w1,w3,w2],[w37,w4,w0,w1,w77,w3],[w37,w4,w16,w1,w3,w2],[w37,w4,w0,w44,w3,w2],[w4,w0,w1,w77,w3]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_5:LN true s24_T 5 s24_d_5:=LF (nl:=12) (nx:=s24_x_4) (DH s24_P_5 80 [0xab5b3b4b1b10bb,0x1010ebdb88108b9b,0x8ba55fb5109b0188,0xbb76a2b5ab766776,0x6b5b3b4b1ba00b7b,0xb200900b432b926b,57463499625004]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5:=toC16 s24_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_5:15=s24_d_5.length:=by decide +kernel
def s24_P_6:List (List Nat):=[[4,7,6,10,20,25,5,17,29,1,24,28,32,39,42,43],[8,9,18,19,30,33,34,35,38,31,36,37,40,41,44]]
def s24_d_6:List (List Nat):=[[w47,w4,w0,w1,w3,w2],[w37,w4,w0,w1,w3,w2],[w4,w0,w1,w44,w3,w2],[w4,w16,w0,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_6:LN true s24_T 6 s24_d_6:=LF (nl:=15) (nx:=s24_x_5) (DH s24_P_6 135 [0x22b11b0e70e0eb7,0xb40c2e4008b0e17b,0xb7bdbab1b2b4477f,0x60e01c6448b7b448,0x6b0e25b014b23b0e,0x3b33663c32c2e300,0xe36b5b6b5bdbab4b,0xbb9bcb880b109091,0xb14b60b11b71b4b,0x2090912e8010b2e1,0x502a2e272b63b55a,0x55a22b3bbb9bcb1e,124322]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6:=toC16 s24_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_n_6:4=s24_d_6.length:=by decide +kernel
def s24_P_7:List (List Nat):=[[1,2,0,3,30,31,32,33]]
def s24_d_7:List (List Nat):=[[w4,w0,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s24_l_7:LN true s24_T 7 s24_d_7:=LF (nl:=4) (nx:=s24_x_6) (DH s24_P_7 17 [0xe132e24567101fe0,2115186209]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T:Nat:=0x2ac808002ac808
def s25_R:List Nat:=[0,1,2,3,4]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,6,14),(4,1,17)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide +kernel
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xcccccccccccccccc,5,[0,3,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false),(0xff00ff00ff00ff,4,[0,4,1,2],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xaa00aa00aa00aa,3,[4,1,2],false),(0xcccc0000cccc,3,[3,0,2],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok:∀ s∈s25_Z,SliceProp true s25_R s25_T s:=by
  unfold s25_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s25_B s20_B s20_L (by decide +kernel),mkSlice (w:=4) s25_B s17_B s17_L (by decide +kernel),mkSlice (w:=2) s25_B s14_B s14_L (by decide +kernel),mkSlice (w:=0) s25_B s11_B s11_L (by decide +kernel),mkSlice (w:=0) s25_B s11_B s11_L (by decide +kernel),mkSlice (w:=5) s25_B s8_B s8_L (by decide +kernel),mkSlice (w:=1) s25_B s2_B s2_L (by decide +kernel),mkSlice (w:=2) s25_B s3_B s3_L (by decide +kernel),by simp⟩
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1)]),(7,[]),(0,[(0,0,1),(2,0,3)]),(5,[]),(2,[(2,0,2)]),(2,[(2,1,3)]),(0,[(0,0,1),(1,2,4)]),(0,[(2,0,3)]),(4,[]),(1,[(2,1,3)]),(6,[]),(0,[(1,2,3)]),(1,[(2,2,3)]),(0,[(2,0,2)]),(0,[(2,0,2),(1,3,4)]),(0,[(3,2,3)]),(1,[(3,2,3)]),(0,[(0,0,3)]),(1,[(0,2,3)]),(1,[(0,2,3),(2,0,4)]),(1,[(1,2,3)]),(1,[(1,2,3),(0,1,4)])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[3,11,14,15,17,19,21],[0,1,2,4,5,6,7,8,9,10,12,13,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM:List Nat:=[8,2048,16384,32768,131072,524288,2097152]
def s25_QM:List Nat:=[1,2,4,16,32,64,128,256,512,1024,4096,8192,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 26 26 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P_3:List (List Nat):=[]
def s25_d_3:List (List Nat):=[[w62,w0,w149,w2],[w60,w128,w4,w16],[w60,w62,w3,w100]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_3:LN true s25_T 3 s25_d_3:=LF (nl:=0) (nx:=[]) (DH s25_P_3 0 []) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3:=toC16 s25_d_3
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_3:3=s25_d_3.length:=by decide +kernel
def s25_P_4:List (List Nat):=[[28,26,27]]
def s25_d_4:List (List Nat):=[[w60,w62,w16,w3,w2],[w62,w110,w0,w3,w2],[w60,w4,w16,w3,w78],[w128,w4,w16,w0,w2],[w60,w4,w16,w3,w100],[w4,w16,w0,w149,w2],[w62,w0,w3,w2,w100]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_4:LN true s25_T 4 s25_d_4:=LF (nl:=3) (nx:=s25_x_3) (DH s25_P_4 7 [16850976]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4:=toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4:7=s25_d_4.length:=by decide +kernel
def s25_P_5:List (List Nat):=[[5,9,2,6,3,1,14,28,4,7,18,26,27,30,32,8],[10,12,23,25,29,31]]
def s25_d_5:List (List Nat):=[[w4,w16,w0,w3,w2,w100],[w4,w16,w0,w3,0xffc0ffc0ffc0ffc0,w2],[w4,w16,w0,w3,w2,w78],[w4,w0,w1,w3,w152],[w54,w4,w0,w1,w3,w120],[w62,w16,w0,w3,w2],[w4,0xcccc00cccccc00cc,w0,w1,w3,w2],[w60,w4,w0,w1,w3,w78],[w54,w4,w0,w1,w3,w152],[w103,w4,w16,w0,w3,w2],[w110,w4,w16,w0,w3,w2],[876173328588,w4,w0,w1,w3,w2],[w4,0xcccccc00cccccc00,w0,w1,w3,w2],[0xaaaaaa00aaaaaa,w0,w1,w3,w2],[0xcccccc00cccccc,w4,w1,w3,w2],[w4,w0,w1,w3,0xffccff00ffccff00,w2],[w14,w4,w0,w3,w2],[w60,w4,w16,w3,w2],[w60,w54,w4,w1,w3,w2],[w4,w143,w0,w1,w3,w78],[w4,w0,w1,w3,w2,0xffffcc00ffffcc00],[w4,w0,w1,w3,w120],[w4,w0,w1,w3,w2,w120]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_5:LN true s25_T 5 s25_d_5:=LF (nl:=7) (nx:=s25_x_4) (DH s25_P_5 66 [0x4e075b9bab522b3b,0xb4b43b1b4948948,0xb6b1e08b11b11721,0x22553361e0664e07,0xaa210e0702b330b3,4113]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5:=toC16 s25_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_5:23=s25_d_5.length:=by decide +kernel
def s25_P_6:List (List Nat):=[[5,12,2,4,14,1,3,15,11,17,24,20,9,21,37,0],[28,33,35,43,44,45,13,16,19,22,26,27,29,30,31,32],[34,36,38,39,40,41,42,46,47,48]]
def s25_d_6:List (List Nat):=[[w55,w4,w0,w1,w3,w2],[w103,w4,w0,w1,w3,w2],[w4,w0,w1,w6,w3,w2],[w60,w4,w0,w1,w3,w2],[w4,w143,w0,w1,w3,w2],[w54,w4,w0,w1,w3,w2],[w4,w40,w0,w1,w3,w2],[w4,w0,w1,w3,w2,w78],[w4,w16,w0,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_6:LN true s25_T 6 s25_d_6:=LF (nl:=23) (nx:=s25_x_5) (DH s25_P_6 225 [0x700b00b2e0db04b0,0x1414101000b0b5e0,0xe4170e161514c11b,0x4000e11b1bcb7b0,0xc0022e04008c044b,0xeb40bc065053e09,0x506201e80e04004,0x8bbb288282203b01,0xb2b006b0e209b0e2,0x10ac06050e02b002,0x26556211e90ab5e0,0x91c05c3bdcec2c02,0x41441009b1e21229,0x1cc0e1615121412,0xbaba5b3e701e10e2,0xe01011ea03b07c6,0xc60e5ce33c1e311,0x20e020206fb06c6,2069561483]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6:=toC16 s25_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_6:9=s25_d_6.length:=by decide +kernel
def s25_P_7:List (List Nat):=[[0,1,2,26,27,28,29,30,31,32,33,34]]
def s25_d_7:List (List Nat):=[[w4,w0,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s25_l_7:LN true s25_T 7 s25_d_7:=LF (nl:=9) (nx:=s25_x_6) (DH s25_P_7 19 [0x262728291e10b1ee,55203297]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T:Nat:=0x803fcc0c803fcc0c
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,30,31),(1,0,2),(2,2,6),(3,6,14),(4,0,16)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide +kernel
def s26_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok:∀ s∈s26_Z,SliceProp true s26_R s26_T s:=by
  unfold s26_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s26_B s22_B s22_L (by decide +kernel),by simp⟩
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[2,3,10,11,14,15,16,17,18,19,20,21,31],[0,1,4,5,6,7,8,9,12,13,22,23,24,25,26,27,28,29,30])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM:List Nat:=[4,8,1024,2048,16384,32768,65536,131072,262144,524288,1048576,2097152,2147483648]
def s26_QM:List Nat:=[1,2,16,32,64,128,256,512,4096,8192,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P_7:List (List Nat):=[[0]]
def s26_d_7:List (List Nat):=[[w4,w0,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s26_l_7:LN true s26_T 7 s26_d_7:=LF (nl:=0) (nx:=[]) (DH s26_P_7 1 [8702]) s26_cfg (LevelN_nil true s26_T 6) rfl rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T:Nat:=0x802ac808802ac808
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,3,7),(3,6,14),(4,1,17)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide +kernel
def s27_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0xcccccccccccccccc,7,[0,3,2,4],false),(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xff00ff00ff00ff00,5,[1,0,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,4,3],false),(0xffff0000ffff,4,[1,3,0,2],false),(0xff00ff00ff00ff,4,[0,4,1,2],false),(0xaaaa0000aaaa0000,4,[3,1,2],true),(0xcc00cc00cc00cc00,4,[0,2,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0xf0f00000f0f00000,4,[0,1,3],false),(0xcccc0000cccc,3,[3,0,2],false),(0xa0a00000a0a00000,3,[1,3],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok:∀ s∈s27_Z,SliceProp true s27_R s27_T s:=by
  unfold s27_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=1) s27_B s22_B s22_L (by decide +kernel),mkSlice (w:=2) s27_B s21_B s21_L (by decide +kernel),mkSlice (w:=4) s27_B s18_B s18_L (by decide +kernel),mkSlice (w:=8) s27_B s13_B s13_L (by decide +kernel),mkSlice (w:=16) s27_B s15_B s15_L (by decide +kernel),mkSlice (w:=0) s27_B s11_B s11_L (by decide +kernel),mkSlice (w:=0) s27_B s12_B s12_L (by decide +kernel),mkSlice (w:=0) s27_B s11_B s11_L (by decide +kernel),mkSlice (w:=17) s27_B s10_B s10_L (by decide +kernel),mkSlice (w:=10) s27_B s4_B s4_L (by decide +kernel),mkSlice (w:=5) s27_B s9_B s9_L (by decide +kernel),mkSlice (w:=18) s27_B s5_B s5_L (by decide +kernel),mkSlice (w:=20) s27_B s5_B s5_L (by decide +kernel),mkSlice (w:=2) s27_B s3_B s3_L (by decide +kernel),mkSlice (w:=21) s27_B s1_B s1_L (by decide +kernel),by simp⟩
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(4,[]),(8,[]),(11,[]),(3,[]),(5,[]),(10,[]),(12,[]),(0,[(0,2,3)]),(0,[(2,1,2)]),(9,[]),(14,[]),(0,[(3,2,3)]),(0,[(0,1,2)]),(1,[(0,1,2)]),(7,[]),(6,[]),(13,[]),(1,[(0,1,3),(0,1,2)]),(1,[(0,2,3)]),(1,[(0,1,3)]),(1,[(0,1,3),(2,2,4)])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[3,11,14,15,17,19,21,31],[0,1,2,4,5,6,7,8,9,10,12,13,16,18,20,22,23,24,25,26,27,28,29,30])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM:List Nat:=[8,2048,16384,32768,131072,524288,2097152,2147483648]
def s27_QM:List Nat:=[1,2,4,16,32,64,128,256,512,1024,4096,8192,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 24 24 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P_6:List (List Nat):=[[13,7,4,5,12,6,9,17,18,2,19,1,20,3,8,23]]
def s27_d_6:List (List Nat):=[[w133,w4,w0,w33,w1,w3,w2],[w133,w4,w0,w1,w3,w2],[w4,w0,w1,w3,w87,w2],[w4,w0,0xf000f0f0f000f0f0,w1,w3,w2],[0xaaaa0a0aaaaa0a0a,w0,w1,w3,w2],[w71,w4,w0,w1,w6,w2],[w4,w0,w33,w1,w6,w2],[w14,w4,w0,w1,w6,w3,w2],[w14,w4,w0,w1,w3,w2],[w55,w4,w0,w33,w1,w2],[w4,w0,w1,0xff000f00ff000f00,w3,w2],[w4,w0,w34,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_6:LN true s27_T 6 s27_d_6:=LF (nl:=0) (nx:=[]) (DH s27_P_6 183 [0xe0a8a81e0711592b,0x44e080e080a0e085,0x10010448e0401e40,0x10100e101140b101,0x1e27e3de20110010,0x66565455e23b13b1,0x3e05566466460e05,0x76e071b001b1b7,0x1010176152b90707,0x101010100e14b10b,0x40e054e0101010e0,0x15e35e20e050400e,0xb10010015e211919,68955410848]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
def s27_x_6:=toC16 s27_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_6:12=s27_d_6.length:=by decide +kernel
def s27_P_7:List (List Nat):=[[6,4,3,13,5,9,12,10,15,2,22,16,11,14,21,17],[35,7,29,30,33,0,24,25,26,27,28,31,32,34]]
def s27_d_7:List (List Nat):=[[w4,w0,w1,w3,w2,w78],[w4,w0,w1,w6,w3,w2],[0xf0f00000f0f0,w4,w0,w1,w3,w2],[w55,w4,w0,w1,w3,w2],[w4,w0,w41,w1,w3,w2],[w103,w4,w0,w1,w3,w2],[w71,w4,w0,w1,w3,w2],[w4,w0,w33,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_7:LN true s27_T 7 s27_d_7:=LF (nl:=12) (nx:=s27_x_6) (DH s27_P_7 274 [0xe142e1417e408fe1,0x10152e152e11e042,0x8fea08fe71e103e,0x8b4b551c0c555b4b,0xe5050e05e57b05,0xe2fb11e2ab11e20,0xc0e200e292240e24,0x27e41e212be10e22,0xb0e02e292e21e91e,0xe060e060e02b0e02,0x2b1e672e0eb0e050,0xe0603e61e2b1e01e,0x3e01e51e09b03e61,0x3b33b2e33b09fe35,0xe35b5e31e3b1e3,0xe210e210e202fe3,0x72250e250e240e24,0xe27e41e212be10e2,0x1b0e0206e21e542,0x90060e060e01b0e,0x1b05e1bdb0e023e,0x1e61e03e61e1b1e,0xfe81e07b01e9092e,0xb6b1e90904fe0b0a,0xe901e9cbbb26b255,665804387507]) s27_cfg s27_l_6 s27_n_6 rfl (by decide +kernel)
def s27_x_7:=toC16 s27_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_n_7:8=s27_d_7.length:=by decide +kernel
def s27_P_8:List (List Nat):=[[0,1,2,24,25,26,27,28,29,30,31]]
def s27_d_8:List (List Nat):=[[w4,w0,w1,w3,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem s27_l_8:LN true s27_T 8 s27_d_8:=LF (nl:=8) (nx:=s27_x_7) (DH s27_P_8 15 [0x8342527292abe1ee,6]) s27_cfg s27_l_7 s27_n_7 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def stop_T:Nat:=0xcf0e000000eee0e0
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,17,25),(4,1,17),(5,5,37)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide +kernel
def stop_Z:List SliceD:=[(0x5555555555555555,9,[1,4,3,5,2],false),(0xaaaaaaaaaaaaaaaa,8,[1,4,3,5,2],false),(0xffff0000ffff0000,8,[1,5,3,0,2],false),(0xff00ff00ff00ff00,8,[1,4,5,0,2],false),(0x3333333333333333,8,[0,4,3,5,2],false),(0x4444444444444444,7,[4,3,5,2],false),(0x8888888888888888,7,[4,3,5,2],false),(0x5555000055550000,7,[1,5,3,2],false),(0xf0f00000f0f00000,6,[1,3,5,0],false),(0xf000f000f000f000,6,[1,4,5,0],false),(0xaa00aa00aa00aa00,6,[1,4,5,2],false),(0x2222222222222222,6,[4,3,5,2],false),(0x3300330033003300,6,[0,4,5,2],false),(858993459,4,[0,2,4,3],false),(0xa000a000a000a000,4,[4,5,1],true),(0xa0a00000a0a00000,4,[3,5,1],true),(0x5050000050500000,4,[1,3,5],false),(0x5555000000000000,4,[1,3,2],false),(9570295239278626,3,[4,2,5],false),(0x505000005050000,3,[5,1,3],false),(0x303000003030000,3,[5,0,3],false),(2290649224,3,[2,4,3],false),(0x44004400440044,3,[4,2,5],false),(0x4000400040004000,3,[4,5],true),(0x8080000080800000,3,[3,5],true)]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok:∀ s∈stop_Z,SliceProp true stop_R stop_T s:=by
  unfold stop_Z;simp only [List.forall_mem_cons]
  exact ⟨mkSlice (w:=0) stop_B s27_B s27_L (by decide +kernel),mkSlice (w:=1) stop_B s26_B s26_L (by decide +kernel),mkSlice (w:=16) stop_B s23_B s23_L (by decide +kernel),mkSlice (w:=8) stop_B s24_B s24_L (by decide +kernel),mkSlice (w:=0) stop_B s25_B s25_L (by decide +kernel),mkSlice (w:=2) stop_B s22_B s22_L (by decide +kernel),mkSlice (w:=3) stop_B s22_B s22_L (by decide +kernel),mkSlice (w:=16) stop_B s21_B s21_L (by decide +kernel),mkSlice (w:=20) stop_B s16_B s16_L (by decide +kernel),mkSlice (w:=12) stop_B s16_B s16_L (by decide +kernel),mkSlice (w:=9) stop_B s19_B s19_L (by decide +kernel),mkSlice (w:=1) stop_B s20_B s20_L (by decide +kernel),mkSlice (w:=8) stop_B s17_B s17_L (by decide +kernel),mkSlice (w:=0) stop_B s11_B s11_L (by decide +kernel),mkSlice (w:=13) stop_B s6_B s6_L (by decide +kernel),mkSlice (w:=21) stop_B s6_B s6_L (by decide +kernel),mkSlice (w:=20) stop_B s5_B s5_L (by decide +kernel),mkSlice (w:=48) stop_B s4_B s4_L (by decide +kernel),mkSlice (w:=1) stop_B s2_B s2_L (by decide +kernel),mkSlice (w:=16) stop_B s3_B s3_L (by decide +kernel),mkSlice (w:=16) stop_B s3_B s3_L (by decide +kernel),mkSlice (w:=3) stop_B s2_B s2_L (by decide +kernel),mkSlice (w:=2) stop_B s2_B s2_L (by decide +kernel),mkSlice (w:=14) stop_B s1_B s1_L (by decide +kernel),mkSlice (w:=23) stop_B s1_B s1_L (by decide +kernel),by simp⟩
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(4,[]),(5,[]),(3,[]),(2,[]),(7,[]),(12,[]),(8,[]),(5,[(2,0,1)]),(14,[]),(17,[]),(15,[]),(19,[]),(20,[]),(23,[]),(9,[]),(7,[(0,1,3)]),(10,[]),(4,[(0,1,2)]),(5,[(0,0,1)]),(4,[(2,1,4),(0,1,2)]),(2,[(0,1,2),(0,1,4)]),(7,[(0,1,2),(0,1,3)]),(7,[(2,0,2),(0,1,2),(0,1,3)]),(7,[(2,0,2),(0,1,3)]),(7,[(3,2,3)]),(8,[(0,1,2)]),(8,[(2,1,2)]),(4,[(2,1,4),(0,1,2),(2,0,6)]),(24,[]),(11,[(2,0,3),(0,0,1)]),(7,[(0,1,2)]),(10,[(2,1,2)]),(10,[(1,1,2)]),(3,[(2,1,2)]),(8,[(3,1,2)]),(3,[(3,1,2)]),(7,[(2,1,2)]),(3,[(0,1,2)]),(3,[(0,1,2),(1,1,2)]),(8,[(0,1,2),(1,1,2)]),(3,[(1,1,2)]),(8,[(1,1,2)]),(4,[(0,1,2),(2,0,5)]),(18,[]),(7,[(2,0,2)]),(5,[(0,0,1),(2,2,4)]),(4,[(0,1,2),(2,3,5),(2,0,5)]),(10,[(3,1,2)]),(7,[(2,0,2),(2,1,2)]),(22,[]),(7,[(2,0,2),(0,1,2)]),(1,[(0,1,2),(1,3,5)]),(5,[(0,0,1),(2,3,4)]),(4,[(0,1,2),(2,3,5)]),(7,[(0,1,2),(2,0,4)]),(4,[(0,1,2),(1,3,5)]),(5,[(0,0,1),(1,2,4)]),(6,[(0,0,1)]),(11,[(0,0,1)]),(16,[]),(7,[(0,1,3),(2,2,4)]),(6,[(0,0,1),(1,2,4)]),(9,[(0,1,2)]),(9,[(3,1,2)]),(3,[(2,1,2),(2,4,5)]),(9,[(2,1,2)]),(7,[(3,2,3),(2,1,4)]),(2,[(2,1,2),(0,1,2)]),(1,[(0,1,2),(2,3,5)]),(7,[(0,2,3)]),(7,[(0,2,3),(2,1,4)]),(9,[(1,1,2)]),(7,[(0,1,2),(0,1,3),(1,2,5)]),(9,[(0,1,2),(1,1,2)]),(2,[(0,1,4),(2,2,5),(0,1,2)]),(7,[(0,1,3),(1,2,4)]),(5,[(3,2,3)]),(4,[(3,3,4)]),(0,[(0,3,4)]),(13,[]),(21,[]),(12,[(3,2,3)]),(5,[(2,1,2)]),(12,[(0,2,3)]),(12,[(0,2,3),(2,0,4)]),(12,[(0,1,2)]),(5,[(2,1,2),(2,0,4)]),(5,[(2,0,2)]),(4,[(2,1,3)]),(4,[(2,1,3),(2,4,5)]),(5,[(2,0,2),(2,3,4)]),(10,[(2,1,2),(2,3,4)]),(4,[(2,1,3),(1,4,5)]),(12,[(0,0,3)]),(4,[(2,1,4)]),(4,[(2,3,4)]),(4,[(0,1,4)]),(4,[(0,3,4)]),(5,[(0,2,3)]),(4,[(0,3,4),(2,0,5)]),(4,[(0,3,4),(2,2,5)]),(4,[(0,3,4),(2,1,5)]),(5,[(0,1,2)]),(12,[(2,0,2)]),(5,[(0,1,2),(2,3,4)]),(5,[(0,1,2),(2,0,4)]),(12,[(2,1,2)]),(4,[(0,1,3)]),(5,[(0,0,2)]),(4,[(1,3,4)]),(0,[(3,3,4)]),(0,[(3,3,4),(0,2,3)]),(0,[(3,3,4),(2,2,5)]),(1,[(3,3,4)]),(0,[(2,2,3)]),(0,[(2,2,3),(0,3,4)]),(0,[(2,2,3),(2,4,5)]),(1,[(2,1,3),(2,4,5)]),(11,[(2,0,2),(2,3,4)]),(7,[(2,1,3)]),(3,[(2,1,2),(0,1,2)]),(1,[(2,1,3)]),(1,[]),(0,[(2,2,4)]),(0,[(2,2,4),(2,3,5)]),(0,[(2,3,4)]),(0,[(0,2,4)]),(0,[(0,3,4),(0,2,5)]),(0,[(0,3,4),(2,2,5)]),(0,[(0,3,4),(0,2,3)]),(1,[(0,3,4)]),(1,[(0,1,3)]),(0,[(0,2,3)]),(0,[(0,2,3),(2,4,5)]),(0,[(1,3,4)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[5,6,7,13,14,15,17,18,19,21,22,23,49,50,51,56,57,58,59,62,63],[0,1,2,3,4,8,9,10,11,12,16,20,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,52,53,54,55,60,61])
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM:List Nat:=[32,64,128,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,562949953421312,0x4000000000000,0x8000000000000,72057594037927936,0x200000000000000,0x400000000000000,0x800000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,256,512,1024,2048,4096,65536,1048576,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,0x800000000000,281474976710656,4503599627370496,9007199254740992,0x40000000000000,0x80000000000000,0x1000000000000000,0x2000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 136 136 8796093022207 21 43 8796093022208 (ofL [8796093022209,67108864,4503599627371008,34359738368,262144,17592186044418,134217728,9007199254742016,68719476736,524288,35184372088836,268435456,18014398509484032,137438953472,1048576]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P_4:List (List Nat):=[[9,23]]
def stop_d_4:List (List Nat):=[[0xfafafaffaaaaaa,w0,w1,w18,w2],[w14,w0,w7,w11,w31],[w12,w22,w15,w0,w10],[w22,w15,w0,w43,w5],[w89,w0,w1,w9,w2],[w29,w0,w1,w6,w31],[w13,w29,w0,w1,w6],[0xfa00faffaaaaaa,w0,w1,w18,w2],[w89,w0,w1,w10,w2]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_4:LN true stop_T 4 stop_d_4:=LF (nl:=0) (nx:=[]) (DH stop_P_4 2 [1]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4:=toC16 stop_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_4:9=stop_d_4.length:=by decide +kernel
def stop_P_5:List (List Nat):=[[9,10,137,138,140,141,142,144,22,139,5,7,12,29,74,0],[11,23,24,40,136,143]]
def stop_d_5:List (List Nat):=[[w0,w1,w10,w11,w18,w2],[w12,w15,w0,w10,w6,w11],[w29,w0,w1,w10,w6,w2],[0xf000f0ff000000,w4,w0,w1,w18,w2],[w0,w1,w9,w18,w99,w2],[w12,w13,w0,w1,w6,w25],[w0,0xe0eee0ee00eee0ee,w26,w3,w2,w5],[w15,w0,w42,w6,w11,w5],[w29,w0,w1,w3,w31,w2],[w15,w0,w38,w6,w11,w5],[w0,w1,w6,w53,w25,w5],[w109,w4,w0,w6,w46,w5],[w39,w15,w0,w6,w11,w5],[w90,w4,w0,w1,w3,w2],[w72,w0,w1,w6,w11,w5],[w0,w8,w1,w9,w18,w2],[w22,w0,w7,w1,w9,w2],[w81,w15,w4,w0,w1,w6],[w15,w0,w8,w6,w43,w5],[w21,w29,w0,w1,w6,w2],[w29,w0,w1,w6,w9,w2],[w89,w0,w1,w3,w2,w5],[w108,w19,w0,w1,w6,w5],[w22,w0,w1,w3,w59,w5],[w13,w0,w7,w1,w6,w25],[w0,w1,w9,w25,w18,w2],[0xa0aaa0aa00aaa0aa,w140,w26,w3,w2,w5],[w48,w0,w26,w3,w2,w5],[w12,w22,w15,w0,w6,w5],[w22,w0,w1,w6,w59,w5],[w23,w15,w4,w0,w38,w6],[w12,w22,w0,w1,w10,w2],[w23,w29,w0,w1,w3,w2],[w13,w29,w0,w1,w3,w2],[w0,w8,w7,w1,w6,w31],[w90,w4,w0,w1,w10,w2],[w13,w4,w0,w38,w1,w6],[w23,w29,w0,w1,w6,w2],[w39,w13,w4,w0,w7,w6],[w14,w0,w1,w11,w31,w5],[w14,w19,w0,w6,w11,w5],[w19,w4,w0,w1,w10,w18],[w13,w0,w7,w1,w6,w45],[w14,w109,w0,w6,w11,w5],[w13,w4,w0,w1,w6,w43],[w12,w13,w0,w1,w6,w45],[w4,w0,w38,w1,w6,w31],[w49,w4,w0,w1,w6,w31],[w0,w1,w24,w9,w18,w2],[w0,w1,w10,w45,w18,w2],[w12,w13,w0,w1,w6,w11],[w12,w15,w0,w10,w6,w45],[w0,w8,w1,w10,w18,w2],[w13,w4,w0,w1,w98,w6],[w29,w0,w1,w35,w3,w2],[w22,w17,w15,w0,w1,w5],[w105,w15,w0,w1,w6,w5],[w90,w4,w0,w1,w18,w2],[w13,w4,w0,w1,w10,w18],[w13,w4,w0,w68,w7,w6],[w72,w0,w42,w6,w11,w5],[w13,w4,w0,w63,w1,w6],[w15,w4,w0,w10,w98,w6],[w70,w29,w0,w1,w3,w2],[w23,w14,w0,w7,w11,w2],[w0,w1,w6,w53,w45,w5],[w15,w0,w115,w1,w6,w5],[w0,w1,w10,w18,w99,w2],[w104,w22,w15,w0,w6,w5],[w14,w4,w0,w7,w6,w31],[w14,w13,w4,w0,w7,w6],[w13,w0,w7,w1,w24,w6],[w0,w7,w1,w6,w11,w31],[w0,w7,w1,w24,w6,w31],[w49,w13,w4,w0,w1,w6],[w22,w15,w0,w1,w10,w5],[w0,w1,w46,w11,w2,w27],[w22,w19,w0,w1,w6,w5],[w0,w1,w6,w53,w11,w5],[w0,w1,w9,w11,w18,w2],[w90,w4,w0,w1,w6,w2],[w13,w0,w8,w7,w1,w6],[w0,w1,w24,w10,w18,w2],[w22,w0,w1,w43,w2,w5],[w22,w0,w7,w1,w10,w2],[w22,w0,w1,w18,w2,w5],[w89,w0,w1,w6,w2,w5],[w12,w22,w0,w1,w9,w2],[w22,w14,w15,w0,w6,w5],[w0,w1,w6,0xff0e0e0effeeeeee,w2,w5],[w21,w14,w0,w7,w11,w2],[w12,w15,w0,w8,w10,w6],[w131,w29,w0,w1,w6,w5],[w28,w13,w4,w0,w7,w6],[w13,w4,w0,w1,w6,w18],[w4,w0,w1,w6,w18,w31],[w22,w19,w0,w1,w3,w5],[w15,w0,w6,w43,w11,w5],[w12,w13,w0,w8,w1,w6],[w13,w0,w7,w1,w6,w11],[w15,w4,w0,w10,w6,w43],[w39,w15,w0,w6,w45,w5],[w15,w4,w0,w38,w10,w6]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_5:LN true stop_T 5 stop_d_5:=LF (nl:=9) (nx:=stop_x_4) (DH stop_P_5 76 [0x50900445ab3b6718,0x313197b102b44b64,0xb3ba078021505600,0x30201211b09b20b8,0x1b07a06b079605b1,0xb0e02b03820]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5:=toC16 stop_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_5:103=stop_d_5.length:=by decide +kernel
def stop_P_6:List (List Nat):=[[10,44,9,14,29,13,12,11,50,7,5,73,3,46,28,40],[26,80,19,27,81,22,6,47,210,74,0,2,4,49,85,170],[183,217,234,17,32,55,64,137,141,150,160,168,175,186,200,205],[206,207,208,209,214,226,227,229,235,236,238,16,21,30,33,35],[42,48,51,63,136,143,145,146,148,149,151,152,153,154,155,156],[157,164,166,167,172,174,176,177,178,180,181,182,184,187,188,191],[195,197,201,211,212,215,216,218,220,222,223,224,230,231,233,237],[1,119,138,140,144,147,158,159,161,163,165,169,173,179,185,189],[190,192,194,196,198,199,202,203,204,213,219,221,228,232,24,31],[39,52,61,75,91,93,139,142,162,171,193,225]]
def stop_d_6_0:List (List Nat):=[[w132,w0,w1,w3,w2,w5],[w17,w81,w4,w0,w1,w6,w2],[w13,w0,w1,w6,w45,w5],[w17,0xffffffff00ff00,w4,w0,w1,w6,w2],[w21,w4,w0,w38,w1,w6,w2],[w4,w0,w38,w1,w6,w9,w2],[w105,w0,w1,w3,w2,w5],[w4,w0,w1,w6,w43,w9,w2],[w0,w1,w43,w3,w11,w2,w5],[w126,w0,w1,w3,w2,w5],[w0,w38,w1,w3,w11,w2,w5],[w39,w0,w1,w3,w11,w2,w5],[w0,w8,w7,w1,w35,w3,w2],[w23,w4,w0,w38,w1,w3,w2],[w17,w81,w4,w0,w1,w3,w2],[w15,w0,w1,w10,w6,w45,w5],[w72,w4,w0,w42,w6,w3,w5],[w105,w0,w1,w6,w2,w5],[w0,w8,w1,w43,w3,w2,w5],[w4,w0,w38,w1,w10,w3,w2],[w4,w0,w63,w1,w10,w6,w2],[w0,w1,w6,w18,w99,w2,w5],[w4,w0,w1,w58,w6,w5],[w0,w8,w1,w58,w3,w2,w5],[w32,w19,w4,w0,w1,w6,w5],[w4,w0,w1,w10,w98,w6,w2],[w81,w4,w0,w1,w3,w2],[w19,w4,w0,w1,w6,w18,w5],[w13,w4,w0,w7,w1,w10,w6],[w4,w0,w7,w1,w10,w18,w2],[w4,w0,w1,w10,w18,w2],[w39,w13,w4,w0,w1,w6,w5],[w39,w4,w0,w7,w10,w6,w2],[w39,w0,w1,w6,w45,w2,w5],[w4,w0,w1,w10,w6,w53,w5],[w0,w26,w9,w3,w25,w2,w5],[0xe0eeeeeeeeeeeee,w0,w1,w3,w2,w5],[w0,w1,w85,w6,w2,w5,w102],[w23,w0,w8,w7,w1,w6,w2],[w20,w29,w0,w1,w3,w2],[w12,w0,w8,w1,w10,w6,w2],[0xeee0eeeeeeeeeee,w0,w1,w3,w2,w5],[w19,w4,w0,w1,w6,w9,w5],[w14,w4,w0,w7,w6,w9,w2],[w19,w0,w1,w6,w3,w11,w5],[w15,w0,w1,w6,w11,w5,w27],[w13,w4,w0,w7,w1,w6],[w61,w4,w0,w7,w1,w10,w2],[w21,w49,w4,w0,w1,w6,w2],[w0,w63,w1,w6,w11,w2,w5],[w0,w1,w6,w11,w31,w5],[w4,w0,w7,w1,w6,w31],[w32,w4,w0,w7,w1,w35,w2],[w12,w0,w1,w10,w6,w45,w2],[w0,w7,w1,w24,w6,w9,w2],[w0,w1,w3,w11,w18,w2,w5],[w13,w0,w1,w6,w11,w5],[w0,w1,w58,w24,w3,w2,w5],[w12,w0,w8,w41,w9,w3,w2],[w17,w15,w0,w8,w1,w6,w5],[w0,w63,w1,w3,w11,w2,w5],[w4,w0,w7,w1,w58,w9,w2],[w21,w19,w4,w0,w7,w1,w6],[w22,w0,w1,w10,w2,w5],[w0,w8,w1,w6,w18,w2,w5],[w22,w14,w0,w1,w6,w2,w5],[w48,w13,w0,w1,w3,w2,w5],[w48,w0,w41,w1,w3,w2,w5],[w80,w0,w8,w1,w3,w2,w5],[w131,w29,w0,w1,w3,w2,w5],[w0,w34,w1,w11,w2,w5,w27],[w21,w29,w0,w7,w1,w3,w2],[w28,w13,w4,w0,w7,w3,w2],[w19,w0,w8,w1,w6,w3,w5],[w12,w0,w8,w1,w35,w3,w2],[w0,w7,w1,w6,w9,w11,w2],[w13,w4,w0,w68,w7,w3,w2],[w4,w0,w1,w10,w6,w43,w2],[w19,w0,w8,w1,w6,w5],[w19,w0,w1,w6,w11,w5],[w55,w29,w0,w1,w2,w5],[w0,w7,w1,w24,w35,w3,w2],[w29,w0,w1,w3,w30,w2],[w29,w32,w0,w1,w3,w2,w5],[w0,w1,w6,w3,w11,w59,w5],[w12,w13,w4,w0,w1,w6],[w23,w0,w8,w7,w1,w3,w2],[w0,w115,w1,w3,w2,w5],[w17,w15,w4,w0,w38,w6,w5],[w0,w8,w76,w35,w3,w2,w5],[w79,w13,w4,w0,w1,w6,w5],[w12,w22,w0,w1,w6,w2,w5],[w13,w0,w7,w1,w24,w3,w2],[w0,w7,w1,w6,w9,w25,w2],[w12,w22,w0,w1,w3,w2,w5],[w23,w15,w0,w8,w1,w6,w5],[w4,w0,w1,w6,w9,w18,w2],[w29,w0,w1,w6,w3,w2,w5],[w12,w15,w0,w8,w6,w5],[w14,w15,w0,w8,w6,w5],[w56,w0,w1,w6,w11,w2,w5],[w92,w0,w24,w3,w2,w5],[w0,w7,w1,w10,w6,w45,w2],[w0,w8,w42,w3,w2,w5],[w19,w4,w0,w7,w1,w10,w6],[w19,w4,w0,w1,w58,w3,w5],[w12,w13,w4,w0,w1,w10,w6],[w12,w48,w0,w1,w3,w2,w5],[w12,w0,w1,w10,w3,w11,w2],[w15,w4,w0,w1,w10,w6,w27],[w0,w8,w7,w1,w6,w9,w2],[w50,w4,0xcfcccfccffcccfcc,w26,w3,w2,w5],[w0,w8,w26,w9,w3,w2,w5],[w70,w0,w8,w7,w1,w3,w2],[w4,w0,w1,w10,w98,w3,w2],[w20,w48,w0,w1,w3,w2,w5],[w22,w17,w0,w1,w3,w2,w5],[w13,w4,w0,w1,w3,w53,w5],[w23,w0,w7,w1,w6,w11,w2],[w23,w14,w4,w0,w7,w3,w2],[w72,w4,w0,w1,w6,w5],[w4,w0,w1,w3,w46,w2,w27],[w12,w0,w8,w1,w10,w3,w2],[w22,w17,w0,w1,w6,w2,w5],[w0,w33,w1,w11,w2,w5,w27],[w61,w19,w4,w0,w1,w6,w5],[0xe0e0000eeeeeeee,w0,w1,w3,w2,w5],[w28,w0,w1,w6,w25,w2,w5],[w28,w4,w0,w7,w6,w9,w2],[w17,w4,w0,w1,w6,w31],[w14,w0,w7,w3,w11,w2,w5],[w14,w13,w4,w0,w1,w6,w5],[w13,w4,w0,w68,w1,w6,w5],[w4,w0,w7,w1,w58,w6,w5],[w21,w29,w0,w1,w3,w2],[w4,w0,w1,w10,w18,w2,w5],[w22,w0,w1,w3,w2,w5,w27],[w19,w4,w0,w7,w1,w6,w9],[w39,w0,w1,w3,w45,w2,w5],[w4,w0,w1,w9,w18,w2,w5],[w50,w4,w0,w26,w9,w2,w5],[w0,w42,w6,w11,w2,w5],[w23,w14,w4,w0,w7,w6,w2],[w19,w4,w0,w1,w10,w6,w5],[w15,w4,w0,w38,w6,w5],[w15,w0,w8,w1,w6,w5,w27],[w23,w4,w0,w1,w6,w18,w2],[w50,w4,w0,w26,w35,w2,w5],[w13,w4,w0,w1,w6,w27],[w28,w13,w4,w0,w1,w6,w5],[w0,w8,w26,w35,w3,w2,w5],[w121,w22,w0,w1,w3,w2,w5],[w72,w4,w0,w42,w6,w5],[w4,w0,w1,w10,w43,w3,w2],[w49,w4,w0,w1,w6,w9,w2],[w0,w42,w1,w6,w11,w2,w5],[w4,w0,w1,w58,w9,w2,w5],[w50,w0,w8,w26,w3,w2,w5],[w0,w8,w1,w3,w18,w2,w5],[w21,w14,w0,w1,w11,w2,w5],[w56,w0,w1,w85,w6,w2,w5],[w13,w0,w1,w6,w25,w5],[w108,w0,w7,w1,w6,w2,w5],[w13,w0,w8,w1,w6,w5],[w0,w8,w7,w1,w3,w31,w2],[w20,w29,w0,w1,w3,w2,w5],[w121,w22,w0,w1,w6,w2,w5],[w23,w0,w7,w1,w24,w3,w2],[w70,w19,w4,w0,w7,w1,w3],[w23,w15,w0,w1,w6,w11,w5],[0xe000e00ee00ee00,w29,w0,w1,w3,w2,w5],[w4,w0,w63,w1,w6,w9,w2],[w0,w75,w1,w6,w11,w2,w5],[w15,w4,w0,w42,w6,w5],[w4,w0,w1,w9,w18,w2],[w4,w0,w1,w6,w87,w46,w5],[w21,w14,w4,w0,w7,w6,w2],[w12,w0,w8,w1,w6,w9,w2],[w127,w22,w0,w1,w6,w2,w5],[w12,w13,w0,w1,w3,w25,w2],[w21,w0,w7,w1,w24,w6,w2],[w12,w13,w0,w8,w1,w3,w2],[w22,w15,w0,w1,w6,w5],[w13,w17,w4,w0,w1,w6],[w0,w1,w3,w18,w99,w2,w5],[w39,w15,w4,w0,w6,w5],[w0,w1,w24,w6,w18,w2,w5],[w21,w4,w0,w1,w6,w18,w2],[w4,w0,w1,w6,w87,w5,w101],[w22,w0,w7,w1,w6,w2,w5],[w21,w0,w8,w7,w1,w6,w2],[w0,w42,w1,w3,w11,w2,w5],[w13,w32,w4,w0,w1,w2,w5],[w22,w14,w0,w1,w3,w2,w5],[w23,w14,w0,w1,w11,w2,w5],[w21,w29,w0,w1,w3,w2,w5],[w0,w8,w7,w1,w10,w6,w2],[w29,w0,w1,w6,w2,w5],[w21,w0,w7,w1,w6,w11,w2],[w22,w0,w1,w6,w2,w5,w27],[w39,w0,w1,w3,w25,w2,w5],[w22,w0,w1,w9,w2,w5],[w48,w0,w1,w6,w2,w5],[w39,w15,w4,w0,w10,w6,w5],[w12,w13,w4,w0,w1,w6,w9],[w0,w8,w1,w6,w3,w59,w5],[w0,w8,w1,w6,w43,w2,w5],[w17,w19,w4,w0,w1,w6,w5],[w93,w0,w1,w3,w25,w2,w5],[w13,w50,w4,w0,w1,w2,w5],[w82,w19,w4,w0,w1,w3,w5],[w14,w15,w4,w0,w6,w46,w5],[w0,w68,w1,w3,w25,w2,w5],[w4,w0,w7,w1,w9,w18,w2],[w13,w4,w0,w7,w1,w6,w5],[w61,w4,w0,w7,w1,w9,w2],[w23,w17,w15,w4,w0,w1,w6],[w13,w4,w0,w7,w1,w6,w9],[w19,w4,w0,w7,w1,w3,w31],[w12,w126,w0,w1,w3,w2,w5],[w12,w0,w41,w9,w3,w25,w2],[w93,w4,w0,w1,w6,w5],[w15,w4,w0,w6,w43,w5],[w14,w15,w0,w6,w11,w5],[w81,w4,w0,w1,w6,w2],[w80,w4,w0,w1,w6,w5],[w13,w0,w8,w7,w1,w3,w2],[w50,0xafaaafaaffaaafaa,w0,w26,w3,w2,w5],[w17,w15,w4,w0,w1,w10,w6],[w21,w28,w0,w1,w25,w2,w5],[w0,w38,w1,w6,w11,w2,w5],[w0,w7,w1,w24,w3,w31,w2],[w23,w4,w0,w38,w1,w6,w2],[w0,w1,w6,w43,w11,w2,w5],[w12,w0,w1,w6,w9,w11,w2],[w14,w56,w4,w0,w3,w2,w5],[w12,w15,w0,w6,w11,w5],[w0,w8,w1,w6,w31,w5],[w17,w61,w4,w0,w1,w2,w5],[w14,w4,w0,w1,w6,w31,w5],[w14,w19,w4,w0,w6,w3,w5],[w23,w4,w0,w1,w3,w18,w2],[w19,w0,w1,w24,w6,w5],[w49,w0,w1,w6,w11,w2,w5],[w23,w49,w4,w0,w1,w3,w2],[w12,w0,w1,w10,w6,w11,w2],[w14,w15,w4,w0,w6,w5,w27],[w14,w4,w0,w7,w10,w3,w2],[w79,w0,w1,w3,w25,w2,w5],[w0,w1,w6,w11,w18,w2,w5]]
def stop_d_6_1:List (List Nat):=[[w12,w15,w4,w0,w10,w6],[w12,w13,w4,w0,w1,w10,w3],[w108,w0,w1,w6,w2,w5],[w19,w0,w7,w1,w6,w11,w5],[w14,w17,w15,w4,w0,w6,w5],[w14,w0,w7,w6,w11,w2,w5],[w0,w7,w1,w10,w6,w11,w2],[w4,w0,w1,w6,w9,w53,w5],[w80,w0,w1,w3,w118,w2,w5],[w15,w0,w1,w10,w6,w11,w5],[w132,w0,w1,w6,w2,w5],[w12,w0,w1,w10,w3,w45,w2],[w56,w0,w8,w1,w6,w2,w5],[w0,w7,w1,w24,w10,w6,w2],[w70,w0,w7,w1,w24,w3,w2],[w23,w0,w7,w1,w24,w6,w2],[w17,w15,w0,w1,w6,w11,w5],[w48,w28,w0,w1,w3,w2,w5],[w0,w8,w1,w6,w46,w2,w5],[w4,w0,w1,w10,w3,w18,w2],[w29,w0,w1,w9,w3,w2],[w14,w109,w4,w0,w6,w5],[w14,w15,w4,w0,w6,w5,w101],[w14,w15,w4,w0,w10,w6,w5],[w23,w14,w15,w4,w0,w6,w5],[w13,w32,w4,w0,w7,w1,w2],[w4,w0,w1,w35,w3,w53,w5],[w12,w48,w0,w1,w9,w3,w2],[w4,w0,w68,w7,w9,w3,w2],[w13,w0,w7,w1,w3,w25,w2],[w104,w22,w0,w1,w3,w2,w5],[0xe000e0e0e0e0e0,w48,w0,w1,w3,w2,w5],[0xee0000eeee0000,w48,w0,w1,w3,w2,w5],[w4,w0,w38,w1,w10,w6,w2],[w4,w0,w1,w6,w46,w2,w27],[w20,w4,w0,w1,w3,w53,w5],[w0,w42,w3,w11,w2,w5],[w14,w0,w1,w11,w2,w5,w27],[w14,w4,w0,w7,w10,w6,w2],[w92,w0,w8,w3,w2,w5],[w0,w115,w1,w6,w2,w5],[w19,w0,w1,w24,w6,w3,w5],[w28,w0,w1,w6,w11,w2,w5],[w0,w8,w42,w6,w2,w5],[w0,w8,w41,w1,w3,w31,w5],[w12,w0,w1,w6,w9,w25,w2],[w23,w0,w7,w1,w3,w11,w2],[w4,w0,w63,w1,w10,w3,w2],[w23,w49,w4,w0,w1,w6,w2],[w23,w19,w4,w0,w7,w1,w6],[w17,w4,w0,w1,w18,w2,w5],[w0,w8,w1,w6,w59,w5],[w0,w1,w6,w11,w59,w5],[w15,w0,w8,w1,w10,w6,w5],[w22,w17,w0,w1,w2,w5],[w127,w22,w0,w1,w3,w2,w5],[w13,w17,w4,w0,w1,w6,w5],[w22,w0,w7,w1,w3,w2,w5],[w0,w1,w24,w3,w18,w2,w5],[w14,w56,w4,w0,w6,w2,w5],[w50,w4,w140,w26,w3,w2,w5],[w0,w1,w6,w46,w11,w2,w5],[w17,w4,w0,w1,w6,w46,w2],[w12,w0,w1,w10,w3,w25,w2],[w0,w1,w85,w3,w2,w5,w102],[w49,w4,w0,w1,w10,w6,w2],[w0,w1,w3,w53,w25,w2,w5],[w14,w0,w1,w6,w87,w11,w5],[w14,w19,w4,w0,w6,w5],[w39,w0,w1,w6,w11,w2,w5],[w28,w0,w41,w3,w25,w2,w5],[w4,w0,w1,w10,w6,w18,w2],[w104,w22,w0,w1,w6,w2,w5],[w4,w0,w1,w6,w53,w5]]
def stop_d_6:List (List Nat):=(stop_d_6_0++stop_d_6_1)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0:LN true stop_T 6 stop_d_6_0:=LF (nl:=103) (nx:=stop_x_5) (DH stop_P_6 1285 [0x2372e35371e361e3,0x2f1e1f1fd1f111e,0x180e1fb1191fbcbc,0xae1fbcbcac18180e,0x4f3131311e311e32,0xb6a22f43f2272f05,0xac8180e184e1a118,0x4b2a0c53fac164f,0x1e17276c4f6eb62f,0x91b1550c51e11b1b,0x71b6600e144f94f2,0xbabd1f5b7c1f6766,0xbc2fa1f5b74fdb5,0xb34f0b32f0bc1f0b,0xf5fe5f4b0b0bc4f0,0x5b0db90eb0b0b74f,0x2f43f72f2a1f0a1f,0x450e454451e40967,0xd51e454014f4c20e,0xf2e45445446b54f0,0x5351e351e37cbd81,0xf225d2069079353,0xb6c52f0e95b99023,0xb13f5b0abddab6da,0x2a325c85f4b5d5bd,0x4c3e107d221d0e10,0x205c23f0e07d08d0,0x2ff1f22f20e04d8b,0x112e2a2a2fa6d221,0x42f5353121e12ddd,0x28182e186e102232,0xf181fd2f82f70f1,0x2fe2f305f3552b17,0x3f888c223b863353,0x1a53f0c31a131300,0x233c029b15f45363,0x2a2f25f455bbbbcd,0x66e1f9ed52f9dd02,0x745450e76bb552e7,0x200fa005757e4f0e,0x2272e21e0b1f7472,0x4772235772260ea3,0x9b2e49b450e49b9b,0x6b53353349b44a4f,0x7c220e1f10f01e2,0x5e011811e00d202d,0x1f4f3b7b93a5ffd9,0x3f6d281f61f0f3f7,0x33c3f7133b3fc22d,0x2f052b4f25325f2f,0xb551f9ba13f0b0ba,0x2031f41f20d9b459,0xe20e021f20e000f,0x250bd61f200350e0,0x235352522501e255,0x1fab34f22032203f,0xc1f9094e0156600d,0x55f03130f1f44ffb,0xbf0f01f41f11f04b,0xfe3f445595f46c2b,0xb733b30ae3f313a4,0x3d7dab2fb160f2bc,0xc051b1b1e080f5b0,0xb3b7b0e0f0058b0e,0x50754071b160f2bc,0xe370e35371e361e3,0x2f5ccd02c0f0770,0xdb8b0ad80010100,0x3c30e28152f95d8b,0x9b33c393f0d36b33,0x311310331f33c1e3,0xb00e184f01199092,0xe60690791b3d04d5,0xf640f6b0f6540f0,0xf4b4b533571ffd64,0xd02201062f1e1923,0x58b60010733b345c,0xb4b4b90068b084f0,0xc5f4541ba0f0ecad,0x22f0f551f0c0c0e5,0xe1dcfc111e2ad21d,0x22881875fb3f0e41,0x87c6c2e810e811e8,0x6b45a53534c093f8,0x2ec02130f02b3b7b,0x5309c45fa0f220f3,0x6002eca62f04b9b3,0xf0f0068b0a0f058b,0x9c0e0b83f0bd3f0b,0x2f2fad24d0b0bb5f,0x8ddc12b65f3b7b7c,0xe2d4f3b1e38c27c2,0xe233b0e33b1e28c5,0xb42f82f61f2203f0,0x67fb83f72e1091fd,0x2f6266d0f6569696,0xf106023f4b4b226c,0x5f7e4f7105f7b1e2,0x3b331b231f4cd2f3,0x533d9c1d23783373,0x32f2d2f73f6b33c3,0x5fe2f06f51e46cab,0x3f422e450e450e41,0x7b3b02ad7d4414f7,0x2128182e186e12b1,0xa112170f1f2f01f2,0x921228180e184e1,0xbbb5c3f450dc643f,0x12693bba21ff4f3b,0xe90b12f260a3f1b,0xbfc271f11f4b009c,0x551e1c31300cd5ba,0xe033f021f1e650e1,0xe224f1e0ed0e0ed0,77106680587034624,0xf406c04f21e11e1b,0x8d0b0f2a6b1cfd63,0x2d00e2a33f71f02f,0x32020e033f00f20,0x11e011810e020cc0,0xb0101004c200100e,0xeb4b4b4d5b1d05c5,0x7b67606767226226,0xcce0f2a7b20f20f,0xaa290f80f8b0e02d,34]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1:LN true stop_T 6 stop_d_6_1:=LF (nl:=103) (nx:=stop_x_5) (DH stop_P_6 363 [0x990ed94f010f10f0,0xe7b40e0cc022f0bd,0x702a4844847b7b80,0x90f23db1f82e0b3f,0x29d12966c0fdd0ab,0xe424451e40ccd0f2,0x25bb3422e450e450,0x6b0f208d26dabc2f,0x336b3ebe0f3bb813,0xb0e36b0e36b0e39b,0x690e6341f04f6b36,0x208b0624f6566a3f,0x25b02053625b65b6,0x3133780e3733b3fc,0x2f92f91ffd1ac138,0x8b292f30f02e11bb,0xb36b1e36b380f5d0,0xe11e011811e03036,0x9da6220e01b4f000,0x5000e11e01161002,0xcb2febab2dc20201,0x77004b1b000e50f5,0xbb07007f3f71e045,0x64f2352520707747,0x60fcb0e2bbd5282f,0x2c2c77cb0e2b112b,0x2c2bcb2bcb2bcb11,84287716128375855,0x1f325f7133151f13,0x4d5f63f212f0fb20,0xe2c0fdb4b91b92f2,0x9da6b1f656092e60,0xb13fb2f0b90f0d0f,0x5d4f88268c223b8e,7262792149]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
theorem stop_l_6:LN true stop_T 6 stop_d_6:=(LA stop_l_6_0 stop_l_6_1)
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_6:324=stop_d_6.length:=by decide +kernel
def stop_P_7:List (List Nat):=[[10,13,9,44,12,11,29,7,14,80,26,19,27,81,50,31],[6,2,76,15,46,35,1,22,5,91,61,64,3,17,66,16],[37,104,107,62,63,33,42,21,90,32,99,0,43,57,72,106],[65,54,20,67,56,71,86,30,68,93,451,69,87,89,94,100],[103,8,45,48,53,55,222,258,261,364,387,4,36,82,84,182],[184,187,194,221,234,246,256,290,299,303,313,319,326,350,351,365],[373,379,380,384,434,442,459,39,41,92,118,148,155,158,160,174],[176,178,179,181,186,190,192,195,198,206,208,209,210,211,213,214],[225,229,231,235,241,244,245,248,249,253,254,255,260,263,264,265],[266,267,269,273,278,281,282,284,285,286,289,295,297,300,305,312],[315,316,317,328,330,332,334,340,341,346,352,353,356,357,359,361],[362,370,371,372,375,377,378,381,382,383,386,390,391,392,395,402],[409,410,415,419,421,423,424,425,427,430,431,432,436,437,439,445],[448,449,456,25,34,38,40,59,105,138,140,141,143,144,146,147],[149,151,154,156,159,162,163,164,165,166,167,168,169,170,171,173],[175,180,183,185,188,189,191,193,196,197,199,200,201,202,203,204],[207,212,215,216,217,218,219,220,224,226,227]]
def stop_d_7_0:List (List Nat):=[[w20,w50,w4,w0,w1,w3,w2,w5],[w50,w4,w0,w26,w1,w3,w2,w5],[w50,w4,w0,w1,w3,w2,w5],[w4,w0,w1,0xff000f000f000f00,w3,w2,w5],[w82,w4,w0,w57,w1,w3,w2,w5],[w82,w4,w0,w1,w3,w2,w5],[w0,w57,w1,0xfafaaaaaaaaaaaaa,w3,w2,w5],[w93,w4,w0,w1,w3,w2,w5],[w0,w52,w1,0xfaaafaaaaaaaaaaa,w3,w2,w5],[w20,w4,w0,w33,w1,w3,w30,w5],[w14,w4,w0,w1,w6,w9,w2,w5],[w4,w0,w38,w1,w3,w2,w5],[w50,w4,w0,w26,w3,w2,w5],[w20,w50,w4,w0,w26,w3,w2,w5],[w20,w4,w0,w96,w26,w3,w2,w5],[w4,w0,w1,w6,w9,w2,w27],[w20,w4,w0,w33,w26,w3,w2,w5],[w4,w0,w63,w1,w6,w3,w2,w5],[w14,w4,w0,w1,w3,w2,w5,w27],[w4,w0,w33,w1,w6,w2,w5,w27],[w14,w4,w0,w33,w6,w2,w5],[w61,w19,w4,w0,w1,w3,w2,w5],[w28,w4,w0,w1,w6,w9,w2,w5],[w17,w0,w8,w1,w3,w2,w5],[w14,w0,w8,w1,w6,w3,w2,w5],[w22,w0,w1,w6,w3,w2,w5],[w70,w4,w0,w7,w1,w3,w2],[w82,w4,w0,w1,w3,w30,w2,w5],[w19,w4,w0,w1,w3,w30,w5],[w20,w4,w0,w7,w1,w35,w3,w2],[w20,w106,w4,w0,w1,w3,w2,w5],[w20,w4,w0,w96,w1,w3,w2,w5],[w4,w0,w26,w35,w3,w2,w5],[w22,w0,w1,w6,w2,w5],[w12,w55,w0,w8,w1,w2,w5],[w4,w0,w42,w1,w6,w2,w5],[w0,w8,w1,w6,w9,w2,w5],[w12,w13,w4,w0,w1,w9,w3,w2],[w4,w0,w68,w1,w9,w3,w2,w5],[w0,w8,w33,w1,w6,w2,w5],[w122,w0,w8,w1,w3,w2,w5],[w72,w4,w0,w1,w3,w2,w5],[w21,w0,w1,w6,w11,w2,w5],[w0,w1,w3,w11,w2,w5,w27],[w14,w0,w1,w6,w3,w11,w2,w5],[w14,w0,w1,w3,w11,w2,w5],[w12,w0,w8,w1,w9,w3,w2,w5],[w4,w0,w42,w3,w2,w5],[w15,w0,w8,w1,w6,w5],[w12,w0,w1,w69,w3,w118,w2,w5],[w4,w0,w42,w1,w3,w2,w5],[w70,w0,w8,w1,w3,w2,w5],[w12,w0,w8,w1,w3,w30,w2],[w124,w0,w8,w1,w3,w2,w5],[w12,w20,w0,w8,w1,w3,w2],[w20,w0,w8,w1,w35,w3,w2,w5],[w23,w0,w8,w1,w3,w2,w5],[w20,w0,w8,w26,w1,w3,w2,w5],[w20,w0,w8,w26,w3,w2,w5],[w0,w8,w26,w1,w3,w2,w5],[w0,w8,w26,w3,w2,w5],[w20,w0,w8,w76,w3,w2,w5],[w0,w8,w33,w1,w3,w30,w2,w5],[w0,w8,w76,w3,w2,w5],[w0,w8,w7,w1,w3,w30,w2],[w55,w0,w8,w7,w1,w2,w5],[w19,w0,w8,w1,w3,w2,w5],[w28,w13,w4,w0,w1,w3,w2,w5],[w29,w0,w7,w1,w3,w2,w5],[w29,w0,w1,w3,w2,w5],[w56,w4,w0,w34,w1,w3,w2,w5],[w56,w4,w0,w1,w3,w2,w5],[w4,w0,w7,w1,w58,w3,w2,w5],[w0,0xe0eee0eee0eee0ee,w1,w3,w2,w5],[w32,w4,w0,w57,w1,w3,w2,w5],[w21,w4,w0,w7,w1,w6,w2],[w82,w4,w0,w7,w1,w3,w2,w5],[w4,w0,w96,w26,w3,w2,w5],[w61,w4,w0,w7,w1,w6,w2,w5],[w17,w4,w0,w34,w1,w3,w2,w5],[w13,w4,w0,w1,w6,w5],[w4,w0,w7,w1,w10,w3,w2],[w13,w4,w0,w1,w3,w30,w5],[w0,w8,w7,w3,w2,w5,w88],[w19,w4,w0,w57,w1,w3,w5],[w20,w4,w0,w7,w1,w9,w3,w2],[w19,w4,w0,w1,w9,w3,w2,w5],[w0,w8,w52,w1,w3,w2,w5],[w32,w4,w0,w1,w9,w2,w5],[w0,w8,w7,w1,w6,w2,w5],[w0,w34,w1,w85,w6,w2,w5],[w28,w4,w0,w7,w9,w3,w2],[w23,w4,w0,w7,w1,w3,w2],[w4,w0,w1,w6,w3,w59,w5],[w20,w0,w8,w33,w1,w3,w2,w5],[w4,w0,w7,w1,w6,w9,w2],[w4,w0,w1,w148,w3,w2,w5],[w28,w4,w0,w7,w3,w2,w5],[w12,w0,w8,w1,w69,w3,w2,w5],[w14,w4,w0,w1,w6,w46,w2,w5],[w12,w15,w4,w0,w6,w5],[w4,w0,w1,w148,w6,w2,w5],[w0,w8,w7,w1,w9,w3,w2],[w17,w4,w0,w1,w10,w6,w2],[w4,w0,w1,w6,w43,w2,w5],[w21,w28,w4,w0,w1,w9,w2,w5],[w12,w91,w0,w8,w3,w2,w5],[w0,w8,w1,w147,w3,w2,w5],[w4,w0,w38,w1,w6,w2,w5],[w0,w1,w6,w9,w11,w2,w5],[w4,w0,w1,w6,w31,w5],[w4,w0,w7,w1,w3,w31,w2],[w4,w0,0xf0f0000000f00000,w1,w3,w2,w5],[w19,w4,w0,w1,w6,w3,w5],[w0,w8,w1,w3,w31,w2,w5],[w0,w8,w1,w6,w2,w5,w27],[w21,w0,w8,w1,w6,w2,w5],[w21,w0,w7,w1,w24,w3,w2],[w17,w4,w0,w38,w1,w6,w2,w5],[w4,w0,w1,w3,w18,w2,w5],[w17,w0,w1,w6,w11,w2,w5],[w28,w4,w0,w1,w10,w3,w2,w5],[w49,w4,w0,w1,w6,w3,w2,w5],[w4,w0,w7,w1,w6,w9,w2,w5]]
def stop_d_7_1:List (List Nat):=[[w15,w4,w0,w1,w6,w5,w27],[w23,w0,w1,w6,w11,w2,w5],[w13,w0,w1,w3,w25,w2,w5],[w0,w7,w24,w3,w2,w5,w88],[w0,w7,w1,w6,w11,w2,w5],[w0,w1,w69,w3,w118,w2,w5],[w4,w0,w1,w6,w3,w46,w2,w5],[w15,w0,w1,w6,w11,w5],[w0,w52,w1,w3,w25,w2,w5],[w79,w4,w0,w1,w3,w2,w5],[w106,w4,w0,w1,w3,w2,w5],[w21,w4,w0,w7,w1,w9,w2],[w4,w0,w33,w26,w3,w2,w5],[w4,w0,w34,w1,w6,w2,w5,w102],[w0,w8,w34,w1,w6,w2,w5],[w21,w0,w8,w1,w9,w2,w5],[w28,w4,w0,w52,w3,w2,w5],[w20,w0,w8,w1,w3,w30,w5],[w4,w0,w1,0xff00ff000f00ff00,w3,w2,w5],[w0,w7,w1,w24,w6,w2,w5],[w4,w0,w75,w1,w6,w2,w5],[w4,w0,w1,w6,w3,w18,w2,w5],[w0,w8,w1,w6,w3,w2,w5,w27],[w92,w4,w0,w7,w3,w2,w5],[w14,w15,w4,w0,w6,w5],[w0,w57,w1,w24,w3,w2,w5],[w0,w1,w6,w3,w11,w2,w5,w27],[w13,w4,w0,w7,w1,w3,w2],[w48,w0,w1,w9,w3,w2,w5],[w13,w4,w0,w1,w10,w3,w5],[w48,w0,w1,w3,w2,w5],[w14,w4,w0,w1,w6,w2,w5,w27],[w4,w0,w76,w35,w3,w2,w5],[w23,w0,w8,w1,w6,w2,w5],[w0,w1,w6,w9,w25,w2,w5],[w19,w4,w0,w7,w1,w9,w3,w2],[w23,w0,w1,w3,w11,w2,w5],[w28,w0,w8,w1,w3,w2,w5],[w13,w4,w0,w1,w6,w9,w5],[w23,w4,w0,w7,w1,w6,w2],[w14,w4,w0,w1,w10,w3,w2,w5],[w4,w0,w34,w1,w6,w2,w5,w27],[w12,w0,w8,w1,w6,w2,w5],[w21,w19,w4,w0,w7,w1,w3,w2],[w4,w0,w1,w6,w59,w5],[w92,w4,w0,w3,w2,w5],[w12,w13,w4,w0,w1,w3,w2],[w22,w0,w1,w3,w2,w5],[w56,w4,w0,w34,w1,w6,w2,w5],[w4,w0,w68,w1,w3,w2,w5],[w21,w0,w8,w7,w1,w3,w2,w5],[w14,w17,w4,w0,w1,w3,w2,w5],[w13,w4,w0,w7,w1,w9,w3,w2],[w4,w0,w1,w6,w46,w2,w5],[w28,w0,w1,w9,w3,w25,w2,w5],[w23,w14,w4,w0,w1,w3,w2,w5],[w17,w0,w1,w6,w3,w11,w2,w5],[w12,w0,w1,w9,w3,w25,w2,w5],[w12,w4,w0,w1,w10,w9,w3,w2],[w12,w0,w1,w9,w3,w25,w2],[w0,w7,w1,w24,w9,w3,w2],[w14,w4,w0,w1,w3,w2,w5,w101],[w39,w4,w0,w1,w3,w2,w5],[w49,w4,w0,w1,w6,w2,w5],[w93,w4,w0,w1,w9,w3,w2,w5],[w23,w14,w4,w0,w1,w6,w2,w5],[w4,w0,w1,w9,w3,w53,w2,w5],[w4,w0,w63,w1,w3,w2,w5],[w14,w0,w1,w6,w11,w2,w5],[w21,w4,w0,w57,w7,w1,w3,w2],[w4,w0,w34,w1,w3,w2,w5,w102],[w28,w4,w0,w41,w3,w2,w5],[w21,w14,w4,w0,w1,w6,w2,w5],[w80,w4,w0,w1,w3,w2,w5],[w17,w4,w0,w34,w1,w6,w2,w5],[w14,w4,w0,w1,w6,w87,w5],[w28,w4,w0,w41,w9,w3,w2,w5],[w0,w1,w10,w3,w25,w2,w5],[w32,w4,w0,w7,w1,w9,w2],[w21,w0,w8,w7,w1,w3,w2],[w4,w0,w41,w1,w3,w31,w5],[w12,w4,w0,w1,w10,w6,w3,w2],[w14,w17,w4,w0,w1,w6,w2,w5],[w20,w4,w0,w7,w1,w3,w30],[w4,w0,w1,w3,w53,w2,w5],[w28,w4,w0,w1,w3,w30,w2,w5],[w14,w0,w8,w1,w6,w2,w5],[w0,w1,w10,w6,w11,w2,w5],[w0,w8,w57,w1,w3,w2,w5],[w0,w41,w1,w9,w3,w25,w2,w5],[w61,w4,w0,w7,w1,w3,w2,w5],[w17,w4,w0,w1,w10,w6,w2,w5],[w4,w0,w42,w6,w2,w5],[w4,w0,w7,w1,w3,w18,w2,w5],[w0,w7,w1,w9,w3,w25,w2],[w0,w52,w1,w24,w3,w2,w5],[w13,w0,w8,w1,w3,w2,w5],[w20,w28,w4,w0,w1,w3,w2,w5],[w13,w4,w0,w7,w1,w3,w2,w5],[w20,w0,w1,w9,w3,w25,w2,w5],[w0,w8,w1,w3,w2,w5,w154],[w4,w0,w34,w1,w3,w2,w5,w27],[w0,w1,w6,w11,w2,w5,w27],[w20,w0,w8,w7,w1,w3,w2,w5],[w39,w4,w0,w1,w6,w2,w5],[w14,w4,w0,w1,w6,w2,w5,w101],[w21,w0,w1,w9,w25,w2,w5],[w20,w0,w7,w1,w24,w3,w2],[w17,w0,w8,w1,w6,w3,w2,w5],[w39,w4,w0,w1,w10,w6,w2,w5],[w23,w15,w4,w0,w1,w6,w5],[w14,w4,w0,w1,w10,w6,w2,w5],[w4,w0,w7,w1,w10,w6,w2],[w56,w4,w0,w1,w6,w2,w5],[w39,w4,w0,w1,w9,w3,w2,w5],[w19,w4,w0,w7,w1,w6,w5],[w4,w0,w1,w10,w3,w2,w27],[w12,w4,w0,w1,w10,w6,w2],[w14,w4,w0,w7,w6,w2,w5],[w13,w0,w8,w1,w9,w3,w2,w5],[w0,w8,w7,w1,w6,w3,w2,w5],[w12,w0,w8,w1,w9,w3,w2],[w14,w4,w0,w34,w6,w2,w5],[w12,w0,w1,w6,w11,w2,w5],[w20,w32,w4,w0,w7,w1,w3,w2],[w4,w0,w42,w1,w6,w3,w2,w5],[w12,w4,w0,w7,w9,w3,w2],[w32,w0,w8,w7,w1,w3,w2,w5],[w32,w4,w0,w7,w1,w6,w2,w5],[w32,w0,w1,w24,w3,w2,w5],[w32,w0,w7,w1,w24,w3,w2,w5],[w0,w1,w116,0xfafaffffaaaaaaaa,w3,w2,w5],[w12,w32,w4,w0,w7,w3,w2,w5],[w4,w0,w1,w58,w3,w2,w5],[w20,w0,w8,w1,w9,w3,w2,w5],[w28,w0,w8,w1,w9,w3,w2,w5],[w32,w4,w0,w52,w1,w2,w5],[w32,w19,w4,w0,w1,w3,w2,w5],[w12,w0,w8,w7,w3,w2,w5],[w21,w0,w8,w75,w1,w3,w2,w5],[w12,w4,w0,w1,w35,w3,w2],[w61,w4,w0,w1,w3,w2,w5],[w79,w13,w4,w0,w1,w3,w2,w5],[w32,w4,w0,w1,w58,w3,w2,w5],[w32,w4,w0,w1,w6,w2,w5],[w32,w4,w0,w1,w3,w30,w2,w5],[w28,w0,w1,w3,w25,w2,w5],[w4,w0,w145,w1,w6,w2,w5],[w20,w32,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w6,w18,w2,w5]]
def stop_d_7_2:List (List Nat):=[[w4,w0,w7,w1,w6,w18,w2,w5],[w4,w0,w63,w1,w6,w2,w5],[w19,w4,w0,w1,w6,w5],[w0,w34,w1,w6,w11,w2,w5],[w17,w4,w0,w7,w1,w6,w2,w5],[w0,w8,w41,w1,w9,w3,w2,w5],[w12,w0,w7,w24,w3,w2,w5],[w12,w0,w8,w41,w3,w2,w5],[w12,w21,w0,w8,w1,w3,w2],[w19,w0,w1,w24,w3,w2,w5],[w0,w7,w1,w24,w6,w3,w2,w5],[w55,w0,w7,w1,w24,w2,w5],[w4,w0,0xf000ff000000ff00,w1,w3,w2,w5],[w0,w7,w1,w24,w3,w30,w2],[w20,w0,w7,w1,w24,w3,w2,w5],[w0,w8,w1,w116,w3,w2,w5],[w17,w4,w0,w38,w1,w3,w2,w5],[w80,w4,w0,w1,w69,w3,w2,w5],[w0,w8,w75,w1,w3,w2,w5],[w4,w0,w7,w1,w10,w6,w3,w2],[w0,w33,w1,w6,w11,w2,w5],[w4,w0,w1,w6,w69,w2,w5],[w0,w8,w1,w3,w2,w5,w155],[w21,w0,w8,w41,w1,w3,w2,w5],[w12,w0,w8,w1,w6,w3,w2,w5],[w4,w0,w145,w1,w3,w2,w5],[w0,w8,w1,w3,w2,w5,w27],[w79,w4,w0,w1,w9,w3,w2,w5],[w12,w4,w0,w41,w9,w3,w2],[w4,w0,w26,w9,w3,w2,w5],[w0,w8,w1,w10,w6,w2,w5],[w32,w0,w8,w1,w3,w2,w5],[w4,w0,w26,w1,w9,w3,w2,w5],[w13,w0,w1,w9,w3,w25,w2,w5],[w20,w4,w0,w52,w1,w3,w2,w5],[w4,w0,w42,w6,w3,w2,w5],[w15,w4,w0,w1,w10,w6,w5],[w23,w4,w0,w7,w1,w6,w3,w2],[w0,w8,w1,w3,w59,w2,w5],[w23,w17,w4,w0,w1,w3,w2],[w0,w8,w1,w35,w3,w2,w5],[w0,w1,w10,w3,w11,w2,w5],[w39,w4,w0,w1,w6,w3,w2,w5],[w17,w4,w0,w1,w10,w3,w2],[w17,w0,w1,w3,w11,w2,w5],[w17,w15,w4,w0,w1,w6,w5],[w21,w0,w7,w1,w24,w3,w2,w5],[w0,w8,w1,w69,w3,w2,w5],[w4,w0,w1,w6,w43,w3,w2,w5],[w12,w0,w1,w6,w3,w11,w2,w5],[w12,w4,w0,w1,w10,w3,w2],[w12,w4,w0,w1,w6,w9,w2],[w0,w8,w1,w10,w3,w2,w5],[w0,w1,w10,w3,w45,w2,w5],[w12,w15,w0,w8,w3,w2,w5],[w39,w4,w0,w1,w10,w3,w2,w5],[w123,w0,w8,w1,w3,w2,w5],[w4,w0,w96,w1,w3,w2,w5],[w4,w0,w7,w1,w10,w6,w2,w5],[w32,w4,w0,w7,w1,w3,w30,w2],[w4,w0,w1,w43,w3,w2,w5],[w106,w4,w0,w1,w35,w3,w2,w5],[w4,w0,w7,w1,w35,w3,w2],[w4,w0,w38,w1,w6,w3,w2,w5],[w0,w1,w10,w6,w45,w2,w5],[w4,w0,w7,w1,w35,w3,w2,w5],[w20,w0,w8,w7,w1,w3,w2],[w14,w4,w0,w34,w3,w2,w5],[w49,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w46,w2,w5],[w14,w4,w0,w1,w3,w46,w2,w5],[w4,w0,w26,w1,w35,w3,w2,w5],[w13,w4,w0,w68,w1,w3,w2,w5],[w13,w4,w0,w1,w10,w6,w5],[w14,w0,w8,w1,w3,w2,w5],[w39,w4,w0,w1,w3,w30,w2,w5],[w14,w4,w0,w7,w3,w2,w5],[w13,w4,w0,w52,w1,w3,w2,w5],[w17,w0,w8,w1,w6,w2,w5],[w19,w4,w0,w7,w1,w6,w3,w5],[w28,w4,w0,w1,w6,w2,w5],[w23,w17,w4,w0,w1,w6,w2],[w19,w4,w0,w7,w1,w3,w30],[w0,w34,w1,w3,w11,w2,w5],[w61,w4,w0,w1,w6,w2,w5],[w56,w4,w0,w1,w6,w3,w2,w5],[w17,w4,w0,w1,w6,w9,w2],[w17,w4,w0,w1,w6,w9,w2,w5],[w4,w0,w1,w10,w6,w2,w27],[w21,w17,w4,w0,w1,w6,w2],[w0,w7,w1,w6,w3,w11,w2,w5],[w4,w0,w52,w1,w6,w2,w5],[w14,w4,w0,w7,w6,w3,w2,w5],[w0,w8,w34,w1,w3,w2,w5],[w4,w0,0xf0f000f000f000f0,w1,w3,w2,w5],[w49,w17,w4,w0,w1,w6,w2,w5],[w17,w4,w0,w33,w1,w6,w2,w5],[w0,w34,w1,w85,w3,w2,w5]]
def stop_d_7:List (List Nat):=((stop_d_7_0++stop_d_7_1)++stop_d_7_2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0:LN true stop_T 7 stop_d_7_0:=LF (nl:=324) (nx:=stop_x_6) (DH stop_P_7 2892 [0xf60535dfb1b7070,0x2e15511c16057002,0xe36b0e30d0e320e3,0xb320e30033233bb0,0xd31b331b3e323031,0x433423e303322e35,0x1c300303230320e3,0x1b2e3223e6f433b3,0x221b1b221b331b22,0x41149c31e1b1e31b,0x4450e434240d2e41,0x441b3e46b4bb4e45,0xe414141b420e422,0xe414114494427f43,0xe1b1c4422e4240d2,0x8b1b4450c1f1c000,0xe10d20e165f1b73f,0xe1abab122e1ab125,0x61df0110c0c11ab1,0xdf100fbfbf2ffbb,0x5ddc1eb1df0eeb7f,0xdf7007fb11fb115d,0xbfb5d15d0e1fb521,0x5d1b70705d411dff,0xc70dceb0f2fb11df,0x1df3d03b9f3e33c3,0xc5f00e30302e3033,0xdbf0203c403c003,0x4bc20bc22bc24bc2,0x331df3d01b1df0,0xf4747004101df0ac,0x145e73d0073d0015,0xb8b48b743e741434,0x1fb94f1516051c78,0xf08b981df08bd0f1,0xbd5f435f8b8b4425,0x2211e9b6d9b6d2e9,0xb3321120e5c22011,0xd9b6d9b6d9b6d9b9,0x85c5c03035c3e9b6,0x1813b883b883b85b,0x883b3b83b941df86,0x20e0b50e0b1d1e0b,0x3e0b1d1d0b0b1d0b,0xb1d0b1d2e0b1d1d,0x52252c535941df53,0x2cf0df3011df3225,0x2022c32c32c2c255,0x91df0d4f00cc00,0x3701c71e0031df1e,0x700e709096e7079c,0xc7a70cca7709000e,0x2e0e5f4a298f74a1,0xcb11df5d61716161,0x5ac1df1d5e0bee0c,0xdf1e0b2c2c0e0b35,0xb1d0b3e21df3a31,0x1d2e0b1d4e0b1d2e,0x70f1e51cf5531e0b,0xfcf5541dfe31df55,0xf3f41dffbf30e2c5,0x70f570f8b1df301d,0x5b0060f60f001e25,0x2202e21e0201e25b,0xe1000e2022e00e20,0xe10321df10011000,0x1b1f0e100e11b128,0xe100e11b11b1010,0x3b3b15d0101531df,0x5b0b1e3b5b2e3b5b,0xe3b151df2e3b5b3b,0x3e3b251df3b3b0b0,0xe3bf1fa1f223b12,0x1e3b03b5b1e3bdb,0xf005b3bd1f4b3b3b,0x4c51dfc6ff0f0056,0x323e91df4a307404,0x380e3220b23225b2,0x32230e231e234e28,0xe230e23230e230e2,0x20bbbb006b6b002,0xbb7e01e25e020202,0x44221b4e0bb6b6b,0xb1f03c2e0401012e,0x431df0203032e0,0x93f3e03030300db3,0xe0b6f2006f2e300,0xfac15f5e8c030e03,0xac0acac0e8c200db,0xc003e8c1eacdb00e,0x32322322320e00ea,0x2b262de631e62423,0xe655f6e621e62b00,0x8821f8185b806f22,0xe0fe0df0e093f0df,0xb45e03131411401f,0x5e25bee204fe0341,0x282e7d82e7d4e27d,0x2e284f6e2e31df7e,0xc3f74fa5f39f291f,4785135004287490,0x1b10102e11b129e1,0x6b300110102e11b1,0x3010203030bb300,0x4f03031e0333b37e,0xe061553e05055e0d,0xb4e0c0f0e050e051,0x50506b0bbbb006b6,0xb9e061557e0305b0,0x4f0e024e05052e0d,0x4f33b3e061551e01,0xb00620f03b5be5f5,0x6b6b00bbbb006b6,0xf1002200fd0dfec0,0xcec3b33e0ec0fe0d,0x6162e0b0f0ec1e0e,78371804877485665,0xb0eb0dceb00ebeb0,0xc3e0e5f0e2f0250e,0xe010eb1e0ebdcebd,0xe1dc11eb1e1dc116,0xebeb1eb0e1eb1eb1,85949992206592785,76562642433474832,0xedceb2edc0e01150,0xcdcebdc00dcdceb2,0xebeb007eebdc00d,5948216678751920,0xf4c4c004c4c50011,0xed00883e0e2f00c4,0x54f0804c505050ed,0xe05051e06ed553e0,0x5ae202902965b694,0xe28ed00eded55005,0x62e1011e05e250ff,0x1e1661acf161e161,0x911d4f91e104e160,0xf5b45b202256e21,0x81552260f460f5b6,0x21e5200e28cf12e2,0x40e6b4155202250e,0x115b134c515e5bb1,0x660df51610e542e5,0x544f504f16e56155,0xf4420e4f02424595,0x21e2b4c2b2bd5ff3,0x2b1fc1e2b40f1e2b,0xcf2b22b11e2b12b1,0xb0e122b2b12b12bb,0xfc112b5cf2b110e2,0x31df1fcfc140f13e,0xc22b11dc0df2b222,0x40f1fc0e140f10ef,0xfc0e140f1fcfc1fc,0x12121fcfc1fc40f1,0x41df9e0df221222e,0xf2691df2b8cf211d,0x1acf2b2e01dfb41d,0x7fad2b015bfd21df,0x942241e9422442b7,0xb441e9442442ab22,0xc1efbcbfab939aba,0x5f72fb4794ffb441,0x3e5ae230f3e2ebf7,0x55e250bfe282e30f,0xcc1e02202482bc1e,0x6f066f012f61f1e0,0xd3f051f341df0e0b,0x772270221e046f8b,0x50e19e6f1b433b32,0x3c13c102e1fb5e10,0x575f15bc16051e1,0x7bffb1d0f1b113b3,0x4b4b00c080fbcbc,0x1df1eaecf33b3b3,0xb04b00ec0e4b0e0c,0x4b04b04b4b0d1f4,0x3b31e04b4b0b3f4b,0x365fa33b002e33b3,0xf04ba81f0041f22f,0x79904e902fa2f0c5,0xecc909000e973e9,0x4b09094b0e04b3e0,0x290e21e0229925e0,0x200220c8f2922002,0xe6f0e411e4144744,0x747045050cc24774,0x163f090470521c34,0xe11e26b1e1bb112,0x1210e21b0df12e28,0xf0e31c3321221e12,0x8b8b347e31c3421d,0x61e15b11012386f3,0xdf16616160e160e1,0x1e16541df6611d41,0x144f0e160e1310cf,0xf121100e14c0e166,0xb2e4141141143fa6,0x821df44bf424424d,0x900929942451e454,0x2e08b35ff3f98b8e,0xf00cc0e0bcbc0bc,0xccf0d6f4e0e1f0b,0xe0606160e161612e,0x181e01c01c3e01c3,0xfcba1f620f181881,0xcb64fcb24fcba3,0xf631df8e0dfd51df,0x5fcb78b78b732fc1,0xecb735f8b773f8b8,0xf0ecb8b00cbcb8b1,0xe303322e341fcb07,0x3030300e3433423,0x10e414472e474430,0x48b8b4420e48b1e4,0x88361df881838384,0x51dfa0e4731dfa00,0x661df7e04c7004b,0x2e091f3e0705e77e,0xf7f2e081814e087f,0x3455e303352e31e0,0x3030347f00e3a043,0x2892299229929300,0x292290e2691df90e,0x57f929cb2292296e,0x4e3003088ffd2a1f,0xdd302fdd0e3e0fdd,0x5b2e0171df0651df,0xf00c008480e485b8,0x5e034f00c1e0661d,0x42f0225e034f800c,0x2e2002200c8f209,0x80020221e00e2002,0x8989222e8bb980e2,0x90e2522595900fe2,0xe14e61df1db20e15,0x2120e1ab0e121ab4,0xab1811df2e1abab1,0x4e311071df88f10c,0x367f24f223ca1df2,0x2c2e3032c3e3db0e,0x3b3f4b33db3300e3,0x8e093f6e052f002c,0xf1b35e01e33b31b3,0xc6e061f01b2e0397,0xdf026f1e045f2e01,0xe0261df021e0f61,0x1f09c0e0cc1e01b2,0xb125e10d20e11e06,0x70e11b111b120e11,0x3cd0f40e1c3c4c0e,0xbf4c04f41c1c3c1c,0xe763c3c0e12e4c6,0x63f997702e7871df,0xebd10fbd003c03c,0xf1e010f0bd00bd0,72355566236790785,0xd0e0bd026f0e8f20,0xd9dbe052f0bdbd0b,0xd009d02d1e02d9d2,0x2d02df41df2d2d02,0x30ac2001a5f02d00,0x5b000b5b8e05c0e0,0x3b0010202c02c05b,0xb1e052f3e03b00db,0x2c3b2c1e03b5b3b5,0xb0e05b012f2002c0,0x2f61dfe1f291e203,0xb4ab266f01e20208,0x621dfdcf0cab88fa,0xe11e7b2041df0e7b,0x2e7b2120e16b16b0,0x1df311df3d7b7b11,0x3d223d1e7b3d3d63,0xd0b0bcd7b7b20a7f,0xcd1e0e61df2262fc,0x5c9b9b335c005c0b,0x3b03035c80f0048f,0xdb292442075c5c3b,0x2b2dbdb22dbbc5b8,0x2c51fc1f0c72f2b4,0xf052c533311df050,150086894947]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1:LN true stop_T 7 stop_d_7_1:=LF (nl:=324) (nx:=stop_x_6) (DH stop_P_7 3073 [0xa5f4007d2fd2f00,0xd7fbc80012e083f,0xe0ab0e0b4f73e040,0x5500c9f3000b32,0x4b3030511df321df,0x6f096f2e30093f00,0x8cd030e030e0f4f3,0xb00c51df8882fcd8,0xf4dec0e4b84b36e4,0x4b4b16f4bec56f78,0x20020824b94bec00,0xe6200220de0df292,0x2e6362f181df3603,0xdf2e6481df6a21df,0xc6618f0e67cf6581,0xf4f28f6260601e64,0x282820e8cd8cd1e6,0x22a81df0030e8202,0x2b072b8d2b022388,0x6e29c70702b101df,0xe22e62e21e6ce22c,0xf2db2287f6e237f1,0x831e248f36f83f38,0xdf3030e833230e83,0xb46b2e4322388851,0xe412400e40420e4b,0x20e40420e4bb46b5,0x909044a4412401e4,0x1e01e90e09090900,0x2e151e105e1050e1,0x3d04bf1e13c13c10,0x5561e15b1151ab04,0x5c81df12e5615561,0xf1012510e515531e,0xc0e0530e5155e81d,0xe3b5b3e02c2c02,0x2c0e0902c3b2c1e,0xe01120e18b4e1211,0xb92b91e00d1e02b0,0xc8e30e02b02b1e02,0x303030300e343341,0xdf4db2e454114300,0x4b7f0e450e434241,0x2454450e44c0e455,0xe144191dff81df4,0xb11b4e10431df100,0xb0101b1f0e100e11,0x7bbbf12101100e11,0xe7ba7f591df47b2,0x27b341df8e0df3d2,0xdf2d2d32d9d2d9d2,0xc3ac0e3ac5c33011,0x90de0df920e95e7a,0x791df6e78b923e90,0x891df40e71412e47,0x84f24de7b51df040,0x4289f437f24189f4,0x7f58f81818181242,0xb2e41411408f68fd,0xe454450e43424d,0x3ea5c00303ac5c03,0xdfcb57fa9aa006cf,0xaab91df3ca0cb4e0,0xb1e34b33aa41fa3c,0x50f1e36c333b2e36,0x3391df233b33b0e3,0x2cf3a0f0e3d91df9,0x4b1e0336c36c36c3,0x9300f0f94b34b3,0x6c36c350f6c50f33,0x32a1df2e3231a1df,0x36c6c336c36c3a0f,0x6c36c0e36c350f6c,0x6c36c6c350f6c36c,0xa0f23cf36c6c350f,0xc251df323f0df292,0xa0f96c36c36c6c36,0x1df0d2f0a0fbf0df,0x4f74d7fa8f70044a,0xfe04ea8ed8ed2e05,0xb3005b3000b301,0xdf1005500aa1df30,0x3b31e052f0030da1,0xf74f00300e31e033,0x25f64e3030e03043,0x3e360e3f8f64f223,0xf4b3363301e3032c,0x70232f72cc22c316,0x9f3000b30085f9cc,0xa1df741df002200c,0xfec2e31e04b30306,0x1bb0e16b0e14e009,0x12122e12120e1212,0x1d9f0e121d9f1e12,0xf5e3033221120e12,0x7f3d5fa3e34b3316,0xc0bc2e0ec4e3c6f0,0x43f61f00cc0e0bcb,0xb5f0e0f4f0191df0,0xe095f1b3b1df092f,0x442099c01b03c1b1,0xf0430df9ce7f9c1b,0x5b000b0b00ab3de3,0x30651df05050505b,0x1551e029f0e050e0,0x1f050e05fcf51e06,0xdf21e053f0205009,0xe029f00d3f1e0261,0x61611e78e06b1df6,0x1c6e072e01e75e0,0xf7e08b888b98899e,0xcc07fe01e8ce0c8,0xe076f0f0f1e0220,0xdf1d5e0b0081f03c,0xe0b22e0b33220a1,0x1d0b3f11df39b1df,0x2e0b1d4e0b1d2e0b,0x52255225221e0b1d,0xb26e0df2bb1df22,0x232151df32c2320b,0x821df0570f570f2c,0x10d20e1440c49fad,0x1a21a2e11b11226e,0x8831f85b81811a1e,0x900c0747490b41df,0xf20e91df20c0c447,0x1df07f90f3facb78,0x85b2e8dfb1df8d49,0x80aa44a8d848485b,0x1e8d59f4a1df8d9c,0x842a442f9230e244,0x5f072fec09c4a1,0x923380f330320e,0xe29f0f1e069f020c,0xf69f2820217f2283,0x296e2929922f8f56,0x4e0df92992cb2292,0xe43c44a443c02a3f,0x22e4a420e4bb46b2,0x52e4a0e4a44a41a4,0xb5b440b0b44db0e4,0x5b0e4db0e4bc0e45,0xffd40c0e462f41a4,0x4851df0330734492,0x97f4a1645a0e34a,0x95f68f96f092f99f,0xdfe4f4744044c1df,72640395617438081,0x10112102e17125e1,0xdf9e631e61103d0e,0xfb1df0062f2c65c1,0x64618f37f6e631e6,0xdf0e02bc96fa8f62,0x3e401f44ab0402c1,0xa44a0e48b4414147,0x51f1c097fa4aa0a,0xb6bbb1e046f8b06f,0xcf2e034e04224bb6,0xfbc3e047f034404,0x70e41412e40c0c00,0x731df4441df47447,0x1e471e4745c1df41,0xe3a4479f07047747,0xb1e369f93051df84,0xf0e92394b3934b34,0xf8b1e98b4e9ebf32,0xe831f8b91df9b40d,0xe831f8826fb0f891,0x8e01df5cf1e831f2,0xe0e8f812f01e808,0xf5e01b72e071e033,0x49c3c009c0a4f0f5,0x8f4759f011f0747,0x1e7009097700e70c,0x2119c7e12110d110,0xf11219c1e1b2f19c,0x10b0e14a47a77498,0x50e150e151515b0e,0x151491df1015b0e1,0x590f0e190f190f1e,0x5184f1e151e151cf,0x8f4b37c1df24e312,0x3f4b301e3c7f28f3,0x10133034b0e35c3b,0x60e160e16b1e1bb1,0x611ca0df166b16b1,0xe101160e1315b0e1,0xdb17f79f5582f530,0xf113b30202bc1802,0xdf1e0a2f0000f032,0x148e0511df6e0da1,0xe0341b45e0313141,0xdf6e05d2e0021df2,0xdf4421b0e427bcb1,0x29296e29921b2d51,0x4f78f92929cb2292,0x2e42482e41411426,0xd1e7c4d7c4d7c448,0xc4b33e7c012211e4,0xe7c4d7c4d0e7c17,0x7f4d4d7c4d4d7c4d,0xe7cd1f4b7c76f5,0x24798f74247274b9,0x86fec0ec27747277,9196572727321328,0x6b00bb0bb1e02e2,0xac223e04e207e26b,0xe3f8c002e8cabab0,0xc002008bf83f0a8f,0x8c08c05c0e030a,0x61620f155185e08c,0x4e1db12191d21df5,0x21b2f0e1db0e1a12,0xe1a0e147c1df11a1,0x41df019ca1141df1,0xe2a44891dfa444,0x5222e0942f2e3220,0x45445599cfe1f43e,0x6d9b6d38830384e5,0x3380f33cf0df9b9b,0xdfa441bf0fd2bf07,0xb1f400faf0bf351,0x880080e020e0770,0x31df40077007d7d0,0x4f1b01b99f1e0a05,0x3e01b68f1b036f07,0x4450fda9f01b0f6f,0xa6f9c65fb8f58f1b,0xcbee0dfcbf81dfcb,0xdaf7fd7a700cb28f,0xfcb7bffdeaf9c1df,0xcbb8fa70bfa70f0d,0xb9c41fcbcaf00a1e,0x242245b885b4224c,0xe81df44ad442ab00,0x49fab11adce0dfad,0xadad33ad0c44abad,0x9a44051df20c0224,0x1e414420e4744744,0x144581df44c44b7f,0x774d0f4baf400e41,0x33b1df0f0df44744,0xb1dfa40df03c2f1e,0xf00e3aaf0300e301,0x34f1a0df0cc003c2,0x70c7f0abf053f0e0,0x2f0df00f7f0a007,0x4470e404409c81f,0x41418f0e414400e4,0x48b746c1df1e431e,0xd7c830384495fb8f,0x18185b0e302cf4d4,0xdf1bb1df89e0df86,0x81804f6388131621,0x821f812fa1f8b0f9,0x8821f0e821f6e898,0xf80871f1e8d91df,0xe4143e78f1f76fc,0x7349f48b74774143,0x6030171df0606060,0x6b1df0e060e060,0x20e060087f060066,0xdf9bf271e060c7f0,0x1b41b41b41b44741,0x1b41b41b41b43c1b,0x909090090903c3c0,0x81830e8185e01e90,0xb30775f71c981bcf,0x188198b433f1b443,0xcbf1131122881881,0xe2323221e1882288,0xe421e42411492481,0x422e424240d1e423,0x2efb9af902244224,0xe11c11c0e16b16b1,0xb371c1c7fb32efb1,0x89c421dffbfb23ff,0xf6620f80acc4f85b,0xf8813b0e85b8bf0d,0xe4144242983b391d,0x4f1b1c0e1b22e411,0x2b0e033ffb42fb9,0xe02b12b2b3e00d2b,0xe02b0e02b002b2b1,0xcc000e85b818180,0x320e35e077014f1e,0x33bb0e36b0e30d0e,0xe323031b0e300332,0xa4ae4fa3c31b31b2,0x2e3223320e344ecf,0xb31e1b333e1b221b,0xe1b3e31b1b2223f1,0xcd2377007931e230,0x1df0082f6e23cd88,0x279f1e2823b2e24c,0x5130e142f2225f29,0x27f1134e1331db13,0xfb27270130e13ab1,0xe7b181df7b0cf732,0x180e11e7b5d90df0,0xb3d11bc7b5150e18,0x5feaff01df9c1df7,0x5bc87b3d2e7b19fb,0x7b7b50b5fbc5]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2:LN true stop_T 7 stop_d_7_2:=LF (nl:=324) (nx:=stop_x_6) (DH stop_P_7 2063 [0x7b1b447b57b241df,0xb527bdaf7b454baf,0x108bf10105100e11,81312187189148750,0xf13d101100e1bc01,0x51e01e105501108a,0x511c3c1c1d0f4c15,0x505054c044f50100,0x15511e054c07cf50,0xc1df175160016161,0xdf00711df51e0156,0x30df630e633e6751,0x6366ce0df303263c,0x4747743e3f63630e,0xf0671df19f000fcc,0x513cf88185b0751d,77089105394997329,0xe055053e090e021e,0xe050e051e061557,0xe2022002e20e071f,0x2e20e02000e20e01,0x4c14c4c7e12020e0,0x106e14c120e12131,0x4db1911b7f1d8f15,0x2d8f5342434cb1df,0x266fa3f2e1f94224,0xb24244241142254e,0xe155242250e21e5d,0x211b2e11b7e10d20,0xe545546e54544511,0xdb40e5955091df90,0xbbb6bbb4bb0e2094,0xdf14e28155226b46,0x2e202252205e2601,0x4ab47550e25221e5,0x30300a81df0e013f,0xe11e26b1e1bb1120,0x4e210012e203e280,0xb591df7cb2b21020,0x3e69c3c00cbe7fa2,0xe63662323262ee62,0x303355e315f62630,0x1e350e322345343e,0x235347f03350e302,0x6b00bb0bb1e02e20,0x8223e04e207e26b0,0x38085be8f115511,0x81d6fdb3880307af,0x1f80c0f86e0df861,0x5e10d10d2120e10f,0xd2d9d0011ab0e11b,0x9d009d09d1e02d9,0xac0020012d002d2d,0xf76e0200db0ac0e0,0x17f071f0020e0482,0x3bf0e0c4f4e02770,0x5d617161611e0f2f,0xd3e05d4e0cc411df,0xb1e35b333b0e3005,0x330b0e33b34b0e30,0x122e3fbf2e3990df,0xb0e353fa6f39f4b3,0xe833034b35c3d1f4,0xaf3db3835e8bb832,0xe838388560df7e89,0x5423254524583834,0x2ab0e30020e0cc54,0x30336a1df2e3db54,0x90df0341b3341bbe,0x5d03303030300e38,0xeab2f2bfaa0e0303,0xf4b04b39f0eaa9f1,0x1814b38f0e4b026a,0xaa141df351df2ea8,0xbe0f00f7f0a0a58f,0x9ccccc7e0f00b4fa,0x5f1b72fa7f009f,72263208640249916,0x550050550051e06,0xf8e029f0d6f5b003,0x72f0034e0aaf690d,0x3b0e3003303005af,0xb33b0e36b1e3bb33,0xe314f03f3126e33,0x85e304b323034b30,0x4b301e3a4f2b34af,0x77032b4b0e32b3,0xca49c444af9c0077,0x904e9dd9913f99c9,0x2b3af2b82e2b0edd,0xb2e2bdbdb2b2b82b,0xb2b5c5c3e2b5c2bd,0x24ab44ab5c1e2b32,0xf4dcf1eab4188142,0x1fababae0f00811d,0xfab5c48f5cc3fab1,9278713681193736,0x32281e3bb330e239,0x36e2190df32e2838,0xaf32231e24cf3032,0xc00c3e0f5f00c02,0xdb3020302af001af,0xc0067f20a4f02ccf,0xd81df0c0faf0df0c,0xaf8b1e0f0f1e0770,0xf067f0f1f008b001,0xe08b08b008b8b0f8,0xe381f0c6f0e08b1,0x3b0e36b1e3bb333b,0x3e80df336b0e33b3,0x934b0e3c0f93125e,0xf93211df65e304b3,0xb3934b34b1e3d81d,0xe21e020e04c20394,0xf02021e0222e0200,0x211df0970e020091,0xbbbb006b6b000e94,0xe0305b04c50506b0,0xe10d20e13e061553,0x30e1a211b2e11b5,0x1df03f01df345305,0xaf90e2022f004571,0x74746bbb6bbb2e07,0x2e00c5e0f5fce044,0xcfcb03fa4c91df07,0xcb779bf3c7700cb9,0x740443af1ecb00cb,0xf0c4ab4ab0c07404,0x4e3f9f0af0c5af13,0xfee0df6af4b31bf6,0xf3e9f4b34b1e3ab,0xec20ec33034b0e30,0x13e61600203ec7ec,0x610e610e6903fb0f,0x43e74e61665bf13e,0x7777f47477410e41,0x46b6b440d0e420e4,0x1f01f4421e4bbbb4,0x40c0c0e41a423e40,0x29a99a23e9420e94,0xe49c0a99a929aa90,0x7474cc3ec74744a0,0x6cf951dfa4a4a0cc,0xe34b33a30eac01df,0x3fafa5e34b33e9f3,0x2fa2f0e32f0dfcaf,0x1bb0e16b0e133030,0x23e1db21121e1212,0xe12190f1e1219101,0x741122e120e190f0,0x4406e400e4a474a7,0x48b2e48b1e410e41,0x386f0ec27448b8b4,0x211e9b5b9b6d2e9b,0x9b9b335b005b0012,0x9b6d9b6d9b6d9b6d,0x9b9b8b1df301df1e,0x5c03035c80fc3f5c,0xe404cd8f24201f5c,0x1d3f85f9433f43c0,0x1db0e10174e1db12,0xa1df115b121b2f0e,0x28b18b1e18b0e14c,0x34e0861df980df01,0x300071df92f45f00,0x740e703f6f033030,0x31df940e7071e417,0x303638630e633e60,0x3db0e351e325e62b,0x1b335335b0e30b0e,0x5e3530323f1b0e30,0x671df31b31b1b31b,0x7fabad2b70077007,0x300afc1f330c337,0xe30c2e30c0c5e303,0xf2e000f1e002fdd0,0x8afb4f03b9f3e3a2,0x3861df03c5f00e30,0x30e0b80df003c2f0,0x300f9f51f45f1e0,0x32bbbf3030c03303,0x55f26bfdb3b23223,0xe1b6f24f209f2b02,0x555e1331db135150,0x32127f0e150e1311,0x3434455f070130e1,0x73f8b05fe7f871df,0xe26b1e1bb112146f,0xe2880df12e280e11,0x211e291010e21210,0xe11b125e10d20e1,0x11b111b11b121e12,0xf019f6d9b000f70e,0x7220fd4ab59f11,0xe4240d2e4141140c,68456211553776]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
theorem stop_l_7:LN true stop_T 7 stop_d_7:=(LA (LA stop_l_7_0 stop_l_7_1) stop_l_7_2)
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_7:372=stop_d_7.length:=by decide +kernel
def stop_P_8:List (List Nat):=[[10,9,7,14,15,44,13,12,6,80,11,31,29,16,5,17],[70,37,99,77,88,19,109,66,50,26,58,1,36,83,41,107],[46,2,38,54,86,91,27,32,65,53,89,97,56,90,8,35],[42,57,106,25,95,120,128,105,130,435,3,4,18,34,63,78],[98,103,110,82,84,108,114,125,145,271,275,277,343,386,398,20],[21,59,81,93,112,116,129,131,132,134,176,192,217,220,223,228],[239,276,289,348,351,382,396,444,453,460,462,466,477,501,503,113],[164,167,170,172,175,182,184,188,190,198,200,201,211,216,218,219],[221,224,225,230,231,232,233,236,238,241,242,246,248,252,258,259],[269,302,310,323,339,350,363,366,380,381,392,394,401,407,415,416],[417,418,433,434,437,438,461,464,467,476,478,79,87,122,146,151],[152,154,155,156,158,159,160,162,165,168,173,178,179,180,181,187],[189,191,193,194,195,196,197,199,202,203,210,215,222,227,229,234],[243,245,247,249,250,251,253,256,257,260,261,262,263,264,267,268],[272,274,279,280,282,284,285,286,287,291,292,293,294,295,296,297],[298,299,300,301,303,304,305,306,311,312,314,315,316,317,318,319],[320,325,328,329,331,332,334,336,337,338,340]]
def stop_d_8_0:List (List Nat):=[[w4,w0,w1,w10,w9,w3,w2,w5],[w0,w1,w9,w3,w25,w2,w5],[w4,w0,w1,w6,w2,w5,w27],[w28,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w10,w6,w2,w5],[w14,w4,w0,w1,w6,w2,w5],[w4,w0,w34,w1,w6,w2,w5],[w0,w1,w6,w11,w2,w5],[w4,w0,w1,w3,w31,w2,w5],[w21,w4,w0,w1,w9,w2,w5],[w12,w4,w0,w1,w6,w2,w5],[w4,w0,w1,w3,w59,w2,w5],[w21,w4,w0,w7,w1,w3,w2,w5],[w21,w4,w0,w7,w1,w3,w2],[w4,w0,w7,w1,w9,w3,w2,w5],[w4,w0,w7,w3,w2,w5,w88],[w13,w4,w0,w1,w3,w2,w5],[w4,w0,w7,w1,w9,w3,w2],[w4,w0,w57,w7,w1,w3,w2,w5],[w32,w4,w0,w7,w1,w3,w2,w5],[w32,w4,w0,w1,w3,w2,w5],[w12,w4,w0,w7,w1,w3,w2,w5],[w4,w0,w7,w1,w6,w2,w5],[w12,w4,w0,w7,w3,w2,w5],[w12,w21,w4,w0,w1,w3,w2],[w0,w7,w1,w24,w3,w2,w5],[w12,w15,w4,w0,w3,w2,w5],[w4,w0,w1,w116,w3,w2,w5],[w4,w0,w1,w69,w3,w2,w5],[w4,w0,w1,w3,w2,w5,w155],[w4,w0,w52,w7,w1,w3,w2,w5],[w21,w4,w0,w41,w1,w3,w2,w5],[w4,w0,w41,w1,w9,w3,w2,w5],[w12,w4,w0,w41,w3,w2,w5],[w12,w91,w4,w0,w3,w2,w5],[w20,w4,w0,w1,w9,w3,w2,w5],[w23,w4,w0,w1,w6,w3,w2,w5],[w4,w0,w1,w10,w6,w3,w2,w5],[w12,w4,w0,w1,w6,w3,w2,w5],[w4,w0,w1,w10,w3,w2,w5],[w123,w4,w0,w1,w3,w2,w5]]
def stop_d_8_1:List (List Nat):=[[w4,w0,w1,w35,w3,w2,w5],[w14,w4,w0,w1,w3,w2,w5],[w17,w4,w0,w1,w6,w2,w5],[w19,w4,w0,w7,w1,w3,w2,w5],[w4,w0,w34,w1,w6,w3,w2,w5],[w17,w4,w0,w1,w6,w3,w2,w5],[w91,w0,w8,w1,w3,w2,w5],[w4,w0,w7,w1,w6,w3,w2,w5],[w20,w4,w0,w7,w1,w3,w2,w5],[w4,w0,w34,w1,w3,w2,w5],[w0,w8,w1,w3,w2,w5,w88],[w0,w8,w7,w1,w3,w2,w5],[w4,w0,w52,w1,w9,w3,w2,w5],[w64,w0,w8,w1,w3,w2,w5],[w20,w0,w8,w1,w3,w2,w5],[w0,w8,w1,w3,w30,w2,w5],[w12,w4,w0,w1,w69,w3,w2,w5],[w15,w0,w8,w1,w3,w2,w5],[w23,w4,w0,w1,w3,w2,w5],[w12,w4,w0,w1,w9,w3,w2,w5],[w0,w1,w6,w3,w11,w2,w5],[w4,w0,w76,w3,w2,w5],[w4,w0,w75,w1,w3,w2,w5],[w0,w8,w33,w1,w3,w2,w5],[w13,w4,w0,w1,w9,w3,w2,w5],[w0,w8,w1,w9,w3,w2,w5],[w23,w4,w0,w1,w6,w2,w5],[w21,w4,w0,w1,w6,w2,w5],[w55,w0,w8,w1,w2,w5],[w0,w8,w1,w6,w2,w5],[w20,w4,w0,w1,w35,w3,w2,w5],[w122,w4,w0,w1,w3,w2,w5],[w20,w4,w0,w76,w3,w2,w5],[w4,w0,w1,w3,w2,w5,w27],[w4,w0,w7,w1,w3,w30,w2,w5],[w55,w4,w0,w7,w1,w2,w5],[w12,w0,w8,w1,w3,w2,w5],[w4,w0,w57,w1,w3,w30,w2,w5],[w0,w8,w41,w1,w3,w2,w5]]
def stop_d_8_2:List (List Nat):=[[w70,w4,w0,w1,w3,w2,w5],[w0,w8,w1,w6,w3,w2,w5],[w28,w4,w0,w1,w9,w3,w2,w5],[w19,w4,w0,w1,w3,w2,w5],[w15,w4,w0,w1,w6,w5],[w4,w0,w33,w1,w6,w2,w5],[w4,w0,w1,w6,w3,w2,w5,w27],[w20,w4,w0,w26,w3,w2,w5],[w4,w0,w26,w3,w2,w5],[w21,w0,w8,w1,w3,w2,w5],[w17,w4,w0,w1,w3,w2,w5],[w14,w4,w0,w1,w6,w3,w2,w5],[w4,w0,w1,w9,w3,w30,w2,w5],[w20,w4,w0,w1,w3,w30,w5],[w4,w0,w1,w6,w9,w2,w5],[w4,w0,w33,w1,w3,w30,w2,w5],[w4,w0,w1,w10,w3,w30,w2,w5],[w12,w20,w4,w0,w1,w3,w2],[w4,w0,w52,w1,w3,w2,w5],[w4,w0,w57,w1,w3,w2,w5],[w124,w4,w0,w1,w3,w2,w5],[w4,w0,w7,w1,w3,w30,w2],[w12,w4,w0,w1,w3,w30,w2],[w4,w0,w1,w3,w2,w5,w154],[w21,w4,w0,w75,w1,w3,w2,w5],[w4,w0,w26,w1,w3,w2,w5],[w4,w0,w1,w147,w3,w2,w5],[w20,w4,w0,w26,w1,w3,w2,w5],[w20,w4,w0,w33,w1,w3,w2,w5],[w12,w4,w0,w1,w9,w3,w2],[w12,w55,w4,w0,w1,w2,w5],[w20,w4,w0,w7,w1,w3,w2]]
def stop_d_8:List (List Nat):=((stop_d_8_0++stop_d_8_1)++stop_d_8_2)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0:LN true stop_T 8 stop_d_8_0:=LF (nl:=372) (nx:=stop_x_7) (DH stop_P_8 2614 [0x5dcf1e50b554b2e5,0xeb55671df17e50b5,0x50550b553cf95d9f,0x550b0b50551c950b,0x10e5950b59572f0b,0xb561f51b561f5db5,0xb5db560f554b3e51,0xfbf114af5db5db5d,0xf1551511515691df,0xf1261df910b1d51d,0xb0b54bc5f514cf2c,0xdf1b51b0bdcf50b4,0x11bf2e50e10afbb1,0xdb11c5f54b114b15,0x1df0b95db5db5db5,0x61df6e0a9f000b76,0x1d6d1d5d1d01fe0a,0x6d2e01d6e06d1d6d,0xe9f2e05deaf5d8bf,0x3c05d2e0b91df2e0,0xfe06b3e02f1df00,0xd60c7cd71717cd70,0x1147462f70c6cd7c,0xf700f755f74417,0x170e470e17851df7,0xe71712e71e1f74bf,0x64114cd714171712,0x7417147cd6cd6677,0x44171b4f740e79cf,0x1df14144177ae1df,0xb1df0b07561df795,0xb000b00b00b0b08,0x1e0b00fbad1df0b,0x55e00b0b0b51df0b,0x5fb585fb585db5eb,0x6f5db0050b000b1e,0x5c61df171dfebeb2,0xb00b5371dfeb5eb,0x1df4d1dfeb1df0b0,0xb0e0eb971df0047,0x52f92f24f0b3e1df,0xe02f1df00b7c0b6b,0x7a73b71e052f92f0,0xf786ec7ec6873b7a,0xf7a72a27270ea2a2,0xd61df85f7fd2f41d,0xfa7931dfbe0df070,0x77cfa2e7a8d7a51d,0xec7a2a7a7a2e7a8d,0xec6ec62772ec6ec6,0x2277272721eaa2f7,0x2422a7aa71df7aaf,0x651df6cfeaf371df,0x5b7a5b76afa77272,0xa70e5b7fb2e0dfa7,0x2e7a5b7d91dfa2e7,0xaa71b7861b687a7a,0x1b65b775b1b61b67,0x45b470ea2a2f71b6,0x31df070111df26f7,0x7aaa2f72aa571df4,0x55b45ba7a72775b7,0xe1b75b75bbcf58bf,0xb1bfb0e1bfb1bfb1,0xf1bfb1bfb1e1bfb1,0xb3b4e1b7cf1bd91d,0xf71df1b2af3af1b1,0xdf3b4b3bfb3bfb1b,0x1bc9ff9fa61dfb51,0x3b1b3b1bfb1bfb1e,0xbc9c09fe099f001b,0xf2e09c01e9c17f9c,0x5f07c9c9c7c5e017,0x79f2e0fcf0bc2e01,0x7c07c09c3e07c2e0,0xf8e08818fe005f0,0xdb8db88e0c5f6e0f,0xbe4f4db5e0db8db8,0x1bde088e0e0f2e0d,0xf0df0e020080e0,0xbf2e022e0de0df0e,0xf71df6e065f2e0a,0xe25e01b61b61e28e,0x40022e0c4f023e01,0xc1df9e0971df00,0xc01b61b61e209fe,0x2e0201e25e01b2e0,0xf0fd2e0a4f6e0202,0x306030dfe0abf039,0xe075f3e04040303,0xf38385e04b8c1df,0xe031e04334003009,0x37e030e0f040035,0xe0f44303300e390f,0x95f3079f0e042f04,0xa1f0b9fa1f03a1f0,0xf1e030303030a1f,0xe030090f6e390f39,0xe39bf008cf41e340,0xe9430014f431e041,0x1f91990b904b94b0,0x4994be931992b90c,0x4994499499499499,0x44940e919f90964f,0x9921f9494049b4f9,0x4445f99661df9094,0x954f51f99e0f949,0x901fe01af2e044f0,0x14e049199e03912e,0xbfe0bbf0b11df00,0x4c1e7d4c4c001e0b,0x1eb1eb55f291df4c,0xe0b2e0531df2e1df,0xb0b1e04c4c0b72f4,0xb00b0b0461df0b00,0xd4c5e00b00b00b00,0xc0b000b1e4c7d4c7,0xbeb4c4c20f7d004,0xbf00daf661df0b00,0xb0024f0b20f0bebc,0xb0e034f04c1e01e0,0x5cfdd33dd3d4f330,0xd3261dfdd2e39dd3,0x2e3939dd3dd2e39d,0xe421f439392e3939,0xf9ecf40e34341e33,0xe329f443342bf951,0xf94e0f4351f44343,0x94f4dafebf951f12,0x62bc1f62b0e64343,0x62b62bbaf62b662b,0x64d0df6160662b8e,0x6f8f630f6066220e,0x620e62622f0e62b6,0x63360110668cf91e,0xdf66a5f4641140e1,0x1f381df1e41e10d0,0x1f3581df681df13b,0x64f5f4635351b1fb,0xfbcbcf8f4141b2f4,0x41d30df0e411d81d,0x4ecf944481df1f5f,0x51533081df5d1df4,0xe3450c51e30c5331,0x50bc16f54b2f5441,0x451e3981df391df0,0x7e3b1f39b1df330e,0x3560df2e35353535,0x4334335353535343,0x3491df5343434343,0x591df435364f5435,0x6062e0bc891dfbc,0xb0f60e0643e0404,0x464061e04646e65e,0xfa1e04004064e046,0xfb7afaa00a2b074,0x2afa0a0a0aa2b2b0,0xb7861b6875e0a2b0,0xb002b1b61b67aa71,0x1df26f70e01b0062,0x6d0df85f7991dfa9,0x2b02b02b2bee1df,0xac91df2b771df2b0,0x2b0aaa71df72a70e,0x2baa0e0a02a002b0,0xf00471df4d1df2b4,0xe02b002b0e91df6b,0x46f2e031fce0228,0x75e071f6467667ce,0x21f5e024e0f5f74,0x1fe040e04be04be,0xe4ce066f5e043e04,0x1b61f79e01e41e05,0x771b1b71b761f61b,0xb1b11b67b71b7b1b,0xf46f71b61b61b771,0x711361df70e7b7b0,0x7baf7581df681df1,0x70e1b3a1df71b71b,0xb72b72b771b71b2e,0xb71b1b46f71af1b1,0xa1df1b71b2e71b71,0x5cf95a1df1777af4,0x7a1df91b9f8c1df1,0xb2007f61df8a1df7,0xe0200205e207fe02,0x46e04646ce0c6f5,0x9a1df18e043e0c4f,0x81df1100101012b0,72340248833557687,0x60c66c60c641145e,0x30062b002b41146c,0x1e12e02b2b112b2b,0x4110e0102b11e02b,0xb2b1e02b2b441e14,0x442b1002b2b0e12,0x1df1002b002b0140,0xf11001010143f09c,0x1143f43f004b901d,0x330c531135e01010,0x530053110e30c5,0x4141140e14411453,0xe0a4f50e01004100,0x1e045d41dfba1df1,0x1e054100fa1df511,0xe209fe00b1df3e01,0xe232e00c6e031161,0x44e022e02026e01,0xf610e6ee012e042e,0x361df61662b62bc1,0x46b4f6618e6bd6bd,0xb2f466410e6112e6,0x66441e640e612e6,0x5f61e0221e06032e,0xf0e03b0e04040101,0x38382e076f00fc,0xf015e0415e014114,0x1e0bad51df4e0b36,0x5eb0b0b36363eb38,0xba55f96febaebaed,0xeb0eb90b3eb335ae,0xb39cfccfebaeb3eb,0xb00a6f00eeb30e0,0x28e030030b0b331e,0xe201fe056f03fe02,0xe0201e25e01b6461,0xbf2027e0a6f5e024,0xf4f0e00bfe29e0b,0xe01e21e31e01e24e,0x8032e03e21e03e21,0x7b1dfab1df004300,0xe00b0e030e06b3c0,0x27f761df0e006f1,0xf1bc2f1bfc1bfc1e,0xe0cc4e054f1b561d,0x5000b0e04b4e0cc3,0x81df0022008500ab,0xb500b50db1df1,0x55e03bf50e05007c,0x520fbc550cfbc6e,0x52e050e0fb1dfcb,0x1e020f050e01c1df,0xc1df1e50b554b2e5,0xc1dfeb00fe50b553,0xb57c7c557bfeb554,0x55551dfda1df30f0,0xe51c520f0b50550,0x5d2f955871df050b,0xe07c57c57c0b550b,0xdfac1df1e0208032,0x811e0a4f51e06d1,0xf0e020e0fa1df41e,0xfbc1df0e086f0039,0xe21b64636365e0b0,0xdf010e0200402005,0xf044015e0e2f0551,0xb0b0f2f0b5e0b6,0xfc1df0b0b000b00b,0xe00b00b01e0b004b,0xc56c50c5db5eb55,0xb0050b000b1e56c5,0x1df1d1dfebebed5d,0xb000b57ceb5eb524,0xb0e0ebe2f0012f90,0xb0b1cd2f90b72f0,0x1bce07c1e00e0b00,0xfd0e02b2000c0e0,0xfe003f5e0611df0e,0xe25e01b61b61e201,327169]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1:LN true stop_T 8 stop_d_8_1:=LF (nl:=372) (nx:=stop_x_7) (DH stop_P_8 2404 [0xb00b0b02c1df0b0,0xb0b000b0b000b0,0xc5db5eb55e00b00b,0xb1e56c50c56c50,0xebebd6f5db0050b0,0xeb5eb5e01df7d1df,0xdfbd1df0b000b5cc,0xb0e0eb091df008d1,0xccc1e01e0b1e00b0,0xcc1e00e0b000b0bc,0xc7ec71717ec71e0,0x27213f70c6ec7ec6,0x727117171e217121,0xf070141dff6f7424,0x4e1df17fd1df0e1d,0x1712e71712e718d7,0x627724116ec71217,0x72722172147ec6ec,0xe21716e1df721771,0xb007272141421770,0xc8c1e5c8c8c001e6,0xdf1e4d85f9f1df8,0xe06b6b0e04f0dfef,0x6b00b52f92f6b6b1,0x6b06b06b6b08e1df,0x8c5e06b6b0c9f6b0,0x6b5c8c5c8c5c8c5c,0xf4dbcf5c008c6b00,0xdf6b06b06b4d651d,0x1c6b4d00e91df7c1,0xbe1df0e052f92f6b,0x4e616006b006b00,0xe616a5f2b0e600e6,0xdf62b1e62b066111,0xf6cb606e62b603a1,0xb62b0e622f66d81d,0x69e1df66062b1e6c,0xf969bf2bf66771df,0x55b554b2e566ce1d,0xfe55b55de1df1e,0x1df5054252552552,0x25225513f52252fe,0x509f5961df520e52,0x806b6b0454542552,0x9d1df1135f85c5c,7999069147241582,0xcf6b06b071df551c,0xb01c00e6b06c1df1,0xc1c1c8c5c8c5c8c6,0xaf1df4ddbf4d09f5,0xc00040df6b4d1c1c,0x1c1df050d2f951c1,0x1df1f1df1e1c001c,0xb6b1c3f1df01c00f,0xfe10c31e16c31e16,0xe13107f11a0e1a04,0xfe11e3060df33eaa,0xea5e1a1f4f4e1a0a,0xb4b4a1df0e2bd5f1,0x85e2bc1f4f1df3e2,0x56401b4463636383,0xf0df911df161dfed,0x616f5a5ff6f35f6f,0x1df4481df3e423f4,0x89f2b9e1df2e2b49,0x2e46e1df6f1df4e4,0x2b42b2b400e41e2b,0xfb1df012f9da1df,0x45f442b40e2b942f,0xe02b2b414f04494f,0x2b20022002206032,0xe0b5f1e0bd1df030,0x1bfc5e027f8a1df0,0xccc2f001b0061bfc,0x25e021e0891dfcc,0xe011f00cb0054f0,0xdf175b715b733f17,0x12e7170e5b74bbf1,0xc6360c71712e717,0x5b775b3116711737,0xd71171e213f73636,0xdfec0df070a41dfe,0x7177177217217fc0,0x14145b1775b5b171,0xa00aaae10175b75b,0xf1370f0070f70fa,0xe16c170f2e170f17,0xe1a5e144f3e1a0df,0x7b18b1a2e1a11e0d,0xb50f6e7b50f50f2e,0xe7b50f2e7b50f2e7,0xdfcc0df9e7b50f2,0xf68b31f602fe7bdc,0x69b1df381df1e132,0xb64e1d8f61e2b82f,0xf1131f644f0e11e2,0x4f904f12b2b74fd5,0xf2bf3f9195f75f1d,0xb554b2e52be6fb5,0x5547e5bd554af1e5,0x5441df50b564f554,0xe544562f54450e4,0x8554545457e1df57,0xe16c2e13e86c810e,0x1a0e1811e81d0df2,0x9f0e1861df0e1a0e,0x32e8a8e812e81885,0x2e8185e11e8183e1,0xc6e9b1ea5e8a85e1,0x8fa03f05e9bfc9bf,0x98f88f78fa0c8fab,0xf68f101cc02f0a8f,0xe9baa03b01f02c1d,0xb3b2e9bfc2e9bfc1,0xca84f04fe9bfc2e9,0x3f00e6fb5fa00aac,0x6f3b3b003b3bad,0xb1e3ba0a001f0cc0,0xf3ebba0f2ebba0fb,0xfbb3e3b5ebba0fa0,0x1e3bbb3b02febba0,0xa82f9a9cae3f3ebb,0xaf3f91e3baa58f0a,0x8f09c9cf2f9ac3f0,0xb9c09c93e3b9c9c4,0x3b3b01f5e3b01f3,0xe030e0330405032e,0xb0f9b0df0e049f6,0x31e044343436361e,0x1e13e044e04044e0,0x3fe19d9d1e16c9d,0x1df0e10b1df0e13b,0x2e9d3e3bae13b19a,0xe1c6f1e13b0cfe13,0x2e01e3b6e1b3f3b0,0xc6c1e0000df2e04b,0x1e0221e00c0c1e06,0xe00b007b0dfab0df,0x5db5bc501fe002f5,0x2f2e05ccbc55e01e,0x303304080307fe04,0xf2cf0e0a3f3e040,0x3430080f36365e0b,0x34e03021f040034,0x1bfbfb1e1b1e035e,0x1bfbfb1b1bfbfb1b,0x1b1bfb1e1bfbfb1b,0xf51bfb1bfb1e1bfb,0x1b38f28f1b1bde1d,0xb4b1b1bea1df4b1b,0xf1df11b1b3b5e1b4,0x3bfb1e1bbc1df1b4,0xaf3c1df50e4b3bfb,0x6c1df1cf3bf518fc,0x4b1bfbfb1e1bfbfb,0xf0e4b69f2e4b0e1b,0xfb1bfb1e1b4b4b08,0xc8f101b3b1b3b1b,0x125e0101010101ad,0x81fad00ad311321,0xad0022100ad1e130,0xe01004ad100adad1,6035077802876690,0xe010101010110011,0x1176c70c66c60c75,0xe03006600641147,0xf71e015f7441e147,0xe140e11e0471b0d,0x8af411e0711e074,0x1811811e01004410,0x832e89e16c182e18,0x1a0e133f0ffe132e,0xfe1f1f0e132f0e,0xb0a84fae3f5e193f,0xf1196f4c334c00b0,75243844330908173,0x1df0b00bb71df0b0,0x4c7d4c0e0b00afbb,0xbfebe8feb7e1df7d,0xb072f0b50e0f7fe,0xb0b5bf0b54c4c0b0,0x84b84b0b94c004c0,0x4b60f60f7e860f2e,0x4b60f2e860f2e83e,0xfe4b221df021df9e,0x4bfb81df1132f500,0x4f910b136f1e4b11,0x4bf0f4b1e5fa3f1d,0x1dfb71df1e0bf2f5,0xf0f5e4b83f1e4b46,0xb2e00b06f0b94b4b,0x1e0fbfb1e03b2e0f,0xdf1e0221e010f10f,0xf0e00b00061dfba0,0xe0f9f6e00bf2e005,0xbc55e01e5db5bc58,0x6bf0271df2e056cf,0xe0be1df3e020f2e0,0xaf0e040e080e0abd,0x7e00b1e03b3b1e08,0x8f6e025f2e005f,0x5e0db8db8db8488e,94298712891520219,0xe82e03f1df4e082e,0x2e83d2e83b3e83bd,0xe3d1e3b2e3d2e83b,0xe3b173f104f1e3b1,0xeab10f2eab10fab4,0xdf9eab10fab3e3b1,0xeab1e3bab3bab9a0,0xf2e3baa51dfa6af1,0xf3b83ba65fa74fb3,0xb8e1df0bfa9f8b1d,0xafeb0050db2e01e3,0xcccc0e7f1e1df00f,0xfc2e068f4e0cc0e0,0x6a0dfeb63f1bfc1b,0xc0e06c0cfe0d7feb,0xfe0f1fae04004000,0xffe01e45e05e401,0x30e02b20081f0e03,0x1fe0b8f5e0faf0e0,0xe01b81f1b81f1e20,0x1df05fe022e01e25,0xc6d1d5d1d09fe04b,0xe3c6d2e01d6e01e3,0xe05d2e0741df6e01,0xc2e000f03c4e03c4,0x90d1f900e900fe03,0x7c90be9009900990,0x9099099299591df9,0xe953f099009919,0x9909090e0909009,0x9090990990090090,0x1144113132e1911f,0x4144120e41141144,0xdf113312b304f134,0x133e12b2b334b5a1,0x10e3863386131313,0x5e24043636323231,0x110440e1244140e1,0xb40f8b40f6e8b3e2,0x11f1f007f31f65e8,0xb003f09c1df49f10,0xe8b1100c1df03b03,0xf2e8b40f2e8b40f1,0x102fe8b40f2e8b40,0x31f6c6f10056f61e,0x10065f86ff4f0e10,0x166f00e5fa3f73f,0x1f900e90d3f00c3f,0x97c907e90099090d,0x29953f092993a0df,0x909099009090090,0xa3ba0e9099090090,0xea6ca0d2ea0da0da,0x1b2e0d3ea1b2e0d3,0xf3ea10ea33f0cfea,0xea56feea03f0ea82,33678834087668]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2:LN true stop_T 8 stop_d_8_2:=LF (nl:=372) (nx:=stop_x_7) (DH stop_P_8 2064 [0xbc0e00c0e06c8e0,0xfe00b008f1df0e,0xe5db5bc501fe048f,0xc7f2e057cbc55e01,0xe8ab2e83b8802fe0,0xab4e810f0e8abab7,0xa0dfaeab2e83b2e8,0x2e8ab8abab331df1,0xf51eab1e3bab3bab,0xf8114e1dfb7f1133,0xf1d5f12e3ba2e893,0x9aff2f51e83b8186,0x7f071df02f54b1df,0xf0e883f2e83b1e8a,0x833801101e3b8825,0xdf0096f41140e145,0x1fb81df1e41e1641,0xfe1f3691dffbf13e,0x162f543636db41e1,0xf4429f944ccf1e41,0x97f11e8f66d9f4e4,0x6000ea6001e4f414,0xa62e00c66c66c60c,0xb1616fd90df0e2b6,0xaa2b22f66a1df61c,0x62b0d8fa02b61e0,0x6cb2e65e0a0a060a,0x662b00660df61b,0x6602b0e026a6a61b,0xc91df2b89f2ba1e0,0x3f0cb0019f0e2b00,0x3b4e2fdae22b0e05,0x3b3b1e20e3bb3f3b,0x1f341f1e24e3b3af,0xaaf1e2341f341f34,0xfe9feb1df2c4f2e2,0xb93f15b7c1df271d,0x5b15b15b15b115b5,0x15b5bea1df15b1e1,0x418815b15b15b15b,0xe5b38384118ab481,0x5b115b5b88138381,0x11e5b115b5b4111e,0x5b41044123f445b1,0x15b115b1187f4411,0xf1df577f51e14141,0x8fcaf0e09af1e5ba,0x3c1d6d1d6d1d9e01,0xd961df6d001d6d3c,0x5d3c3c77f5d67f5,0x5d00990df840df,0x1c1e0871df0503c,0x47f03c3c03c0e01c,0xc03c3e000f03c2e0,0x2002d0e0ac01fe03,0xf5e0e7f0e0dc0e02,0xdac2dac2d01fe088,0xc690df5e0ac2dac2,0xfe02b2e0590dfdcd,0x2b02b2b0a8f2b04,0xdac2d5e02b02b02b,0xb002bac2dac2dac2,0xdcdc5d0dfac002d2,0x2002b2b002b490df,0x7b1df2b2b002b2b,0xe82c82c0e81e0dc0,0x1df1011f1f05e2c3,0x2f08f0f8ca1dff8,0x82c2e899f03b03b0,0x2e2c2e82c8e82c2e,0x10076f1e87e2c1e8,0x25f8166f0095f75f,0x1e6b3e02e8f0f2e8,0xf98c8c1e5c8c8c00,0x90dfaa1df1914df6,0x96b6b1e05e6b2e03,0x6b6b0a7f6b00bd2f,0xc5e06b06b06b06b0,0xb5c8c5c8c5c8c5c8,0xb1e1c5c008c6b006,0xb006b6b90096b006,0xb06b01c0e01c96b6,0x83383b113b06b006,0xdf0035f42403fe25,0x38f28f138db7fa01,0x6db28d448d18d8d3,0x2e213f521b446363,0xe26f1df46e287f4,0xe2dbf0cf67f7bf21,0xe94acf437f4210,0xf27e90099090d1f9,0xb99090990099951d,0x9900991990990990,0xe090900900e934f0,0x3fe00e909901e90,0x92901fe001f2e03b,0xf5e071f971f971f,0xe011f2e02970df2d,0xb69f6e0b83f0b0bc,0x8db8be0bfb1bf4e0,0x88fbdb88db8db8db,0xdbdb8db81e0bfbdb,0x97f4423fdbdb37f4,0x45f42e0b4dbae1df,0xdb3e0b4b6f0494f,0xb047f00b0b80e0b0,0x5e0b0f1df1f1df0d,0xf1e0b0e824f0b5bf,0x81b81b91b96e5be3,8683331637115931,0x1b90091e5b191007,0x87c221b21b21b7c2,0xf2e5bd0f5b5b87c,0x99090d1f900e95bd,0x900995e1df27e900,0xb9934f09fd990909,0x9900e90090900906,0x1e02025e06e20e90,0x91df3e04e26e04e2,0x1e20e0d3f002020,0x2fe21b61b65e21e,0xdf17bd71bd732f17,0x12e7170ebd74b090,0xc6360c71712e717,0x3667764116711737,0x7ed74b2f4462f736,0xe1f80df700f700f,0x7723f41712e71717,0x2fa07c2f79141441,0x4be80dfaa00a2b08,0xa0a0a0a0aa2b2b00,0x71b70c61b60c75e0,0x62b002b1b61b67aa,0x74b30fed70e01b00,0x2f2bd80dfc80df4b,0xba1e0aa7a70ea2b2,0x92b2b002b2ba1e02,0xc0e01bce030f00,0xb80df0e0fd0e020,0x61e201fe058f00fe,0x9fe01e25e01b61b,0x7a1dfa0a2b0f3fa,0x675e0a0a0a0a0a2b,0xb0061b61b67aa776,0xf730f70e02b002b1,0xaa002b02b02b5d1d,0x7ce1df2b0e02b02b,0x1e00ea0e0a02ba7a,0xb2b30fc7f0012f9a,0x7e02b11f02b2b002,0x61e201fe0c3fce02,0x23e01e25e01b61b,0xfe0861dfce0e2f5e,0x2e00c6e01e31e209,0xe022e02026e01e23,0x304fe032e042e044,0x3e041e030e033060,0x340038382e0f81df,0x400442e04041e043,0xa2b098fa0035e0,0x2ba002ba00aa00aa,0xc6ac60c75e0a0a0,0xac6ac72a2a2d7ac7,0xe0ac0062b002bac6,0x80dfdc7dcdcd6f70,0xe2b1e02b2ba80df9,0xadc72a5af7aa1e01,0xa1e00e2ba1e02ba2,0xab1df2b2b002b2b2,0xc0f359f331e0dc00,0x3c0f933c0fc0f4e3,0xc91e393c0f32322e,0x93932323e30c9330,0x3232323e32233223,0xe35e2441e3493323,0x3e23443492323220,0x221e0220601b2e0,0x78f1e01e1df0dc1e,0xc222d1bfc1bfc6e0,0x880dfdcdc63f00a,0x2dc257f2e02021e,0x33871178e02b021e,0x6fcb63f3ecb0cb08,0xecb5afcb57f2ecbd,0xbcb05b84f772d0f1,0x21ecb1bcbcbfc5bc,0x24ecb0cbc2fcb0cb,0x80f032e0277d0fcb,0xe04303300e3421f4,0xf03030391f0e5f32,0x303091f91f04cf91,0x2e380f380f1e31e0,0x6f43e3433430080f,0xe2f3cf0e04300a,0x114300b6f4cbff7f,0x3d2e01e100110040,0x4145e15e040080e0,0x3f104010010401e1,0x14101010102e1007,0xe01e10e01017e041,0x21b21b00e1b601b9,0xd7f0cb42f02b61b0,0xe6f1b0211f08d1df,0x2b0f61df1b01b2b0,0xe01b01b01b01b01b,0xb1b61b62e1b61b61,0x81df6cb60e01b001,0xe01b1b61b661e060,9126945201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
theorem stop_l_8:LN true stop_T 8 stop_d_8:=(LA (LA stop_l_8_0 stop_l_8_1) stop_l_8_2)
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_8:112=stop_d_8.length:=by decide +kernel
def stop_P_9:List (List Nat):=[[5,7,10,15,6,3,9,16,2,133,1,17,4,14,79,19],[77,108,124,127,83,98,99,103,109,31,18,38,78,88,89,34],[111,126,97,123,145,157,159,229,8,29,96,135,175,176,186,195],[208,234,235,95,110,146,148,149,150,151,153,158,160,162,167,168],[169,170,171,174,183,184,185,187,188,190,191,192,194,196,200,202],[204,205,206,211,212,213,215,217,220,221,225,228,230,231,233,237],[238,244,245,246,247,115,136,137,138,139,140,141,142,143,144,147],[152,154,155,156,161,163,164,165,166,172,173,177,178,179,180,181],[182,189,193,197,198,199,201,203,207,209,210,214,216,218,219,222],[223,224,226,227,232,236,239,240,241,242,243]]
def stop_d_9:List (List Nat):=[[w0,w8,w1,w3,w2,w5],[w4,w0,w1,w6,w3,w2,w5],[w4,w0,w1,w3,w30,w2,w5],[w64,w4,w0,w1,w3,w2,w5],[w20,w4,w0,w1,w3,w2,w5],[w91,w4,w0,w1,w3,w2,w5],[w4,w0,w41,w1,w3,w2,w5],[w55,w4,w0,w1,w2,w5],[w4,w0,w33,w1,w3,w2,w5],[w15,w4,w0,w1,w3,w2,w5],[w4,w0,w7,w1,w3,w2,w5],[w12,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w3,w2,w5,w88],[w21,w4,w0,w1,w3,w2,w5],[w4,w0,w1,w6,w2,w5],[w4,w0,w1,w9,w3,w2,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_9:LN true stop_T 9 stop_d_9:=LF (nl:=112) (nx:=stop_x_8) (DH stop_P_9 1131 [0xa82ea82ea82ea8aa,0xb1fe0f4431fee82e,0xfa1fc0fd0f11f00,0x41f61f40471fc1f9,0xf0e0f0f001f4f1f4,0x404fe08c84f8e0c1,0x4b4b444b4b444b41,0xb41e04b4544b4fb4,0x4f85f113d44f4b44,0x2e0115414e1f5111,0x3f041e0180f1a0f3,0x4f4de3ff4f45f1df,0x5412f55043e075f5,0x9fe001f3e05451f5,0xdb6bdb6bdb6b16b0,0xdbdb6b6bdbdb6b6b,0xc122fdb6bdb6b1e0,79480539170496272,0x5f152f2142f81f1e,0xc0c15f20c0c1d9,0x5e0cc00c20c02f3e,0x7b1e18c7b1e100cc,0x52e1a41e1881e17b,0xf7b4e5f0e1b5f8e1,0x1e11e51e147b7be0,0x2b41e11e51e11e7b,0x1e11e5be153e12b4,0xc3c2c22c2c3c25e0,0x5f1294f1e4f12d23,0xc4c4d265fd5f55ff,0x3e0cc004fd4f4c24,0x3c2c113c01fe0f0f,0xf2c223c1e02c3c2c,0x292fb0f1e014c162,0x4c2270f3e0132f2,0x16c0e16c0e12e0cc,0x30e133e1fc0e180e,0x6c2b90f2b2b3b7e1,0xb6c2b1e11e31e12b,0x2bfc1e11e31e16c2,0x1e33e160fde12bfc,0x7c109fe0b1f001e1,0x1e0ec337c1e182e1,0xe13d10e0ec7cec7c,0x12d0e17d10101130,0xf3e0150f2e13e03e,0x51bbe51e0330f340,0xe01e1b4e061f001e,0xdc4dc41e1bdc4141,0x1e1b182f191f1e1b,0x8b68b648b8b31f64,0xb68b6442e68b68b6,0x8344364468b68b68,0xb42b42b412e43464,0x360e163d31160e42,0x60e414365d3366d3,0x414e1f3636361611,0x5e0162f122f43433,0x130e10e0a0e180e1,0xf0e1c3f0e101030e,0x31e101fe011f00a3,0x1e12b8d2b8d1e01e,0xf030120f1e12e010,0xf3b71e01e32e0d1,0xc93f3b3b773b3b7d,0xb7373b7371e3b778,0xbbbabab3b73b2e73,0xbbb33abbbbbababb,0xbbbabbb77abbb33a,0xe36dd3f5cbcacbba,0xf1e77d63f83f73f1,0xd0e31e714e335f34,0x37700fa0f33bcace,0x81f3cdbd3fddd91f,0xb25b2792fb0f742f,0xb25b5b1c25b20b20,0x335d23bbcac1c1c5,0xb21b22d2b3f74f32,0xc2a1f5b233243f21,0x5e25c2325c2325b5,0x221c5b331c5b331c,0x250f11e35b221c5b,0x60f0e32bcac20f32,0x2f21f82f322ad80f,0x32f2252f2310f227,0x62121260d2c0f622,0xe10d212120d6e262,0xb229d12212b662b1,0x1223e18112129d12,0x622311225e12ed1e,0x121212e231121231,0x20b20b29b215c212,0x5d2449b29b9b429b,0xd259c5a4fc5f3233,0xb20b0b233f212124,0xb20b20ba2f2f1f0,0x59b49b45e20b20b2,0x59b2249b22450b0b,0x2cdbd32230f50b0b,0xc550b2251f5310f2,0x71f001e250e0b29,0xb4bfb1fb8e023f6e,0xfb4bfb1e04bfb4bf,0xd1f2e0103f113f4b,0xd2ff2f0501ad100f,0x9941f941e024fc4f,0xe9444e98cc2f5e94,0xcb44cbcb44cb4346,0xcb4cb4cb4cb2e4cb,0xe3e2f25f336d64f,0xf3fddd3eb340f344,0xb1db2f59c5372f21,0x12f50e453fb4f1ee,0x2f449c554454eb4,246878187]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_n_9:16=stop_d_9.length:=by decide +kernel
def stop_P_10:List (List Nat):=[[0,1,2,3,4,136,137,138,139,140,141,142,143,144,145,146],[147,148,149,150,151]]
def stop_d_10:List (List Nat):=[[w4,w0,w1,w3,w2,w5]]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem stop_l_10:LN true stop_T 10 stop_d_10:=LF (nl:=16) (nx:=stop_x_9) (DH stop_P_10 46 [0x2121212101fe050e,0x40b8332b21212121,0x3438b6a5b6b4b3b4,80570226023195]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 14919862615540687072
def wit : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [1, 0]⟩, ⟨.or, [4, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [16, 15]⟩, ⟨.or, [17, 14]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 17) (p1 := 25) (p2 := 57) (p3 := 61) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_130491__k13

theorem PEqualNP.Outside.V_meta_130491__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14919862615540687072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14919862615540687072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130491__k13.upper, PEqualNP.Outside.V_meta_130491__k13.lower⟩