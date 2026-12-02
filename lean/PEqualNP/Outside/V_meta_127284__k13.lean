import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127284__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h,j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> simp only [bin,flipOp,Nat.reduceEqDiff,ite_false,ite_true,BitVec.and_comm,BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · exact ⟨Or.inl (by decide),rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
  · refine ⟨Or.inr ⟨hu,by decide⟩,rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0,S => S = {target} ∧ proper target
  | k + 1,S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat),allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl,hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U,a,b,d,hd,rfl,ha,hb,hab,hfresh,tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig),Live u target k S → Prop}
    (stop : ∀ (hp : proper target),motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,ha,hb,hab,hf,tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S,proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton,Nat.zero_add,Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit,zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit,one,BitVec.getLsbD_allOnes,i.isLt,decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit,neg,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,i.isLt,decide_true,Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i,bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j,hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm,h,Bool.and_false,Bool.and_true,Bool.false_eq_true,ite_false,ite_true,bit_neg,Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm,h,Bool.and_false,Bool.false_eq_true,ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg,BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm,bit_neg,h,Bool.not_false,Bool.not_true,Bool.and_true,Bool.and_false,Bool.false_eq_true,ite_true,ite_false,neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_,?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime,bit,Bool.false_eq_true,ite_false,BitVec.getLsbD_and]; simp only [prime,bit,ite_true,BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e,e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)),?_,?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm,bit_prime,ha,hb,bit_bin,bit_neg,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,Bool.false_eq_true,ite_true,ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [],w => w
  | g :: gs,w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin,bit_zero,bit_one,Nat.reduceEqDiff,ite_false,ite_true,
      Bool.and_true,Bool.or_false,Bool.and_false,Bool.or_true,Bool.false_and,Bool.false_or,
      Bool.true_and,Bool.true_or,Bool.and_self,Bool.or_self,Bool.not_true,Bool.not_false,Bool.and_not_self,Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz,ho⟩),hz,ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b,allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14,a15,a16⟩ := bin_laws a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16⟩ := bin_laws b
  by_cases he : a = b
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
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h,bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e,he,eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl,he⟩) ha hb (fun _ => ⟨norm_ne_one a,norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o,l⟩ := g
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
  obtain ⟨ho,hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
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
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S,a ∈ w ++ [z]) :
    ∃ k' S',k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S',a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U,v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,Nat.le_refl _,Live.binary hd pa pb hab hf ht,fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs,isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S,k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S,a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0,{target},Nat.zero_le _,Live.stop hp,fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k,S,hk,ht,hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1,Bool.false_eq_true,ite_false],h.2⟩)
    obtain ⟨l,T,hl,hu,hT⟩ := pull_gate ht rep' hs
    refine ⟨l,T,?_,hu,hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn,Bool.not_true,Bool.not_false,Bool.false_eq_true,ite_true,ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o,l⟩ := g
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
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons,List.map_append,List.map_singleton,run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool,a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs,Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0,b => b = roots
  | p + 1,c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R),Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op,bank,a,b,h,ha,hb,rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank,Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b),motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op,bank,a,b,h,ha,hb,rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0,zs => List.Perm [goal] zs
  | s + 1,zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)),allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op,ka,kb,a,b,rest,hd,q,h⟩ := h; exact ⟨op,ka,kb,a,b,rest,hd,q.trans p,h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op,ka,kb,a,b,rest,hd,List.Perm.refl _,h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws,Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs),motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op,ka,kb,a,b,rest,hd,p,h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass,List.map_cons,List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v,rfl⟩ := h; exact ⟨!v,rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv,Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h,inv_constant⟩
  by_cases h : Constant a
  · simp only [cost,h,this.mpr h,ite_true]
  · simp only [cost,h,show ¬Constant (inv a) from fun x => h (this.mp x),ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_,h⟩
  · exact Or.inr (Or.inr ⟨hu,(inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v,rfl⟩ := h; obtain ⟨w,rfl⟩ := g; cases op <;> exact ⟨_,rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v,Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p,bank,hp,from_constant op c ha hb,fun _ h => h,?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost,ca,cb,both_constant op ca cb,ite_true]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · simp only [cost,ca,cb,ite_true,ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1,_,Reach.two op hp ha hb,Or.inl (List.mem_cons_self ..),fun _ h => available_cons _ h,?_⟩
    simp only [cost,ca,cb,ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y,comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu,rfl⟩ | ⟨hu,rfl⟩
  · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
  · exact ⟨false,a,inv b,rfl,ha,avail_inv hu hb,rfl,cost_inv b⟩
  · exact ⟨false,inv a,b,rfl,avail_inv hu ha,hb,cost_inv a,rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next,Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v,Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op,x,y,e,hx,hy,cx,cy⟩ := comb_prime hd ha hb
  rw [e,← cx,← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next,Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p,bank,hp,hs _ (List.mem_cons_self ..),by simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,nc,ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q,W,hW,hv,hl⟩ := ih hp hsub
    exact ⟨q,W,hW,hv,by simpa only [mass,← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r,T,hT,hz,inc,le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q,W,hW,hv,hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q,W,hW,hv,?_⟩
    rw [mass_cons,mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit,table,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j,hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe,bit_bin,comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha,hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa,decide_eq_true bb,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb,ha,hj⟩)⟩
  · simp only [decide_eq_true aa,decide_eq_false bb,ite_true,Bool.false_eq_true,ite_false,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj),ha,hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_true bb,Bool.false_eq_true,ite_false,ite_true,Finset.mem_insert,Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb,fun ha => aa (ha ▸ hj),hj⟩⟩
  · simp only [decide_eq_false aa,decide_eq_false bb,Bool.false_eq_true,ite_false,Finset.mem_erase]
    exact ⟨fun ⟨_,_,hj⟩ => hj,fun hj => ⟨fun hb => bb (hb ▸ hj),fun ha => aa (ha ▸ hj),hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset,List.mem_singleton,Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid,kept]; rw [h]; exact ar
      · dsimp only [mid,kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin,kept_fin,er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf,nd⟩) (by rw [List.toFinset_cons,ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons,map_kept,map_kept,obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar,List.nodup_cons.mpr ⟨br,hr⟩⟩) hv
      rw [List.toFinset_cons,List.toFinset_cons,er,eqv]
      ext j
      simp only [Finset.mem_insert,Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb',ha',hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)),obs_neg,observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table,bit_prime,bit_table,bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b,rfl⟩ | ⟨rfl,hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg,← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S,a ∈ (bank.map table).map (nrm u)) :
    ∃ l V,l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V,a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k,S,by omega,run,sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons,List.map_cons,table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k',S',hk,run',sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl,h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l,V,hl,hr,hs⟩ := ih run' sub'
    exact ⟨l,V,by omega,hr,hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord,Bool.not_eq_true'] at hw; exact hw)
  rw [e,List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S,k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S,a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord,Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l,V,hl,hr,hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l,V,by omega,hr,?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map,Function.comp_def,table_observe,List.map_id']
  rw [e,nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S,bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),?_⟩
        intro beq
        exact hd (by rw [bit_bin,bit_bin,aeq,beq])
      · exact ⟨a,Finset.mem_insert_self ..,aeq⟩
    · exact ⟨v,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu),hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S,v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots,v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v,hv,hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S,bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_,Finset.mem_singleton_self _,pos,negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v,hv,hp,hn⟩ := ih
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
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k,k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row,bit r T ≠ bit s T ∧ ∀ v ∈ roots,v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots,Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k,S,hk,run,hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_,hs a⟩
    obtain ⟨r,s,hd,iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b,h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt,decide_true,Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi,decide_false,Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land,show Nat.pow 2 p = 2 ^ p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,Bool.and_true,hw,Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin,bit_W,bit_W,bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0,nbeq h1,nbeq h2]; simp only [Bool.cond_false,h0,h1,h2,ite_false]
    rw [tb_xor,tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e,allowed u e ∧ ∀ a b,bin o a b = bin e a b := by
  cases u
  · refine ⟨o,Or.inl ?_,fun _ _ => rfl⟩; simpa only [Bool.false_or,Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o,Or.inr ⟨rfl,h⟩,fun _ _ => rfl⟩
    · refine ⟨3,Or.inr ⟨rfl,by omega⟩,fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin,h0,h1,h2,Nat.reduceEqDiff,ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W,bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R,Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Bool.not_eq_true',List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,hne⟩,nd⟩,pr⟩,he⟩ := h
  have ess : ∀ a ∈ rootsW R,Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩ := he e hem
    refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,?_,?_⟩
    · rw [bit_W,bit_W]; intro eq; simp only [eq,bne_self_eq_false,Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
      rw [bit_W,bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true,beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT,?_,nd,?_,ess,?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord,this,Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord,this,Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r,s,hd,_⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh,bit_zero,bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh,bit_one,bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1,rootsW,List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64),(xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset,h.mem_erase_iff,Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws,∀ b ∈ ws,∀ d,allowed u d → ∀ ka kb,a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl,erase_fin (hn.erase _) b,erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase,Finset.mem_insert]
      exact ⟨fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj,haj,hj⟩ => ⟨hbj,haj,Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin,kept_fin,er,he,her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept,ite_true,List.mem_cons,not_or]; exact ⟨hab,ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_,kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons,ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd,eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw,kidW,kept,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw,Bool.cond_false,Bool.cond_true,List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl,h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl,h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin,List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1,List.length_map,kidRaw_len]
def nth : List α → Nat → Option α
  | [],_ => none
  | x :: _,0 => some x
  | _ :: xs,n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α},nth l n = some x → x ∈ l
  | [],_,_,h => by cases h
  | _ :: _,0,_,h => by cases h; exact List.mem_cons_self ..
  | _ :: _,_ + 1,_,h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l,x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil,fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc,Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _,fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc,Bool.and_eq_true,Nat.blt_eq] at h
      obtain ⟨i1,i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_,i1⟩,fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1,h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd,nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws,Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y,hy,e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem,decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW,List.map_map,Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons,restrict_kept,restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs,Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q,bs,hq,ht,hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig),(∀ r,bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R,Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1,v ∈ R
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P,Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply,rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this,h,Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply,rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this,h,Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact ⟨false,rfl⟩
      · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact ⟨true,rfl⟩
    simp only [cost,c,↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x,hx,h | ⟨hu,h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h,rf_zero]; exact Or.inr (Or.inl ⟨false,rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h,rf_dom dom]; exact Or.inr (Or.inl ⟨true,rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h,rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next,Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v,Available u bank v → Available u next v := by
  obtain ⟨e,he,heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb,heq,obs_bin,restrict_comb]
  obtain ⟨op,x,y,e1,hx,hy,_,_⟩ := comb_prime (d := e) he ha hb
  refine ⟨_,Reach.two op hr hx hy,fun v hv => available_cons _ (hP v hv),?_,fun v hv => available_cons _ hv⟩
  rw [hn,e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false,rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next,Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank,hr,hP⟩
  | cons c cs ih =>
    have big : ∃ next,Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_,Reach.two false hr (Or.inr (Or.inl ⟨false,rfl⟩)) (Or.inr (Or.inl ⟨false,rfl⟩)),fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next,h1,h2,h3,_⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next,h1,fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next,h1,this⟩ := big
    obtain ⟨out,o1,o2⟩ := ih h1 this
    exact ⟨out,by rw [List.length_cons,show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1,o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def cutNorm (u : Bool) (d v : Nat) : Nat :=
  let nv := Nat.xor d v
  if u && Nat.blt nv v then nv else v
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  P.contains (cutNorm u d m)
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [],acc => some acc
  | v :: vs,acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) := by
  have hp : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) = true ∨
      avD u d P (Nat.land v d) = true := by
    simpa only [Bool.or_eq_true] using h
  rcases hp with hc | ha
  · exact av_ok dom hP (by unfold av; dsimp only; rw [hc,Bool.true_or])
  · have hm : cutNorm u d (Nat.land v d) ∈ P := by
      simpa only [avD,List.contains_eq_mem,decide_eq_true_eq] using ha
    have got := hP _ hm
    rw [← rf_land dom v]
    unfold cutNorm at got
    dsimp only at got
    split at got
    · rename_i hn
      rw [rf_xor dom] at got
      simp only [Bool.and_eq_true] at hn
      have out := avail_inv hn.1 got
      rwa [inv_inv'] at out
    · exact got
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat),cutRest u d P l acc = some s0 →
      (∀ v ∈ l,Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [],acc,s0,h => by
    simp only [cutRest,Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv),by rw [sumc,Nat.add_zero]; exact h⟩
  | v :: vs,acc,s0,h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha,Bool.false_eq_true,↓reduceIte] at h; cases h
      · simp only [ha,↓reduceIte] at h
        obtain ⟨ih1,ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_,?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha,Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false,Nat.add_eq,Nat.zero_add]; exact ih2
    · simp only [hc,↓reduceIte] at h
      obtain ⟨ih1,ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc,Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true,Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons,mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r,bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC,kept,Bool.cond_false,Bool.false_eq_true,ite_false,Nat.zero_add,Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_cons,List.map_map,Function.comp_def,RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)),(∀ r,bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank,Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f,roots,bank,dom,nc,hr,hP,lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1,hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and,hka rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and,hkb rfl,Bool.not_true],Bool.false_eq_true,↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0,e1,e2,e3]; omega
    have key : ∃ q bank',Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v,Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Nat.blt_eq] at h
        obtain ⟨⟨ha',hb'⟩,hlt⟩ := h
        obtain ⟨next,n1,n2,n3,n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_,next,n1,n2,n3,n4,?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz,↓reduceIte,Nat.blt_eq] at h
        refine ⟨_,bank,hr,hP,avD_ok dom hP hz,fun _ h => h,?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q,bank',r1,r2,r3,hadv,r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)),Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map,mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0,0,[],false)
  (s.1,s.2.1,c.2.length,(mkPool u (initPool s.1 s.2.2.1) c.2).map (cutNorm u s.1))
theorem cutNorm_pool {u d} {f : Row → Row} {bank P} (dom : ∀ r,bit (f r) (W d) = true)
    (hP : PS u f bank P) : PS u f bank (P.map (cutNorm u d)) := by
  intro v hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
  unfold cutNorm
  dsimp only
  split
  · rename_i hn
    rw [rf_xor dom]
    simp only [Bool.and_eq_true] at hn
    exact avail_inv hn.1 (hP x hx)
  · exact hP x hx
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z,SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z),CutP u R T c := by
  intro c hc
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0,0,[],false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f,roots,dom,base,nc,lo⟩,hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) := by
    intro v hv'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank,b1,b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f,roots,bank,dom,nc,by simpa only [mkCut,Nat.zero_add] using b1,
    by simpa only [mkCut] using cutNorm_pool dom b2,lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename,bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r,hr⟩ := onto ⟨j,hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j,hj⟩ a = bit ⟨j,hj⟩ b
  rw [bit_rename,bit_rename,hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j,hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j,hj⟩).symm)
  · exact (bit_rename f one ⟨j,hj⟩).trans ((bit_one _).trans (bit_one ⟨j,hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz,fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)),fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v,hv,eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert,rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row),swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W,bit_rename,bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor,tb_lor,s1,s2,tb_land,tb_land,tb_land]
  rw [e]
  rcases (swap_facts ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true,Bool.and_false,Bool.or_false]
    · rw [h3]; simp only [Bool.and_false,Bool.or_false,Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1,h4,h5,decide_eq_true h2]
    simp only [Bool.and_false,Bool.and_true,Bool.true_and,Bool.false_or,Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1,h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd,Bool.false_and,Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false,Bool.false_or,Bool.and_true]
    · rw [h3]; simp only [Bool.and_false,Bool.false_or,Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l,i < 5) {a b : Nat},W (permN l a) = W (permN l b) → W a = W b
  | [],_,_,_,h => h
  | i :: l,hl,a,b,h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l,j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a,swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename,bit_rename,(swap_facts ⟨i,hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l,i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l,j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1,e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r,(swap_facts ⟨i,hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset,List.mem_map,Finset.mem_image,exists_exists_and_eq_and,swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n,bit p T = true → bit n T = false → ∃ v,owns v p n) ∧
  (∀ v p n,owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n,owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n',owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n,bit p T = true → bit n T = false → ∃ v,H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false,?_,?_,?_,?_⟩⟩
  · intro p n hp hn; exact ⟨T,rfl,hp,hn⟩
  · rintro v p n ⟨rfl,hp,hn⟩; exact ⟨Finset.mem_singleton_self _,hp,hn⟩
  · rintro v w p n ⟨rfl,_⟩ ⟨rfl,_⟩; rfl
  · rintro v p n p' n' ⟨rfl,hp,_⟩ ⟨_,_,hn⟩; exact ⟨rfl,hp,hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row),(if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own,?_,?_,?_,?_⟩⟩
  · intro p n hp hn
    obtain ⟨v,hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_,Or.inr ⟨?_,rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v,Or.inl ⟨hm,hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm,hv⟩ | ⟨hv,rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm),(H.valid hv).2⟩
    · obtain ⟨_,hp,hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true,Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self ..,hp.1,hna⟩
        · rw [hna] at hn; simp only [Bool.true_and,Bool.true_eq_false,ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..),hp.2,hn⟩
      · simp only [Nat.reduceEqDiff,ite_false,ite_true,Bool.or_eq_true,Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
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
      by_cases h : d = 0
      · simp only [h,ite_true] at e2 ⊢; exact e2
      · simp only [h,ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl,_⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U,a,b,d,hd,rfl,_,_,hab,hfresh,tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h,_⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1),ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0,Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0,Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a,[] => (true,a)
  | a,w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false,0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64),H.owns (W a) ⟨p,hp⟩ ⟨n,hn⟩ := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true'] at h
  obtain ⟨⟨hp,hn⟩,hl⟩ := h
  refine ⟨hp,hn,?_⟩
  obtain ⟨v,hv⟩ := H.total ⟨p,hp⟩ ⟨n,hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm,h1,h2⟩ := H.valid hv
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not,Ne.symm h,not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,hwp,Bool.false_and,shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and,Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land,tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp,shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq,shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip,shl1_tb_ne hiq,Bool.or_false,Bool.and_false]
    rw [heq,Nat.beq_refl]
  · simp only [Bool.true_and,Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land,tb_lor,hwq,shl1_tb_self,Bool.or_true,Bool.true_and,shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws,(Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl,fun _ hw => False.elim (by cases hw),Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc,Bool.false_eq_true,↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1,ih2,ih3⟩ := ih a h
      refine ⟨ih1,fun x hx hcx => ?_,?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc,↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0,Bool.false_eq_true,↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw,Bool.false_eq_true,↓reduceIte] at h
        · simp only [haw,↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1,ih2,ih3⟩ := ih a h
          refine ⟨ih1,fun x hx hcx => ?_,?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0,Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0,↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1,ih2,_⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha,fun x hx hcx => ?_,Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l,Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only,Bool.and_eq_true,Nat.blt_eq,List.all_eq_true,Bool.or_eq_true,Bool.not_eq_true']
  refine ⟨⟨hp,hn⟩,fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn,hwp,hwn]; rfl),Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l,x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd,List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd,List.length_map]; omega)
  simp only [kwOK,tbF_eq,Bool.and_eq_true,Bool.not_eq_true',Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp,hn⟩,hq1⟩,hp1⟩,hq2⟩,hp2⟩,t1⟩,t2⟩,t3⟩,t4⟩,t5⟩,t6⟩ := hT
  have ne_T : ∀ x y,T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1,hrest⟩ := h
  obtain ⟨_,cov1,mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_,_,o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_,_,o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc,Bool.cond_false,Bool.and_eq_true,Bool.not_eq_true'] at hrest
    obtain ⟨hr2,hneq⟩ := hrest
    obtain ⟨_,cov2,mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_,_,o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_,_,o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this,Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc,Bool.cond_true,Bool.not_eq_true',bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W,bit_W] at v
    rw [v.1,v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add,Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and,Nat.zero_testBit,Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv,h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two,Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor,Nat.testBit_zero,Nat.testBit_zero,Nat.testBit_zero,Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1,h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero,decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero,Nat.testBit_zero,h1,h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor,Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he,Nat.testBit_xor,Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land,Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi,decide_true,Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi,hv0,decide_false,Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb,Nat.testBit_two_pow_sub_one]
  simp only [hi,decide_true,Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K,m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt,decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx,hlt,hb⟩)
      · rfl
    · simp only [hlt,decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq,Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0,x,_ => by simp only [mkRep,Nat.zero_mul,Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1,x,hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add,Nat.mul_one,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m),Nat.succ_mul,Nat.pow_add,Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x,Nat.add_mul,Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat),x < 2 ^ N → ∀ i j,i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0,_,_,i,_,hi,_ => by omega
  | m + 1,x,hx,i,j,hi,hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,← Nat.mul_assoc,Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x,Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e,Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul,Nat.zero_add,hj,ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge,↓reduceIte]
      rw [Nat.succ_mul,Nat.add_assoc,Nat.add_comm N j,← Nat.add_assoc,Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil,packU,List.length_nil,Nat.zero_mul,Nat.pow_zero,Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons,packU,List.length_cons,Nat.succ_mul,tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [],_,_,hi,_ => by simp only [List.length_nil,Nat.not_lt_zero] at hi
  | p :: ps,i,j,hi,hj => by
    simp only [List.map_cons,packU,tb_lor,tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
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
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1,Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft,Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge,Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat,packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil,packVraw,List.length_nil,Nat.pow_zero,Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons,packVraw,List.length_cons,Nat.pow_succ,tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [],_,hj => by simp only [List.length_nil,Nat.not_lt_zero] at hj
  | q :: qs,j,hj => by
    simp only [List.map_cons,packVraw,tb_lor,tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one,decide_false,Bool.false_and]
      rw [h2,Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1,Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm,Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp,Bool.true_and,Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons,Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx,hidx,htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0,Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l,if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v,hv,hvp,hvq⟩ := mono_row_difference run rfl (r := ⟨P[i],hpi.1⟩) (s := ⟨Q[j],hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp,hvq,Bool.not_true,Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v,hv,hne'⟩ := live_row_difference run (r := ⟨P[i],hpi.1⟩) (s := ⟨Q[j],hqj.1⟩)
      (by rw [bit_W,bit_W,hpi.2,hqj.2]; decide)
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W,bit_W]; exact hw0 x hx
inductive Index (α : Type)
  | leaf (items : List α)
  | branch (mid : Nat) (left right : Index α)
def makeIndex : Nat → Nat → List α → Index α
  | 0,_,xs => .leaf xs
  | fuel + 1,n,xs =>
    if Nat.ble n 8 then .leaf xs else
      let mid := Nat.div n 2
      .branch mid (makeIndex fuel mid (xs.take mid)) (makeIndex fuel (Nat.sub n mid) (xs.drop mid))
def toC16 (l : List α) : Index α := makeIndex 16 l.length l
def get16 : Index α → Nat → Option α
  | .leaf xs,i => nth xs i
  | .branch mid l r,i => if Nat.blt i mid then get16 l i else get16 r (Nat.sub i mid)
def Index.flatten : Index α → List α
  | .leaf xs => xs
  | .branch _ left right => left.flatten ++ right.flatten
theorem index_get_mem {tree : Index α} {i : Nat} {x : α} (h : get16 tree i = some x) :
    x ∈ tree.flatten := by
  induction tree generalizing i with
  | leaf xs => exact nth_mem h
  | branch mid left right hl hr =>
    simp only [get16] at h
    split at h
    · exact List.mem_append_left _ (hl h)
    · exact List.mem_append_right _ (hr h)
theorem makeIndex_flat (xs : List α) (fuel n : Nat) : (makeIndex fuel n xs).flatten = xs := by
  induction fuel generalizing xs n with
  | zero => rfl
  | succ fuel ih =>
    simp only [makeIndex]
    split
    · rfl
    · simp only [Index.flatten,ih,List.take_append_drop]
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l :=
  makeIndex_flat l 16 l.length ▸ index_get_mem h
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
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
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl),get16 nx (Nat.mod d nl) with
    | some l,some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _,_ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_,_,_,kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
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
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs => some hs
  | (b,ub,vb,kbM) :: bs,_ :: bsWs,_ :: sfs,prefK,hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _,_,_,_,hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [],_,_,_,hs => some hs
  | (a,ua,va,kaM) :: as,_ :: asWs,_ :: sfs,prefK,hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _,_,_,_,hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w,uw,vw',bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM)
    (perms : List (List Nat)) (nx : Index (List Nat))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : Index CutV) (kwms : Index KwM) (perms : List (List Nat)) (nx : Index (List Nat)) :
    List (List Nat) → List Nat → Bool
  | [],_ => true
  | s :: ss,hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts,CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts,CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK,tbF_eq,Bool.and_eq_true] at h
  exact ⟨hc,h.1.1.1,h.1.1.2,h.1.2,h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} {ct : Index CutV} {nx : Index (List Nat)} (ht : TabsP u R T t)
    (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next)
    (hn : ∀ s ∈ next,Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1,Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2,Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 nx (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1,hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1,hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen,hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb,mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel,Bool.cond_false,List.all_eq_true] at hall0; exact hall0
            · rw [hel,Bool.cond_true,List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l,j < 5 := by
            simp only [symOK,Bool.and_eq_true,List.all_eq_true,Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset,List.mem_map] at hv
            obtain ⟨y,hy,rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x,hx,rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y,hy,he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y,hy,by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat,(kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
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
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp,List.length_map,List.length_map,Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (hnx ▸ index_get_mem hn1)
    · rw [h2,Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu,ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at hkwu
          obtain ⟨hu,hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,List.length_map,bl,Bool.cond_true,Bool.cond_false,Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1,Bool.cond_true] at hi
    cases hg : get16 ct i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (hct ▸ index_get_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor,Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu,Bool.false_eq_true,ite_false,ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1,hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w,packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw',hu,Bool.cond_false,hall]; exact sub_allM_lt
    · simp only [vw',hu,Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw,hvw',hkw,hw,fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj,packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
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
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws,WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [],_ => kmCov_zero u P Q
  | x :: xs,hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor,Nat.zero_testBit,Bool.or_false]
      rw [List.headD_cons,List.map_cons,← hlz,← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons,List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu,ite_true,ite_false,Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt,fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu,ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu,Bool.cond_false,Bool.cond_true,Bool.false_eq_true,ite_false,ite_true] at hm ⊢
  · rw [tb_land,sub_allM_tb hv_lt hlt_idx,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
  · rw [tb_xor,eu,ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1,h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW,kept,Bool.false_eq_true,ite_true,ite_false,List.map_append,List.map_cons,List.map_nil,List.toFinset_append,List.toFinset_cons,List.toFinset_nil,Finset.mem_union,Finset.mem_insert,Finset.notMem_empty,or_false] <;> simp only [or_comm,or_left_comm,or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next) (hn : ∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb,x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc,Bool.false_eq_true,↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hct hnx hn ho4 nk sub hi
  · simp only [Bool.or_eq_true,Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next) (hn : ∀ sx ∈ next,Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h,_⟩
      · simpa only [opOK,Bool.false_or,Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept,ite_true,List.mem_cons,not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_,kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb,x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z,nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := ct
  set kwms := toC16 (t.kws.map mkKwM)
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hct hnx hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {ct : Index CutV} {nx : Index (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next) (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s,x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a,ua,va,kaM)) (hb : WInv u t.mts t.xts (b,ub,vb,kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hct hnx hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true,↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf,_⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land,tb_land,tb_lor,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land,tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land,tb_lor,tb_land,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor,tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_,h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and,Nat.testBit_and,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land,tb_land]; exact ⟨rfl,rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or,Nat.testBit_or,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor,tb_lor]; exact ⟨rfl,rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb,sub_land_tb,ha_u i j hi hj,hb_u i j hi hj,ha_v i j hi hj,hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns,Bool.false_eq_true,↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb,sub_land_tb,hb_u i j hi hj,ha_u i j hi hj,hb_v i j hi hj,ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor,tb_land,tb_xor,tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl,by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : Index CutV} {kwms : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws,∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl,WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst,List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs,tlWs,Nat.lor prefK sf,hs,hs1,?_,?_,hpk_eq⟩
            · rw [htlWs,List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW,bW,kRest,hs',hs_r,hp'.trans ?_,hk',hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : Index CutV} {kwms : Index KwM}
    {perms : List (List Nat)} {nx : Index (List Nat)} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws,WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws,∀ y ∈ ws,x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl,WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat),suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons x.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW,bW,kRest,hs',hs_r,(List.Perm.cons y.1 hp').trans ?_,hk',hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩ | ⟨pW,bW,kRest,hs',hs_r,hp',hk',hpk'⟩
            · exact Or.inl ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
            · exact Or.inr ⟨pW,bW,kRest,hs',hs_r,hp'.trans hm,hk',hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next)
    (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre,Bool.not_false,↓reduceIte] at h; cases h
  · simp only [hpre,Bool.not_true,Bool.false_eq_true,↓reduceIte] at h
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at hpre
    obtain ⟨ha,hT⟩ := hpre
    obtain ⟨nd,ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x,hx,e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x,hx,Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo,WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a,ham,rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c,hcm,rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo,xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa,hxa,e⟩ := List.mem_map.mp ham
      exact ⟨xa,hxa,e⟩
    have hc_ex : ∃ xc ∈ winfo,xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc,hxc,e⟩ := List.mem_map.mp hcm
      exact ⟨xc,hxc,e⟩
    obtain ⟨xa,hxa,exa⟩ := ha_ex
    obtain ⟨xc,hxc,exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa,exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1,u1,v1,k1) → WInv u t.mts t.xts (p2,u2,v2,k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length ct (toC16 (t.kws.map mkKwM)) t.perms nx
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hct hnx hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩ | ⟨pW,bW,kRest,hs',hs_r,hperm,hkR,hpk⟩
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff]
      rw [e]; exact r
    · rw [hfst,List.nil_append,exa,exc] at hperm
      rw [exa,exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons,List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq,List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.length_cons,lenr] at h <;> simp only [bl,Bool.cond_true,Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb,bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept,Bool.false_eq_true,ite_true,ite_false,List.toFinset_cons,Finset.mem_insert,List.mem_toFinset,rp.mem_iff,or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} {ct : Index CutV} {nx : Index (List Nat)} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hct : ct.flatten = t.cuts) (hnx : nx.flatten = next)
    (hn : ∀ sx ∈ next,Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      ct (toC16 (t.kws.map mkKwM)) t.perms nx Ws hs = true →
    LevelN u T (k + 1) Ws
  | [],_,_,_,h => by cases h
  | s :: ss,hs,hl,st,hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        ct (toC16 (t.kws.map mkKwM)) t.perms nx s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hct hnx hn h1
      · exact levelLoop_ok hB ht hct hnx hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : Index CutV) (kwms : Index KwM) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts.flatten = t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfgOf {u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hf : Index.flatten cuts = t.cuts)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpow⟩,hblk⟩,hrep⟩,hall⟩,hPM⟩,hQM⟩ := hc
  exact ⟨hB,ht,Nat.eq_of_beq_eq_true h0,Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM,Nat.eq_of_beq_eq_true hN,Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk,Nat.eq_of_beq_eq_true hrep,Nat.eq_of_beq_eq_true hall,
    hPM,hQM,hf,rfl⟩
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) :=
  mkDagCfgOf hB ht (makeIndex_flat t.cuts 16 t.cuts.length) hc
theorem levelStep_index {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx.flatten = next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact levelLoop_ok hB ht ecuts hnx hI Wpart hs h
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart :=
  levelStep_index hs hC hI hnl (hnx.symm ▸ makeIndex_flat next 16 next.length) h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0,1,2,3,4,5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList,List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64,PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat),(if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0,_⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1,_⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2,_⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3,_⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4,_⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5,_⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row,bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf,sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read,execute_bits _ _ _ (fun g hg => (h g hg).1),sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64,Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0,_⟩ => b0 | ⟨1,_⟩ => b1 | ⟨2,_⟩ => b2 | ⟨3,_⟩ => b3 | ⟨4,_⟩ => b4 | ⟨5,_⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1,h2,h3,h4,h5,Nat.mod_eq_of_lt (by omega),Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  match i with
  | ⟨0,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5,_⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0,_⟩ => rfl | ⟨1,_⟩ => rfl | ⟨2,_⟩ => rfl | ⟨3,_⟩ => rfl | ⟨4,_⟩ => rfl | ⟨5,_⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)),heq',theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0,1,2,3,4,5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates,isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool,C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k,k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j,hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp,hb0,Bool.false_eq_true,ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht,nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp,hb0,ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw,Bool.true_and,ite_true]
      apply bit_ext; intro r; rw [bit_neg,bit_W,bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor,hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq,hnorm] at out
  obtain ⟨k,S,hk,run,sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r,s,hd,iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k,hk,eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0,1,2,3,4,5] E = true) (low : LowN u [0,1,2,3,4,5] T L) :
    ∀ k,k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q,bank,built,hit,_⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval,List.all_eq_true,List.mem_map,id_eq]; rintro h1 _ ⟨i,hi,rfl⟩; exact hle i (h1 _ ⟨i,hi,rfl⟩)
  · simp only [GateOp.eval,List.any_eq_true,List.mem_map,id_eq]; rintro ⟨_,⟨i,hi,rfl⟩,h1⟩; exact ⟨_,⟨i,hi,rfl⟩,hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i,a.getD i false = true → b.getD i false = true) :
    ∀ i,(gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs,g.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs,isNot g = false) :
    ∀ g ∈ gs,g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot,h,Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post,gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre,isNot x = false) ∧ (∀ x ∈ post,isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨pre,g',post,eq,hg',hp,hq⟩ := ih h
      refine ⟨g :: pre,g',post,by rw [eq]; rfl,hg',?_,hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg,↓reduceIte] at h
      refine ⟨[],g,gs,rfl,hg,fun _ h' => False.elim (List.not_mem_nil h'),?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i,(List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn,hi6]),List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and,hi,Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i,(wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega),List.getElem_append_left hltb,← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen,List.getD_eq_getElem _ _ (by simp only [List.length_append,List.length_cons,List.length_nil,Nat.lt_add_one]),List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i,wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil,List.headD_nil,GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin,List.map_cons,List.headD_cons,GateOp.eval,Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons,List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false,List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0,1,2,3,4,5] E = true)
    (hf : LowN true [0,1,2,3,4,5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0,1,2,3,4,5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK,Bool.and_eq_true,Nat.blt_eq,Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01'⟩,h12'⟩,h23'⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C,legal,hs,correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64),C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p,hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates,isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre,g,post,eqg,hgnot,hpre,hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post,q.op ∈ ({GateOp.and,GateOp.or,GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot,hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat,C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg,List.foldl_append,List.foldl_cons]
      have hpre01 : ∀ i,(preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i,(preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i,(preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW,stepW]; rw [wires_len,wires_len]; simp only [x,List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append,List.length_cons,List.length_nil,l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append,List.length_cons,List.length_nil,l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k,hk,run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n + 1,w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)

def mapCode (m i : Nat) : Nat := Nat.mod (Nat.div m (Nat.pow 16 i)) 16
def mapValue (c r : Nat) : Bool :=
  bif Nat.blt c 2 then Nat.beq c 1
  else tbF (xN (Nat.sub (Nat.div c 2) 1)) r ^^ tbF c 0
def mapRow (m r : Nat) : Nat :=
  Nat.mod ((List.range 6).foldl (fun q i =>
    q + (if mapValue (mapCode m i) r then Nat.pow 2 i else 0)) 0) 64

def mapSliceChk (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat)
    (vs : List Nat) (m : Nat) (fl : Bool) : Bool :=
  vs.all R.contains &&
  R.all (fun i => let c := mapCode m i
    (Nat.blt c 2 || R'.contains (Nat.sub (Nat.div c 2) 1)) &&
    (List.range 64).all (fun r => tbF (xN i) (mapRow m r) == mapValue c r)) &&
  (List.range 64).all (fun r => let q := mapRow m r; tbF d q && ((tbF T q ^^ fl) == tbF G r))
theorem mkMap {R T R' E' G d k vs m fl} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : mapSliceChk R T R' G d vs m fl = true) : SliceProp true R T (d,k,vs,fl) := by
  have bp := baseOK_ok b
  simp only [mapSliceChk,Bool.and_eq_true,Bool.or_eq_true,List.all_eq_true,
    List.contains_eq_mem,List.mem_range,decide_eq_true_eq,beq_iff_eq,tbF_eq] at h
  obtain ⟨⟨hv,hm⟩,ht⟩ := h
  let f : Row → Row := fun r => ⟨mapRow m r,Nat.mod_lt _ (by decide)⟩
  have hd (r : Row) : bit (f r) (W d) = true := (bit_W _ _).trans (ht r.val r.isLt).1
  have hs : ∀ a ∈ rootsW R,Available true ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hj,he⟩ := hm i hi
    let c := mapCode m i
    change Nat.blt c 2 = true ∨ Nat.sub (Nat.div c 2) 1 ∈ R' at hj
    change ∀ r < 64,_ = mapValue c r at he
    cases hc : Nat.blt c 2 with
    | true =>
      refine Or.inr (Or.inl ⟨Nat.beq c 1,?_⟩)
      funext r
      change bit (f r) (W (xN i)) = Nat.beq c 1
      rw [bit_W]
      exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_true])
    | false =>
      have hj' := hj.resolve_left (fun hbad => by rw [hc] at hbad; cases hbad)
      let j := Nat.sub (Nat.div c 2) 1
      have av : Available true ((rootsW R').map observe) (observe (W (xN j))) :=
        Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hj'))
      have e : restrictRows f (observe (W (xN i))) = fun r => bit r (W (xN j)) ^^ tbF c 0 := by
        funext r
        change bit (f r) (W (xN i)) = (bit r (W (xN j)) ^^ tbF c 0)
        rw [bit_W,bit_W]
        exact (he r.val r.isLt).trans (by simp only [mapValue,hc,Bool.cond_false,j,tbF_eq])
      rw [e]
      cases hp : tbF c 0
      · simp only [Bool.xor_false]
        exact av
      · simp only [Bool.xor_true]
        exact avail_inv rfl av
  have e : restrictRows f (observe (W T)) = if fl then inv (observe (W G)) else observe (W G) := by
    funext r
    have hr := (ht r.val r.isLt).2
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
    · exact observe_proper bp.2.2.2.2.2
    · intro hc
      apply observe_proper bp.2.2.2.2.2
      rw [← inv_inv' (observe (W G))]
      exact inv_constant hc
  · rw [e]
    cases fl
    · exact lo
    · intro p bank hp ha
      change Available true bank (inv (observe (W G))) at ha
      have hh := avail_inv rfl ha
      rw [inv_inv'] at hh
      exact lo p bank hp hh
theorem lowerOfSlice {R T d k vs fl} (h : SliceProp true R T (d,k,vs,fl)) :
    LowN true R T k := by
  obtain ⟨⟨f,roots,_,hs,_,hlo⟩,_⟩ := h
  intro p bank hp ha
  have liftAvailable {src dst} (h : ∀ a ∈ src,Available true dst (restrictRows f a)) {a}
      (ha : Available true src a) : Available true dst (restrictRows f a) := by
    rcases ha with h1 | ⟨b,rfl⟩ | ⟨_,h1⟩
    · exact h a h1
    · exact Or.inr (Or.inl ⟨b,rfl⟩)
    · have hi := avail_inv rfl (h (inv a) h1)
      change Available true dst (inv (inv (restrictRows f a))) at hi
      rwa [inv_inv'] at hi
  have liftReach : ∀ q ws,Reach true ((rootsW R).map observe) q ws →
      ∃ dst,Reach true (roots.map observe) q dst ∧
        ∀ a ∈ ws,Available true dst (restrictRows f a) := by
    intro q ws run
    induction run using Reach.ind with
    | start =>
      refine ⟨_,Reach.start,?_⟩
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact hs x hx
    | @two p bank a b op hr h1 h2 ih =>
      obtain ⟨dst,hd,hv⟩ := ih
      refine ⟨_,Reach.two op hd (liftAvailable hv h1) (liftAvailable hv h2),?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · have eq : restrictRows f (combine op a b) = combine op (restrictRows f a) (restrictRows f b) := by
          cases op <;> rfl
        rw [eq]
        exact Or.inl (List.mem_cons_self ..)
      · exact available_cons _ (hv a ha)
  obtain ⟨dst,hr,hv⟩ := liftReach p bank hp
  exact hlo p dst hr (liftAvailable hv ha)

def U (b n : Nat) (ws : List Nat) : List Nat := hintWords b n ws
def gateFields (w : Nat) : Nat × Nat × Nat :=
  (Nat.mod w 4,Nat.mod (Nat.div w 4) 8,Nat.mod (Nat.div w 32) 8)
def C (len b n : Nat) (ws : List Nat) : List (Nat × List (Nat × Nat × Nat)) :=
  ((U b n ws).take len).map fun w =>
    let s := Nat.div w 1048576
    let a := gateFields w
    let d := gateFields (Nat.div w 256)
    (Nat.div s 4,match Nat.mod s 4 with
      | 0 => []
      | 1 => [a]
      | _ => [a,d])
def wireRows (dict : Index Nat) (bound : Nat) : List Nat → List Nat → List (List Nat)
  | [],acc => [acc.reverse]
  | x :: xs,acc =>
    if Nat.blt x bound then wireRows dict bound xs ((get16 dict x).getD 0 :: acc)
    else
      let row := acc.reverse
      row :: wireRows dict bound xs ((row.take (Nat.sub x bound)).reverse)
def F (dict : Index Nat) (bound : Nat) (ws : List Nat) : List (List Nat) :=
  wireRows dict bound ws []
abbrev L := LevelN true
abbrev I := @Index.branch (List Nat)
abbrev B := @Index.leaf (List Nat)
abbrev Z := LevelN_nil true
theorem A {T k d e} (hd : L T k d) (he : L T k e) : L T k (d ++ e) := LevelN_append hd he
theorem S {T R E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms k prev nl} {nx : Index (List Nat)}
    (hc : DagCfg true R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hp : L T k prev) (hn : nl = prev.length) (hx : nx.flatten = prev)
    (d : List (List Nat)) (hs : List Nat)
    (h : levelLoop true T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx d hs = true) :
    L T (k + 1) d :=
  levelStep_index hs hc hp hn hx h
inductive Code
  | val (value : Nat)
  | join (left right : Code)
abbrev V := Code.val
abbrev J := Code.join
def readCode : Code → Nat → Nat × Nat
  | .val v,w => (v,w)
  | .join l r,w =>
    if Nat.beq (Nat.mod w 2) 0 then readCode l (Nat.div w 2) else readCode r (Nat.div w 2)
def readCodes (tree : Code) (escape b : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | fuel + 1,w =>
    if Nat.ble w 1 then [] else
      let (v,rest) := readCode tree w
      if Nat.beq v escape then Nat.mod rest b :: readCodes tree escape b fuel (Nat.div rest b)
      else v :: readCodes tree escape b fuel rest
def Y (tree : Code) (escape b : Nat) (ws : List Nat) : List Nat :=
  ws.flatMap (readCodes tree escape b 512)
abbrev GoodSlices R T (ss : List SliceD) := ∀ s ∈ ss,SliceProp true R T s
theorem zNil {R T} : GoodSlices R T [] := fun _ h => by cases h
theorem zCons {R T s ss} (h : SliceProp true R T s) (hs : GoodSlices R T ss) :
    GoodSlices R T (s :: ss) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx
theorem zAppend {R T a b} (ha : GoodSlices R T a) (hb : GoodSlices R T b) :
    GoodSlices R T (a ++ b) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact ha x hx
  · exact hb x hx
abbrev TC := List (Nat × List (Nat × Nat × Nat))
abbrev Bp T R E := baseOK T R E = true
abbrev Lo R T k := LowN true R T k
abbrev Cf R T E (t : Tabs) q p n ct :=
  DagCfg true R T E t q q (2 ^ n - 1) p n (2 ^ n) (mkRep n p) (2 ^ (p * n) - 1)
    (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) ct (.leaf [])
def cutIndex (z : List SliceD) (b : Index (Nat × List (Nat × Nat × Nat))) : Index CutV :=
  match b with
  | .leaf xs => .leaf (xs.map (mkCut true z))
  | .branch k l r => .branch k (cutIndex z l) (cutIndex z r)
abbrev IC := @Index.branch (Nat × List (Nat × Nat × Nat))
abbrev BC := @Index.leaf (Nat × List (Nat × Nat × Nat))
theorem cutIndex_flat (z b) : (cutIndex z b).flatten = b.flatten.map (mkCut true z) := by
  induction b with
  | leaf => rfl
  | branch k l r hl hr =>
    simp only [cutIndex,Index.flatten,hl,hr,List.map_append]

def Wd : Index Nat := (.branch 207 (.branch 103 (.branch 51 (.branch 25 (.branch 12 (.branch 6 (.leaf [0xeeee,0xf0f0,0xfcfc,0x30303030,0xaaaaaaaa,0xaaaaeeee]) (.leaf [0xcccccccc,0xd0d0d0d0,0xeeeeeeee,0xf0f0f0f0,0xf2f2f2f2,0xfafafafa])) (.branch 6 (.leaf [0xfcfcfcfc,0xffffaaaa,0xfffff0f0,0xee000000ee,0xf0000000f0,0xe0eeeeeeeee]) (.leaf [0x303000003030,0x505000005050,0x545400005454,0x555500005050,0xaaaa0000aaaa,0xaaaa0000fafa,0xaaaaf0f0fafa]))) (.branch 13 (.branch 6 (.leaf [0xcccc0000cccc,0xcccc0000eeee,0xcccc0000fcfc,0xccccaaaaeeee,0xccccf0f0fcfc,0xdcdc0000dcdc]) (.leaf [0xe0e00000e0e0,0xe0e0f0f0f0f0,0xecec0000ecec,0xeeee0000eeee,0xf0f000000000,0xf0f00000c0c0,0xf0f00000f0f0])) (.branch 6 (.leaf [0xfafa0000aaaa,0xfafa0000fafa,0xfcfc0000cccc,0xfcfc0000fcfc,0xfefe0000fefe,0xffff0000aaaa]) (.leaf [0xffff0000cccc,0xffff0000f0f0,0xffff0000fafa,0xffff0000fcfc,0xe000e00ee00ee,0x55005500500050,0xaa00aa00aa00aa])))) (.branch 26 (.branch 13 (.branch 6 (.leaf [0xaaaaaa00aaaaaa,0xcc00cc00cc00cc,0xf000f000000000,0xf000f000f000f0,0xfa00fa00fa00fa,0xfc00fc00fc00fc]) (.leaf [0xff000000ff0000,0xff00aa00ff00aa,0xff00f000ff0000,0xff00f000ff00f0,0xff00ff00000000,0xff00ff00f000f0,0xa0a0a0a0a0a0a0a])) (.branch 6 (.leaf [0xa0a0a0aaaaaaaaa,0xa0a0e0eaaaaeeee,0xaaa0aaa0aaa0aaa,0xc0c0c0c0c0c0c0c,0xc0c0c0ccccccccc,0xc0c0c0cfcfcfcfc]) (.leaf [0xc0c0e0ecccceeee,0xe0e0e0e0e0e0e0e,0xe0e0e0eeeeeeeee,0xeee0eee0eee0eee,0xf000f000f000f00,0xf0a0f0a0f0a0f0a,0xf0f0f0f00000000]))) (.branch 13 (.branch 6 (.leaf [0xf0f0f0ff0f0f0f0,0xf0f0f0ffafafafa,0xfff00000fff0000,0xfff0aaa0fff0aaa,0xfff0ccc0fff0ccc,0x1010101050505050]) (.leaf [0x2020202020202020,0x20202020f0f0f0f0,0x2222222222222222,0x222222222a2a2a2a,0x2222222232323232,0x22222222a2a2a2a2,0x22222222aaaaaaaa])) (.branch 6 (.leaf [0x22222222f2f2f2f2,0x22222222fafafafa,0x2222aaaa2222aaaa,0x2222f2f222222222,0x22aa22aa22aa22aa,0x22ff222222ff2222]) (.leaf [0x2a2a2a2a2a2a2a2a,0x3030303000000000,0x3030303030303030,0x30303030f0f0f0f0,0x3232323222222222,0x3232323232323232,0x32323232fafafafa]))))) (.branch 52 (.branch 26 (.branch 13 (.branch 6 (.leaf [0x3300330033003300,0x3330333033303330,0x3333000033330000,0x3333222233332222,0x3333303033333030,0x3333330033333300]) (.leaf [0x3333333300000000,0x3333333322222222,0x3333333330303030,0x3333333332323232,0x33333333cccccccc,0x33333333f0f0f0f0,0x4444444444444444])) (.branch 6 (.leaf [0x5050101050501010,0x5050505050505050,0x50505050f0f0f0f0,0x5050545450505454,0x5050555550505050,0x5050d0d05050d0d0]) (.leaf [0x5050dcdc5050dcdc,0x5050f0f050505050,0x5151515150505050,0x5454545444444444,0x5454545450505050,0x5454545454545454,0x5500550055005500]))) (.branch 13 (.branch 6 (.leaf [0x5550555055505550,0x5555505055555050,0x55555050fffff0f0,0x5555555500000000,0x5555555550505050,0x5555555555505550]) (.leaf [0x5555555555550000,0x5555555555555050,0x55555555f0f0f0f0,0x55ff000055ff0000,0x7070707070707070,0x7272727272727272,0x7373737350505050])) (.branch 6 (.leaf [0x7575757575753030,0x7777777700000000,0x7777777722222222,0x7777777770707070,0x7777777772727272,0x7777777777707770]) (.leaf [0x8888888888888888,0x888888888a8a8a8a,0x888888888c8c8c8c,0x88888888a8a8a8a8,0x88888888aaaaaaaa,0x88888888f8f8f8f8,0x88aa88aa88aa88aa])))) (.branch 26 (.branch 13 (.branch 6 (.leaf [0x8a8a8a8a8a8a8a8a,0xa0a0a0a000000000,0xa0a0a0a0a0a0a0a0,0xa0a0a0a0aaaaaaaa,0xa0a0a0a0ecececec,0xa0a0a0a0f0f0f0f0]) (.leaf [0xa0a0e0e0a0a0e0e0,0xa0a0e0e0f0f0f0f0,0xa0a0ececa0a0ecec,0xa2a2a2a222222222,0xa2a2a2a2a2a2a2a2,0xa8a8a8a888888888,0xa8a8a8a8a8a8a8a8])) (.branch 6 (.leaf [0xaa00aa00aa00aa00,0xaa22aa22aa22aa22,0xaa88aa88aa88aa88,0xaaaa0000aaaa0000,0xaaaa0000aaaaaaaa,0xaaaa2222aaaa2222]) (.leaf [0xaaaa2222fafa3232,0xaaaa2222fafaf2f2,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aaaaaa00,0xaaaaaaaa00000000,0xaaaaaaaa0a0a0a0a,0xaaaaaaaaa0a0a0a0]))) (.branch 13 (.branch 6 (.leaf [0xaaaaaaaaaaaaaaaa,0xaaaaaaaacccccccc,0xaaaaaaaaeeeeeeee,0xaaaaaaaafafafafa,0xaaaaeeeeaaaaeeee,0xaaaafafaaaaafafa]) (.leaf [0xaeaeaeaeeeeeeeee,0xafaaafaaafaaafaa,0xb0b0b0b0b0b0b0b0,0xbabababababababa,0xc0c0c0c0c0c0c0c0,0xc0c0c0c0c8c8c8c8,0xc0c0c0c0eaeaeaea])) (.branch 6 (.leaf [0xc0c0c0c0f0f0f0f0,0xc8c8c8c888888888,0xc8c8c8c8c8c8c8c8,0xc8c8c8c8fafafafa,0xcacacacacacacaca,0xccc0ccc0ccc0ccc0]) (.leaf [0xcccc0000cccc0000,0xccccc0c0fffff0f0,0xcccccccc00000000,0xcccccccc0c0c0c0c,0xccccccccc0c0c0c0,0xcccccccccccccccc,0xcccccccceeeeeeee])))))) (.branch 103 (.branch 51 (.branch 25 (.branch 12 (.branch 6 (.leaf [0xccccccccf0f0f0f0,0xccccccccfcfcfcfc,0xcccceeeecccceeee,0xccccfcfcccccfcfc,0xcceecceecceeccee,0xcececececececece]) (.leaf [0xcecececeeeeeeeee,0xcfcfcfcf00000000,0xd0d0d0d000000000,0xd0d0d0d050505050,0xd0d0d0d0d0d0d0d0,0xd5d5d5d5c0c0c0c0])) (.branch 6 (.leaf [0xd8d8d8d8d8d8d8d8,0xdcdcdcdcdcdcdcdc,0xddccddccddccddcc,0xddd0ddd0ddd0ddd0,0xdddd0000dddd0000,0xddddd0d0ddddd0d0]) (.leaf [0xdddddcdcdddddcdc,0xdddddddd00000000,0xdddddddd88888888,0xddddddddcccccccc,0xddddddddd0d0d0d0,0xddddddddd8d8d8d8,0xdddddddddcdcdcdc]))) (.branch 13 (.branch 6 (.leaf [0xddddddddddd0ddd0,0xddddddddddddd0d0,0xe0e0e0e000000000,0xe0e0e0e0a0a0a0a0,0xe0e0e0e0e0e0e0e0,0xe0e0e0e0eeeeeeee]) (.leaf [0xeaeaeaeac0c0c0c0,0xeaeaeaeaeaeaeaea,0xececa0a0ececa0a0,0xecececececececec,0xeeee0000eeee0000,0xeeee0e0eeeeeeeee,0xeeeee0e0eeeee0e0])) (.branch 6 (.leaf [0xeeeeeeeeaaaaaaaa,0xeeeeeeeecccccccc,0xeeeeeeeee0e0e0e0,0xeeeeeeeeeaeaeaea,0xeeeeeeeeeeeeeeee,0xf000f000f000f000]) (.leaf [0xf000fcccf000fccc,0xf0f00000f0f00000,0xf0f00000f0f0f0f0,0xf0f01010f0f01010,0xf0f03030f0f03030,0xf0f05050f0f05050,0xf0f0a0a0f0f0a0a0])))) (.branch 26 (.branch 13 (.branch 6 (.leaf [0xf0f0f000f0f0f000,0xf0f0f0f000000000,0xf0f0f0f010101010,0xf0f0f0f020202020,0xf0f0f0f030303030,0xf0f0f0f050501010]) (.leaf [0xf0f0f0f050505050,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0c0c0c0c0,0xf0f0f0f0cccccccc,0xf0f0f0f0f0f00000,0xf0f0f0f0f0f01010,0xf0f0f0f0f0f0f0f0])) (.branch 6 (.leaf [0xf0f0f0f0fafafafa,0xf0f0f0f0fcfcfcfc,0xf0f0fafa0000aaaa,0xf0f0fafaf0f0fafa,0xf0f0fcfc0000cccc,0xf0f0fcfcf0f0fcfc]) (.leaf [0xf0f0fefef0f0fefe,0xf0f0fffff0f0f0f0,0xf0faf0faf0faf0fa,0xf0ff0000f0ff0000,0xf1f1f1f100000000,0xf2f2f2f222222222,0xf2f2f2f2f2f2f2f2]))) (.branch 13 (.branch 6 (.leaf [0xf2f2f2f2fafafafa,0xf3f0f3f0f3f0f3f0,0xf3f3f2f233332222,0xf3f3f3f3a2a2a2a2,0xf3f3f3f3f0f0f0f0,0xf444f444f444f444]) (.leaf [0xf4f4f4f444444444,0xf4f4f4f4f4f4f4f4,0xf5f0f5f0f5f0f5f0,0xf5f5f5f500000000,0xf5f5f5f5f0f0f0f0,0xf8f8f8f888888888,0xf8f8f8f8f8f8f8f8])) (.branch 6 (.leaf [0xfa00fa00fa00fa00,0xfafa3232aaaa2222,0xfafa3232fafa3232,0xfafaf2f2aaaa2222,0xfafaf2f2fafaf2f2,0xfafafafa00000000]) (.leaf [0xfafafafaaaaaaaaa,0xfafafafac8c8c8c8,0xfafafafaf0f0f0f0,0xfafafafafafa0000,0xfafafafafafafafa,0xfafafefefafafefe,0xfcccf000fcccf000]))))) (.branch 52 (.branch 26 (.branch 13 (.branch 6 (.leaf [0xfcfc0000cccc0000,0xfcfc0000fcfc0000,0xfcfcfcfc00000000,0xfcfcfcfccccccccc,0xfcfcfcfcf0f0f0f0,0xfcfcfcfcfcfc0000]) (.leaf [0xfcfcfcfcfcfccccc,0xfcfcfcfcfcfcfcfc,0xfdfdfdfdf0f0f0f0,0xfefefefeeeeeeeee,0xfefefefefefefefe,0xff000000ff000000,0xff00ff00ff00ff00])) (.branch 6 (.leaf [0xff00ff00ff30ff30,0xff00ffccff00ffcc,0xff00ffeeff00ffee,0xff0eff0effeeffee,0xff22ff22ff22ff22,0xff50ff10ff50ff10]) (.leaf [0xff55ff55ff50ff50,0xff88ff88ff88ff88,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xffd0ffd0ff00ff00,0xfff00000fff00000,0xfff03330fff03330]))) (.branch 13 (.branch 6 (.leaf [0xfff0ccc0fff0ccc0,0xfff0ff10fff0ff10,0xfff0fff0ff00ff00,0xfff0fff0fff0fff0,0xfff2fff2ff22ff22,0xfff8fff8ff88ff88]) (.leaf [0xfffaff32fffaff32,0xfffafffafffafffa,0xfffcfffcfffcff00,0xffff0000cccc0000,0xffff0000ffff0000,0xffff0000ffff3030,0xffff0000ffffaaaa])) (.branch 6 (.leaf [0xffff0000fffff0f0,0xffff0303fafa3232,0xffff0f0f00000000,0xffff0f0fffff0000,0xffff1010ffff1010,0xffff2222ffff2222]) (.leaf [0xffff3030ffff0000,0xffff3030ffff3030,0xffff3232ffff3232,0xffff333300000000,0xffff3333aaaa2222,0xffff3333f0f03030,0xffff3333ffff0000])))) (.branch 26 (.branch 13 (.branch 6 (.leaf [0xffff3333ffff3030,0xffff5050ffff5050,0xffff5050fffff0f0,0xffff555500000000,0xffff5555f0f05050,0xffff5555ffff5050]) (.leaf [0xffffa0a0ffffa0a0,0xffffaaaaffffaaaa,0xffffbabaffffbaba,0xffffc0c0fffff0f0,0xffffccccffffcccc,0xffffd0d0ffff0000,0xffffd0d0ffffd0d0])) (.branch 6 (.leaf [0xffffe0e0ffffe0e0,0xffffeeeeffffeeee,0xfffff0f000000000,0xfffff0f0ffff0000,0xfffff0f0ffffa0a0,0xfffff0f0ffffc0c0]) (.leaf [0xfffff0f0fffff0f0,0xfffffafaffffaaaa,0xfffffafafffffafa,0xfffffcfcfffffcfc,0xffffff00ffffff00,0xffffff03fffaff32,0xffffff33ffaaff22]))) (.branch 13 (.branch 6 (.leaf [0xffffff33fff0ff30,0xfffffff0ffffff00,0xffffffff00000000,0xffffffff00000e0e,0xffffffff0000aaaa,0xffffffff0000cccc]) (.leaf [0xffffffff0a0a0a0a,0xffffffff0a0a0e0e,0xffffffff22222222,0xffffffff30303030,0xffffffff50501010,0xffffffff88888888,0xffffffffa0a0a0a0])) (.branch 6 (.leaf [0xffffffffaaaa2222,0xffffffffaaaaaaaa,0xffffffffcccccccc,0xfffffffff0f01010,0xfffffffff0f0f0f0,0xfffffffff2f2f2f2]) (.leaf [0xfffffffffafafafa,0xfffffffffcfcfcfc,0xffffffffff00ff00,0xffffffffffaaffaa,0xfffffffffff0fff0,0xffffffffffff0000,0xfffffffffffff0f0])))))))
def n0T := 0x8e8e8e8e8e8e8e8e
def n0R : List Nat := [0,1,2]
def n0E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n0B : Bp n0T n0R n0E := by decide +kernel
def n0Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : GoodSlices n0R n0T n0Z :=
  zNil
def n0C := (BC [])
def n0X := cutIndex n0Z n0C
def n0t : Tabs := (n0C.flatten.map (mkCut true n0Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X := mkDagCfgOf n0B n0tp (cutIndex_flat _ _) (by decide +kernel)
def n0d3 := F Wd 414 ((U 512 56 [0x4399ab5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4 := by
  have f3 := S n0cfg (nx := B []) (nl := 0) (Z n0T 2) rfl rfl
  have q3 : L n0T 3 n0d3 := (f3 n0d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n0B q3 (by decide +kernel)
def n1T := 0x8e008e008e008e
def n1R : List Nat := [0,1,2,3]
def n1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n1B : Bp n1T n1R n1E := by decide +kernel
def n1z0 : List SliceD := [(0xff,4,[0,1,2],false)]
def n1Z : List SliceD := n1z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : GoodSlices n1R n1T n1Z :=
  (show GoodSlices n1R n1T n1z0 from zCons (mkMap (m := 0x642) n0B n0L (by decide +kernel)) (zNil))
def n1C := (BC (C 1 2 512 [0x0]))
def n1X := cutIndex n1Z n1C
def n1t : Tabs := (n1C.flatten.map (mkCut true n1Z),[],[],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 1 4 12 n1X := mkDagCfgOf n1B n1tp (cutIndex_flat _ _) (by decide +kernel)
def n1d4 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 5 := by
  have f4 := S n1cfg (nx := B []) (nl := 0) (Z n1T 3) rfl rfl
  have q4 : L n1T 4 n1d4 := (f4 n1d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n1B q4 (by decide +kernel)
def n2T := 0x2e2e2e2e2e2e2e2e
def n2R : List Nat := [0,1,2]
def n2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2B : Bp n2T n2R n2E := by decide +kernel
def n2Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : GoodSlices n2R n2T n2Z :=
  zNil
def n2C := (BC [])
def n2X := cutIndex n2Z n2C
def n2t : Tabs := (n2C.flatten.map (mkCut true n2Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 0 4 4 n2X := mkDagCfgOf n2B n2tp (cutIndex_flat _ _) (by decide +kernel)
def n2d2 := F Wd 414 ((U 512 56 [0x4399ab5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 3 := by
  have f2 := S n2cfg (nx := B []) (nl := 0) (Z n2T 1) rfl rfl
  have q2 : L n2T 2 n2d2 := (f2 n2d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n2B q2 (by decide +kernel)
def n3T := 0x2fe02fe02fe02fe
def n3R : List Nat := [0,1,2,3]
def n3E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n3B : Bp n3T n3R n3E := by decide +kernel
def n3z0 : List SliceD := [(0x3333,3,[0,2,3],false)]
def n3Z : List SliceD := n3z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : GoodSlices n3R n3T n3Z :=
  (show GoodSlices n3R n3T n3z0 from zCons (mkMap (m := 0x6402) n2B n2L (by decide +kernel)) (zNil))
def n3C := (BC (C 1 2 512 [0x0]))
def n3X := cutIndex n3Z n3C
def n3t : Tabs := (n3C.flatten.map (mkCut true n3Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 1 8 8 n3X := mkDagCfgOf n3B n3tp (cutIndex_flat _ _) (by decide +kernel)
def n3d3 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4 := by
  have f3 := S n3cfg (nx := B []) (nl := 0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3 := (f3 n3d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n3B q3 (by decide +kernel)
def n4T := 0x1a1a1a1a1a1a1a1a
def n4R : List Nat := [0,1,2]
def n4E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n4B : Bp n4T n4R n4E := by decide +kernel
def n4Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : GoodSlices n4R n4T n4Z :=
  zNil
def n4C := (BC [])
def n4X := cutIndex n4Z n4C
def n4t : Tabs := (n4C.flatten.map (mkCut true n4Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 3 5 n4X := mkDagCfgOf n4B n4tp (cutIndex_flat _ _) (by decide +kernel)
def n4w : Code := (J (J (V 181) (J (J (V 249) (V 415)) (V 414))) (J (V 270) (J (J (V 430) (J (V 98) (V 115))) (J (J (V 189) (V 191)) (J (V 205) (V 239))))))
def n4d1 := F Wd 414 ((U 512 56 [0x10e77e797ab5]).take 5)
def n4x1 := (B n4d1)
def n4d2 := F Wd 414 (Y n4w 430 512 [0xa54dcc9bc8b])
def n4x2 := (B n4d2)
def n4d3 := F Wd 414 ((U 512 56 [0x4399ab5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 4 := by
  have f1 := S n4cfg (nx := B []) (nl := 0) (Z n4T 0) rfl rfl
  have q1 : L n4T 1 n4d1 := (f1 n4d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n4d1.length := by decide +kernel
  have f2 := S n4cfg (nx := n4x1) q1 e1 rfl
  have q2 : L n4T 2 n4d2 := (f2 n4d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n4d2.length := by decide +kernel
  have f3 := S n4cfg (nx := n4x2) q2 e2 rfl
  have q3 : L n4T 3 n4d3 := (f3 n4d3 (U 4 256 [0x27]) (by decide +kernel))
  exact lowSearch n4B q3 (by decide +kernel)
def n5T := 0x2ce02ce02ce02ce
def n5R : List Nat := [0,1,2,3]
def n5E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n5B : Bp n5T n5R n5E := by decide +kernel
def n5z0 : List SliceD := [(0xaaaa,3,[2,1,3],false)]
def n5Z : List SliceD := n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : GoodSlices n5R n5T n5Z :=
  (show GoodSlices n5R n5T n5z0 from zCons (mkMap (m := 0x6341) n2B n2L (by decide +kernel)) (zNil))
def n5C := (BC (C 1 2 512 [0x0]))
def n5X := cutIndex n5Z n5C
def n5t : Tabs := (n5C.flatten.map (mkCut true n5Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 1 6 10 n5X := mkDagCfgOf n5B n5tp (cutIndex_flat _ _) (by decide +kernel)
def n5d3 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 4 := by
  have f3 := S n5cfg (nx := B []) (nl := 0) (Z n5T 2) rfl rfl
  have q3 : L n5T 3 n5d3 := (f3 n5d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n5B q3 (by decide +kernel)
def n6T := 0x2fcfe0002fcfe
def n6R : List Nat := [0,1,2,3,4]
def n6E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9),(4,2,18)]
theorem n6B : Bp n6T n6R n6E := by decide +kernel
def n6z0 : List SliceD := [(0xaaaaaaaa,4,[3,1,2,4],false)]
def n6Z : List SliceD := n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : GoodSlices n6R n6T n6Z :=
  (show GoodSlices n6R n6T n6z0 from zCons (mkMap (m := 0x83641) n3B n3L (by decide +kernel)) (zNil))
def n6C := (BC (C 2 2097152 24 [0x20008a00000]))
def n6X := cutIndex n6Z n6C
def n6t : Tabs := (n6C.flatten.map (mkCut true n6Z),[],[],[1,2,3,4,5,6,7,10,11,12,13,14,15,17],[0,8,9,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 2 14 18 n6X := mkDagCfgOf n6B n6tp (cutIndex_flat _ _) (by decide +kernel)
def n6d4 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 5 := by
  have f4 := S n6cfg (nx := B []) (nl := 0) (Z n6T 3) rfl rfl
  have q4 : L n6T 4 n6d4 := (f4 n6d4 (U 2 512 [0x2]) (by decide +kernel))
  exact lowSearch n6B q4 (by decide +kernel)
def n7T := 0x8ee08ee08ee08ee
def n7R : List Nat := [0,1,2,3]
def n7E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9)]
theorem n7B : Bp n7T n7R n7E := by decide +kernel
def n7z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n7Z : List SliceD := n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : GoodSlices n7R n7T n7Z :=
  (show GoodSlices n7R n7T n7z0 from zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zNil))
def n7C := (BC (C 1 2 512 [0x0]))
def n7X := cutIndex n7Z n7C
def n7t : Tabs := (n7C.flatten.map (mkCut true n7Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 1 7 9 n7X := mkDagCfgOf n7B n7tp (cutIndex_flat _ _) (by decide +kernel)
def n7d4 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5 := by
  have f4 := S n7cfg (nx := B []) (nl := 0) (Z n7T 3) rfl rfl
  have q4 : L n7T 4 n7d4 := (f4 n7d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n7B q4 (by decide +kernel)
def n8T := 0x8fe08fe08fe08fe
def n8R : List Nat := [0,1,2,3]
def n8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n8B : Bp n8T n8R n8E := by decide +kernel
def n8z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n8Z : List SliceD := n8z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : GoodSlices n8R n8T n8Z :=
  (show GoodSlices n8R n8T n8z0 from zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zNil))
def n8C := (BC (C 1 2 512 [0x0]))
def n8X := cutIndex n8Z n8C
def n8t : Tabs := (n8C.flatten.map (mkCut true n8Z),[],[[],[0]],[1,2,3,4,5,6,7,11],[0,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 1 8 8 n8X := mkDagCfgOf n8B n8tp (cutIndex_flat _ _) (by decide +kernel)
def n8w : Code := (J (J (V 322) (J (V 414) (J (J (V 249) (V 415)) (J (J (V 50) (V 85)) (J (V 103) (V 154)))))) (J (J (J (J (J (V 168) (V 169)) (J (V 211) (V 221))) (J (J (V 279) (V 283)) (J (V 285) (V 331)))) (V 205)) (J (V 270) (J (J (V 416) (J (V 430) (V 148))) (V 181)))))
def n8d3 := F Wd 414 (Y n8w 430 512 [0x478d868d864e52709be876143bf219b7])
def n8x3 := (B n8d3)
def n8d4 := F Wd 414 (Y n8w 430 512 [0x7919c66be877c143bfba1df790efdc877ce])
def n8x4 := (B n8d4)
def n8d5 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 6 := by
  have f3 := S n8cfg (nx := B []) (nl := 0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3 := (f3 n8d3 (U 2 512 []) (by decide +kernel))
  have e3 : 8 = n8d3.length := by decide +kernel
  have f4 := S n8cfg (nx := n8x3) q3 e3 rfl
  have q4 : L n8T 4 n8d4 := (f4 n8d4 (U 32 102 [0x84061400501167]) (by decide +kernel))
  have e4 : 7 = n8d4.length := by decide +kernel
  have f5 := S n8cfg (nx := n8x4) q4 e4 rfl
  have q5 : L n8T 5 n8d5 := (f5 n8d5 (U 16 128 [0x38ec000000a1750000009264]) (by decide +kernel))
  exact lowSearch n8B q5 (by decide +kernel)
def n9T := 0x2ee02ee02ee02ee
def n9R : List Nat := [0,1,2,3]
def n9E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n9B : Bp n9T n9R n9E := by decide +kernel
def n9Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : GoodSlices n9R n9T n9Z :=
  zNil
def n9C := (BC [])
def n9X := cutIndex n9Z n9C
def n9t : Tabs := (n9C.flatten.map (mkCut true n9Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 7 9 n9X := mkDagCfgOf n9B n9tp (cutIndex_flat _ _) (by decide +kernel)
def n9d3 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4 := by
  have f3 := S n9cfg (nx := B []) (nl := 0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3 := (f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n9B q3 (by decide +kernel)
def n10T := 0x8fefe0008fefe
def n10R : List Nat := [0,1,2,3,4]
def n10E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,19,27),(4,1,17)]
theorem n10B : Bp n10T n10R n10E := by decide +kernel
def n10z0 : List SliceD := [(0xf0f0f0f,5,[0,1,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xf000f,4,[0,1,4],false)]
def n10Z : List SliceD := n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : GoodSlices n10R n10T n10Z :=
  (show GoodSlices n10R n10T n10z0 from zCons (mkMap (m := 0x86042) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x60042) n0B n0L (by decide +kernel)) (zNil))))
def n10C := (BC (C 15 16777216 21 [0x500067500066500065500064500063500062500061500060400000800000500023500022500021500020000000]))
def n10X := cutIndex n10Z n10C
def n10t : Tabs := (n10C.flatten.map (mkCut true n10Z),[],[],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,19],[0,8,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 15 15 17 n10X := mkDagCfgOf n10B n10tp (cutIndex_flat _ _) (by decide +kernel)
def n10d6 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 7 := by
  have f6 := S n10cfg (nx := B []) (nl := 0) (Z n10T 5) rfl rfl
  have q6 : L n10T 6 n10d6 := (f6 n10d6 (U 16 128 [0x6555550000000000edcb565555000000a9875655550000004321]) (by decide +kernel))
  exact lowSearch n10B q6 (by decide +kernel)
def n11T := 0x8ee000008ee
def n11R : List Nat := [0,1,2,3,4]
def n11E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,1,17)]
theorem n11B : Bp n11T n11R n11E := by decide +kernel
def n11z0 : List SliceD := [(0xffff,5,[0,1,2,3],false)]
def n11Z : List SliceD := n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : GoodSlices n11R n11T n11Z :=
  (show GoodSlices n11R n11T n11z0 from zCons (mkMap (m := 0x8642) n7B n7L (by decide +kernel)) (zNil))
def n11C := (BC (C 7 2097152 24 [0x4001ae000d100046800220000020008500040]))
def n11X := cutIndex n11Z n11C
def n11t : Tabs := (n11C.flatten.map (mkCut true n11Z),[],[],[1,2,3,5,6,7,11],[0,4,8,9,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 7 7 25 n11X := mkDagCfgOf n11B n11tp (cutIndex_flat _ _) (by decide +kernel)
def n11d5 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 6 := by
  have f5 := S n11cfg (nx := B []) (nl := 0) (Z n11T 4) rfl rfl
  have q5 : L n11T 5 n11d5 := (f5 n11d5 (U 8 170 [0x124b54a3488]) (by decide +kernel))
  exact lowSearch n11B q5 (by decide +kernel)
def n12T := 0x24e024e024e024e
def n12R : List Nat := [0,1,2,3]
def n12E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n12B : Bp n12T n12R n12E := by decide +kernel
def n12z0 : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n12Z : List SliceD := n12z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : GoodSlices n12R n12T n12Z :=
  (show GoodSlices n12R n12T n12z0 from zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x624) n2B n2L (by decide +kernel)) (zNil)))
def n12C := (BC (C 2 8388608 22 [0x200000000000]))
def n12X := cutIndex n12Z n12C
def n12t : Tabs := (n12C.flatten.map (mkCut true n12Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 2 5 11 n12X := mkDagCfgOf n12B n12tp (cutIndex_flat _ _) (by decide +kernel)
def n12d3 := F Wd 414 ((U 512 56 [0x873356a34]).take 4)
def n12x3 := (B n12d3)
def n12d4 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 5 := by
  have f3 := S n12cfg (nx := B []) (nl := 0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3 := (f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n12d3.length := by decide +kernel
  have f4 := S n12cfg (nx := n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4 := (f4 n12d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact lowSearch n12B q4 (by decide +kernel)
def n13T := 0x1818181818181818
def n13R : List Nat := [0,1,2]
def n13E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n13B : Bp n13T n13R n13E := by decide +kernel
def n13Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : GoodSlices n13R n13T n13Z :=
  zNil
def n13C := (BC [])
def n13X := cutIndex n13Z n13C
def n13t : Tabs := (n13C.flatten.map (mkCut true n13Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 2 6 n13X := mkDagCfgOf n13B n13tp (cutIndex_flat _ _) (by decide +kernel)
def n13w : Code := (J (J (V 270) (J (J (J (V 307) (V 416)) (J (V 430) (V 63))) (J (J (V 148) (V 249)) (J (V 415) (J (V 85) (V 96)))))) (J (J (J (J (J (V 98) (V 101)) (J (V 117) (V 157))) (J (J (V 167) (V 189)) (J (V 241) (V 283)))) (V 181)) (J (V 414) (V 205))))
def n13d2 := F Wd 414 (Y n13w 430 512 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n13x2 := (B n13d2)
def n13d3 := F Wd 414 (Y n13w 430 512 [0x11122deb3dc59e999e82cf5e67ba])
def n13x3 := (B n13d3)
def n13d4 := F Wd 414 ((U 512 56 [0x4399ab5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 5 := by
  have f2 := S n13cfg (nx := B []) (nl := 0) (Z n13T 1) rfl rfl
  have q2 : L n13T 2 n13d2 := (f2 n13d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n13d2.length := by decide +kernel
  have f3 := S n13cfg (nx := n13x2) q2 e2 rfl
  have q3 : L n13T 3 n13d3 := (f3 n13d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n13d3.length := by decide +kernel
  have f4 := S n13cfg (nx := n13x3) q3 e3 rfl
  have q4 : L n13T 4 n13d4 := (f4 n13d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact lowSearch n13B q4 (by decide +kernel)
def n14T := 0x606060606060606
def n14R : List Nat := [0,1,2]
def n14E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n14B : Bp n14T n14R n14E := by decide +kernel
def n14Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : GoodSlices n14R n14T n14Z :=
  zNil
def n14C := (BC [])
def n14X := cutIndex n14Z n14C
def n14t : Tabs := (n14C.flatten.map (mkCut true n14Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 0 2 6 n14X := mkDagCfgOf n14B n14tp (cutIndex_flat _ _) (by decide +kernel)
def n14d1 := F Wd 414 ((U 512 56 [0x13d99e78863f]).take 5)
def n14x1 := (B n14d1)
def n14d2 := F Wd 414 ((U 512 56 [0x4f61cb5cf4399a3f]).take 7)
def n14x2 := (B n14d2)
def n14d3 := F Wd 414 ((U 512 56 [0x4399ab5]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4 := by
  have f1 := S n14cfg (nx := B []) (nl := 0) (Z n14T 0) rfl rfl
  have q1 : L n14T 1 n14d1 := (f1 n14d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n14d1.length := by decide +kernel
  have f2 := S n14cfg (nx := n14x1) q1 e1 rfl
  have q2 : L n14T 2 n14d2 := (f2 n14d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n14d2.length := by decide +kernel
  have f3 := S n14cfg (nx := n14x2) q2 e2 rfl
  have q3 : L n14T 3 n14d3 := (f3 n14d3 (U 4 256 [0x93]) (by decide +kernel))
  exact lowSearch n14B q3 (by decide +kernel)
def n15T := 0x3ce03ce03ce03ce
def n15R : List Nat := [0,1,2,3]
def n15E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n15B : Bp n15T n15R n15E := by decide +kernel
def n15z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,3,[2,1,3],false)]
def n15Z : List SliceD := n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : GoodSlices n15R n15T n15Z :=
  (show GoodSlices n15R n15T n15z0 from zCons (mkMap (m := 0x6420) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n2B n2L (by decide +kernel)) (zNil)))
def n15C := (BC (C 4 8388608 22 [0x20004640008400000400000]))
def n15X := cutIndex n15Z n15C
def n15t : Tabs := (n15C.flatten.map (mkCut true n15Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 4 7 9 n15X := mkDagCfgOf n15B n15tp (cutIndex_flat _ _) (by decide +kernel)
def n15d4 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5 := by
  have f4 := S n15cfg (nx := B []) (nl := 0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4 := (f4 n15d4 (U 4 256 [0xe444]) (by decide +kernel))
  exact lowSearch n15B q4 (by decide +kernel)
def n16T := 0x2e002e002e002e
def n16R : List Nat := [0,1,2,3]
def n16E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n16B : Bp n16T n16R n16E := by decide +kernel
def n16Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : GoodSlices n16R n16T n16Z :=
  zNil
def n16C := (BC [])
def n16X := cutIndex n16Z n16C
def n16t : Tabs := (n16C.flatten.map (mkCut true n16Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 0 4 12 n16X := mkDagCfgOf n16B n16tp (cutIndex_flat _ _) (by decide +kernel)
def n16d3 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 4 := by
  have f3 := S n16cfg (nx := B []) (nl := 0) (Z n16T 2) rfl rfl
  have q3 : L n16T 3 n16d3 := (f3 n16d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n16B q3 (by decide +kernel)
def n17T := 0x2fccee002fccee
def n17R : List Nat := [0,1,2,3,4]
def n17E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n17B : Bp n17T n17R n17E := by decide +kernel
def n17z0 : List SliceD := [(0x55555555,4,[2,4,3,1],false),(0xaaaaaaaa,4,[4,1,2,3],true),(0xf0f0f0f,4,[1,4,0,3],true),(0xf0f0f0f0,4,[0,1,3,4],false)]
def n17Z : List SliceD := n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : GoodSlices n17R n17T n17Z :=
  (show GoodSlices n17R n17T n17z0 from zCons (mkMap (m := 0x56390) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x29751) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x49036) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x86142) n5B n5L (by decide +kernel)) (zNil)))))
def n17C := (BC (C 4 16777216 21 [0x800000c00000000000400000]))
def n17X := cutIndex n17Z n17C
def n17t : Tabs := (n17C.flatten.map (mkCut true n17Z),[],[],[1,2,3,5,6,7,10,11,14,15,16,17,18,19,21],[0,4,8,9,12,13,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 4 15 17 n17X := mkDagCfgOf n17B n17tp (cutIndex_flat _ _) (by decide +kernel)
def n17d5 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 6 := by
  have f5 := S n17cfg (nx := B []) (nl := 0) (Z n17T 4) rfl rfl
  have q5 : L n17T 5 n17d5 := (f5 n17d5 (U 4 256 [0xbe44]) (by decide +kernel))
  exact lowSearch n17B q5 (by decide +kernel)
def n18T := 0x1aa01aa01aa01aa
def n18R : List Nat := [0,1,2,3]
def n18E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n18B : Bp n18T n18R n18E := by decide +kernel
def n18z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n18Z : List SliceD := n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : GoodSlices n18R n18T n18Z :=
  (show GoodSlices n18R n18T n18z0 from zCons (mkMap (m := 0x6402) n4B n4L (by decide +kernel)) (zNil))
def n18C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n18X := cutIndex n18Z n18C
def n18t : Tabs := (n18C.flatten.map (mkCut true n18Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 5 5 11 n18X := mkDagCfgOf n18B n18tp (cutIndex_flat _ _) (by decide +kernel)
def n18d4 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5 := by
  have f4 := S n18cfg (nx := B []) (nl := 0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4 := (f4 n18d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact lowSearch n18B q4 (by decide +kernel)
def n19T := 0x2c4ce0002c4ce
def n19R : List Nat := [0,1,2,3,4]
def n19E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem n19B : Bp n19T n19R n19E := by decide +kernel
def n19z0 : List SliceD := [(0xaaaaaaaa,5,[1,2,4,3],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,4,[3,0,2,1],true),(0xaa00aa,3,[2,1,4],false),(0xf000f,3,[0,1,4],false)]
def n19Z : List SliceD := n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : GoodSlices n19R n19T n19Z :=
  (show GoodSlices n19R n19T n19z0 from zCons (mkMap (m := 0x68521) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x2685) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x60341) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x60042) n2B n2L (by decide +kernel)) (zNil))))))
def n19C := (BC (C 6 33554432 20 [0x2000848000002000000000002000000c00000]))
def n19X := cutIndex n19Z n19C
def n19t : Tabs := (n19C.flatten.map (mkCut true n19Z),[],[],[1,2,3,6,7,10,14,15,17],[0,4,5,8,9,11,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 6 9 23 n19X := mkDagCfgOf n19B n19tp (cutIndex_flat _ _) (by decide +kernel)
def n19d5 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 6 := by
  have f5 := S n19cfg (nx := B []) (nl := 0) (Z n19T 4) rfl rfl
  have q5 : L n19T 5 n19d5 := (f5 n19d5 (U 8 170 [0xcd81a200]) (by decide +kernel))
  exact lowSearch n19B q5 (by decide +kernel)
def n20T := 0x22e022e022e022e
def n20R : List Nat := [0,1,2,3]
def n20E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n20B : Bp n20T n20R n20E := by decide +kernel
def n20z0 : List SliceD := [(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false),(0xaa55,4,[0,1,2],false)]
def n20Z : List SliceD := n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : GoodSlices n20R n20T n20Z :=
  (show GoodSlices n20R n20T n20z0 from zCons (mkMap (m := 0x4271) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x642) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x2642) n14B n14L (by decide +kernel)) (zNil)))))
def n20C := (BC (C 4 16777216 21 [0xc00000800000400000000000]))
def n20X := cutIndex n20Z n20C
def n20t : Tabs := (n20C.flatten.map (mkCut true n20Z),[],[[],[2]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 4 5 11 n20X := mkDagCfgOf n20B n20tp (cutIndex_flat _ _) (by decide +kernel)
def n20w : Code := (J (J (J (V 85) (V 181)) (J (V 414) (J (V 56) (V 317)))) (J (J (V 205) (J (J (V 339) (V 417)) (J (V 430) (V 52)))) (J (V 322) (V 270))))
def n20d2 := F Wd 414 ((U 512 56 [0x438aa38]).take 3)
def n20x2 := (B n20d2)
def n20d3 := F Wd 414 (Y n20w 430 512 [0x5f70b98c9f1d])
def n20x3 := (B n20d3)
def n20d4 := F Wd 414 (Y n20w 430 512 [0x12babee627c84f99d])
def n20x4 := (B n20d4)
def n20d5 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 6 := by
  have f2 := S n20cfg (nx := B []) (nl := 0) (Z n20T 1) rfl rfl
  have q2 : L n20T 2 n20d2 := (f2 n20d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n20d2.length := by decide +kernel
  have f3 := S n20cfg (nx := n20x2) q2 e2 rfl
  have q3 : L n20T 3 n20d3 := (f3 n20d3 (U 8 170 [0x24]) (by decide +kernel))
  have e3 : 3 = n20d3.length := by decide +kernel
  have f4 := S n20cfg (nx := n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4 := (f4 n20d4 (U 16 128 [0x1526497600430]) (by decide +kernel))
  have e4 : 4 = n20d4.length := by decide +kernel
  have f5 := S n20cfg (nx := n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5 := (f5 n20d5 (U 16 128 [0x217124a2186120021001050000]) (by decide +kernel))
  exact lowSearch n20B q5 (by decide +kernel)
def n21T := 0x27e027e027e027e
def n21R : List Nat := [0,1,2,3]
def n21E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n21B : Bp n21T n21R n21E := by decide +kernel
def n21z0 : List SliceD := [(0xaaaa,4,[2,3,1],true),(0x3333,3,[0,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,5,[1,2,0],true),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false),(0xc3c3,4,[0,3,1],false)]
def n21Z : List SliceD := n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : GoodSlices n21R n21T n21Z :=
  (show GoodSlices n21R n21T n21z0 from zCons (mkMap (m := 0x4271) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x427) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x4662) n4B n4L (by decide +kernel)) (zNil))))))))
def n21C := (BC (C 15 33554432 20 [0x3400089c0d446e02120701010e000001a00040d00047a000004000001a00080c00000680010a000000000000400000]))
def n21X := cutIndex n21Z n21C
def n21t : Tabs := (n21C.flatten.map (mkCut true n21Z),[],[[],[1]],[1,2,3,4,5,6,9],[0,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 15 7 9 n21X := mkDagCfgOf n21B n21tp (cutIndex_flat _ _) (by decide +kernel)
def n21w : Code := (J (J (J (V 414) (J (V 148) (J (V 56) (V 191)))) (J (J (V 415) (J (J (V 430) (V 96)) (J (J (V 67) (V 98)) (J (V 155) (V 167))))) (V 205))) (J (J (V 270) (V 181)) (J (J (V 317) (J (J (J (V 212) (V 241)) (J (V 416) (V 418))) (V 63))) (V 322))))
def n21d2 := F Wd 414 ((U 256 64 [0x943f38]).take 3)
def n21x2 := (B n21d2)
def n21d3 := F Wd 414 (Y n21w 430 512 [0x1e76a1cd360f948d42d76c])
def n21x3 := (B n21d3)
def n21d4 := F Wd 414 (Y n21w 430 512 [0xf32d5f22f173e51cebe8738b9d5d0e66a0e75a873d4b9c85f5b5b07aceac])
def n21x4 := (B n21d4)
def n21d5 := F Wd 414 (Y n21w 430 512 [0xf338b9dca39d5073a9a1cebb])
def n21x5 := (B n21d5)
def n21d6 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7 := by
  have f2 := S n21cfg (nx := B []) (nl := 0) (Z n21T 1) rfl rfl
  have q2 : L n21T 2 n21d2 := (f2 n21d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n21d2.length := by decide +kernel
  have f3 := S n21cfg (nx := n21x2) q2 e2 rfl
  have q3 : L n21T 3 n21d3 := (f3 n21d3 (U 16 128 [0xfff]) (by decide +kernel))
  have e3 : 5 = n21d3.length := by decide +kernel
  have f4 := S n21cfg (nx := n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4 := (f4 n21d4 (U 32 102 [0x516016a04c02688509026f90012106247d690]) (by decide +kernel))
  have e4 : 13 = n21d4.length := by decide +kernel
  have f5 := S n21cfg (nx := n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5 := (f5 n21d5 (U 64 85 [0x19080100240080000014040005015481000001100140080a0000004000e0800007801003800c0000923000041000208453201081042052107207041006680082,0x43c34031040c30c00030c20820190800460584e2815000]) (by decide +kernel))
  have e5 : 5 = n21d5.length := by decide +kernel
  have f6 := S n21cfg (nx := n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6 := (f6 n21d6 (U 32 102 [0x2108421084ac272090240bc360d031]) (by decide +kernel))
  exact lowSearch n21B q6 (by decide +kernel)
def n22T := 0xbf20bf20bf20bf2
def n22R : List Nat := [0,1,2,3]
def n22E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n22B : Bp n22T n22R n22E := by decide +kernel
def n22z0 : List SliceD := [(0x5555,4,[2,1,3],false),(0xaaaa,4,[3,1,2],true),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false)]
def n22Z : List SliceD := n22z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : GoodSlices n22R n22T n22Z :=
  (show GoodSlices n22R n22T n22z0 from zCons (mkMap (m := 0x6240) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x2751) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x2704) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6215) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zNil))))))
def n22C := (BC (C 13 33554432 20 [0x5000460800119400114200042c00000680011a400119a000429000452000002000000000001000000]))
def n22X := cutIndex n22Z n22C
def n22t : Tabs := (n22C.flatten.map (mkCut true n22Z),[],[[]],[1,4,5,6,7,8,9,11],[0,2,3,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 13 8 8 n22X := mkDagCfgOf n22B n22tp (cutIndex_flat _ _) (by decide +kernel)
def n22w : Code := (J (J (V 322) (J (J (V 74) (V 339)) (J (J (V 63) (V 67)) (J (V 307) (V 317))))) (J (J (V 181) (V 205)) (J (J (J (V 415) (V 430)) (V 414)) (V 270))))
def n22d4 := F Wd 414 ((U 512 56 [0x153a13356a4a]).take 5)
def n22x4 := (B n22d4)
def n22d5 := F Wd 414 (Y n22w 430 512 [0x11ded9ee3a3d367a4ace6d67a6])
def n22x5 := (B n22d5)
def n22d6 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 7 := by
  have f4 := S n22cfg (nx := B []) (nl := 0) (Z n22T 3) rfl rfl
  have q4 : L n22T 4 n22d4 := (f4 n22d4 (U 2 512 [0x0]) (by decide +kernel))
  have e4 : 1 = n22d4.length := by decide +kernel
  have f5 := S n22cfg (nx := n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5 := (f5 n22d5 (U 16 128 [0x454333300000088880000200a9a9a9a900000000d0d00082820031310000d00000000d288213310000cbcb0000002222020bccb0000767600000011110101111,0x333300001005]) (by decide +kernel))
  have e5 : 6 = n22d5.length := by decide +kernel
  have f6 := S n22cfg (nx := n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6 := (f6 n22d6 (U 32 102 [0x782004090203851400611840d0c86018461]) (by decide +kernel))
  exact lowSearch n22B q6 (by decide +kernel)
def n23T := 0x7ba07ba07ba07ba
def n23R : List Nat := [0,1,2,3]
def n23E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,0,8)]
theorem n23B : Bp n23T n23R n23E := by decide +kernel
def n23z0 : List SliceD := [(0x5555,4,[3,1,2],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[0,2,3],false),(0xf0f,4,[0,1,3],true),(0xaa55,4,[0,2,1],false)]
def n23Z : List SliceD := n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : GoodSlices n23R n23T n23Z :=
  (show GoodSlices n23R n23T n23z0 from zCons (mkMap (m := 0x2640) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x2704) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6053) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x2462) n14B n14L (by decide +kernel)) (zNil))))))
def n23C := (BC (C 11 33554432 20 [0x240011c2000881000474800109400084a0008a8000006000001000002000000000000]))
def n23X := cutIndex n23Z n23C
def n23t : Tabs := (n23C.flatten.map (mkCut true n23Z),[],[[]],[1,3,4,5,7,8,9,10],[0,2,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 11 8 8 n23X := mkDagCfgOf n23B n23tp (cutIndex_flat _ _) (by decide +kernel)
def n23w : Code := (J (J (V 322) (J (J (J (J (V 343) (V 418)) (V 74)) (J (V 415) (J (V 430) (V 55)))) (V 181))) (J (J (V 205) (V 270)) (J (J (J (V 339) (V 417)) (J (J (V 331) (J (V 75) (V 101))) (J (J (V 104) (V 128)) (J (V 129) (V 188))))) (J (V 414) (J (J (J (V 196) (V 199)) (J (V 292) (V 297))) (V 307))))))
def n23d3 := F Wd 414 ((U 256 64 [0xcdb54a37]).take 4)
def n23x3 := (B n23d3)
def n23d4 := F Wd 414 (Y n23w 430 512 [0x967e970899be62fa5432cf51fa3d453ef394e76e32e36e7eed6e5395b8c99f3a4e53ba])
def n23x4 := (B n23d4)
def n23d5 := F Wd 414 (Y n23w 430 512 [0x471164cfd39ca75b729d2])
def n23x5 := (B n23d5)
def n23d6 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 7 := by
  have f3 := S n23cfg (nx := B []) (nl := 0) (Z n23T 2) rfl rfl
  have q3 : L n23T 3 n23d3 := (f3 n23d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n23d3.length := by decide +kernel
  have f4 := S n23cfg (nx := n23x3) q3 e3 rfl
  have q4 : L n23T 4 n23d4 := (f4 n23d4 (U 16 128 [0x116421148a29a1ba1b1]) (by decide +kernel))
  have e4 : 14 = n23d4.length := by decide +kernel
  have f5 := S n23cfg (nx := n23x4) q4 e4 rfl
  have q5 : L n23T 5 n23d5 := (f5 n23d5 (U 32 102 [0x632408220a82886e0085c3b8c822082108400060c00aef660c0023c8220a6239c1818060000a00842100461a8442084840840118da35286c18c6d1108200640,0x6368da3]) (by decide +kernel))
  have e5 : 5 = n23d5.length := by decide +kernel
  have f6 := S n23cfg (nx := n23x5) q5 e5 rfl
  have q6 : L n23T 6 n23d6 := (f6 n23d6 (U 16 128 [0xb3f342424242c0e030d02040]) (by decide +kernel))
  exact lowSearch n23B q6 (by decide +kernel)
def n24T := 0x22f4eee022f4eee
def n24R : List Nat := [0,1,2,3,4]
def n24E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
theorem n24B : Bp n24T n24R n24E := by decide +kernel
def n24z0 : List SliceD := [(0x55555555,4,[2,4,3,1],false),(0x33333333,5,[2,3,4,0],false),(0xcccccccc,5,[2,3,0,4],true),(0xf0f0f0f,5,[1,4,0,3],true),(0xf0f0f0f0,5,[0,1,3,4],false),(0xff00ff,5,[1,4,0,2],true),(0xff00ff00,5,[0,1,2,4],false),(0xffff,4,[3,0,2,1],true)]
def n24z1 : List SliceD := [(0x88888888,4,[3,4,2],true),(0xa5a5a5a5,7,[1,0,4,3],false),(0x5050505,3,[1,4,3],false),(0xaa55aa55,7,[1,0,4,2],false),(0x550055,3,[1,4,2],false),(0xaaaa5555,7,[3,2,0,1],true),(0xaaaa0000,4,[2,3,1],true),(0xc3c3c3c3,7,[0,3,4,1],false)]
def n24z2 : List SliceD := [(0xcc33cc33,7,[0,2,4,1],false),(0x33330000,4,[2,3,0],true),(0xf00ff00f,4,[1,0,4,2],false),(0xf000f0,3,[0,1,4],false),(0xf000f00,3,[0,1,4],false),(0xf0f0,3,[1,0,3],false),(0xff0000ff,4,[0,1,2,3],false),(0xff00,3,[1,0,2],false)]
def n24z3 : List SliceD := [(0x84848484,4,[3,4,0],true),(0xa500a5,5,[1,4,0],true),(0x88448844,4,[2,4,0],true),(0xa0a0505,4,[0,3,1],true),(0xa0a05050,4,[1,3,0],false),(0xc300c3,4,[4,0,1],true),(0xc300c300,4,[0,4,1],false),(0xc030c03,4,[4,0,1],true)]
def n24z4 : List SliceD := [(0xc0c0303,3,[0,1,3],false)]
def n24Z : List SliceD := ((n24z0 ++ n24z1) ++ (n24z2 ++ (n24z3 ++ n24z4)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : GoodSlices n24R n24T n24Z :=
  (zAppend (zAppend (show GoodSlices n24R n24T n24z0 from zCons (mkMap (m := 0x56390) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x75309) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x94217) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x49036) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x86142) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x40936) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x81642) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x2785) n5B n5L (by decide +kernel)) (zNil))))))))) (show GoodSlices n24R n24T n24z1 from zCons (mkMap (m := 0x42711) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x68424) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x46020) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x64824) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x40620) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x72587) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x14271) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x64882) n23B n23L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n24R n24T n24z2 from zCons (mkMap (m := 0x68482) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x14206) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x68824) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x60142) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x61042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6124) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x88642) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x1624) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n24R n24T n24z3 from zCons (mkMap (m := 0x42717) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x40727) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x47217) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x35063) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x64126) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x20774) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x41662) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x27074) n4B n4L (by decide +kernel)) (zNil))))))))) (show GoodSlices n24R n24T n24z4 from zCons (mkMap (m := 0x46042) n2B n2L (by decide +kernel)) (zNil)))))
def n24C := (IC 16 (BC (C 16 134217728 18 [0x1a000831000001c000001800000280000040000006000000800000a0000013000000e0000020000006000000a0000002000000000000])) (IC 16 (BC (C 16 134217728 18 [0x480000160000006800320100041f000001c000002e0000054000000a000d4d0000034000006400000c00000054001044800210900040])) (BC (C 16 268435456 18 [0x7c00000250004448000001d0004011000420500045800000019000667400000110006605000476c0000040000003c0000025000452c00000]))))
def n24X := cutIndex n24Z n24C
def n24t : Tabs := (n24C.flatten.map (mkCut true n24Z),[],[[],[2]],[1,2,3,5,6,7,9,10,11,14,16,17,18,19,21,25],[0,4,8,12,13,15,20,22,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 48 16 16 n24X := mkDagCfgOf n24B n24tp (cutIndex_flat _ _) (by decide +kernel)
def n24w : Code := (J (J (J (J (J (V 250) (V 416)) (J (V 417) (J (V 334) (V 372)))) (J (J (J (J (V 420) (V 66)) (J (V 85) (V 157))) (J (J (J (V 73) (V 92)) (J (V 105) (V 148))) (J (J (V 223) (V 280)) (J (V 335) (J (V 37) (V 51)))))) (J (J (J (J (J (V 58) (V 60)) (J (V 81) (V 94))) (J (J (V 95) (V 138)) (J (V 171) (V 191)))) (J (J (J (V 222) (V 240)) (J (V 251) (V 252))) (J (J (V 258) (V 289)) (J (V 307) (V 309))))) (V 339)))) (J (V 205) (V 270))) (J (J (V 322) (J (J (J (J (J (J (V 311) (V 317)) (J (V 321) (V 336))) (V 57)) (V 369)) (V 415)) (V 414))) (J (V 346) (J (J (J (J (V 200) (V 419)) (J (J (J (V 381) (V 430)) (V 25)) (V 115))) (J (J (V 249) (V 418)) (J (J (V 54) (V 79)) (J (V 80) (V 168))))) (V 181)))))
def n24h : Code := (J (J (J (V 4) (J (J (J (V 14) (J (J (J (V 32) (V 43)) (J (J (V 26) (V 27)) (J (V 34) (V 35)))) (J (J (J (V 36) (V 39)) (J (J (V 17) (V 18)) (J (V 19) (V 21)))) (V 15)))) (V 9)) (V 7))) (J (V 1) (V 2))) (J (J (J (V 8) (V 0)) (J (J (J (J (J (J (J (J (V 33) (V 41)) (J (V 42) (V 45))) (J (J (V 46) (V 47)) (V 23))) (V 28)) (V 12)) (J (J (V 44) (J (V 37) (J (V 30) (V 40)))) (V 11))) (V 24)) (V 6))) (J (J (V 5) (V 48)) (J (J (V 3) (J (V 25) (J (J (J (V 20) (V 38)) (J (J (V 16) (V 22)) (J (V 29) (V 31)))) (V 10)))) (V 13)))))
def n24d3 := F Wd 414 ((U 512 56 [0xa73356a50]).take 4)
def n24x3 := (B n24d3)
def n24d4 := F Wd 414 (Y n24w 430 512 [0xb744715e5600bf5f17bbebe2f14d95f155b0beaf8b3c4])
def n24x4 := (B n24d4)
def n24d5 := F Wd 414 (Y n24w 430 512 [0x555b057e4d7c02fcface5e4cd38d14a6b397a3359cbddf65397dbeb3978a6cace557c5f5672cf13720ffef5797ba4abcbe245d36990f805f5397dbd7017c5a7,0x5e16bb74afc479582867d8866d9a0ce564388f2be21b0083e00bc19d2c833858bf5f097])
def n24x5 := (B n24d5)
def n24d6 := F Wd 414 (Y n24w 430 512 [0x7872fab396449ace5f6face5f135e5f0cd7978335e0281c83fd5e5fef5672f491778092b35da17219c5d7d59cbf39beb397fd35f0e43380bea72f8b5672f37a7,0xa19b4d064d907c47012567020f87219c02f071ce3455670107fd6717557c2a0ce41ff26be1cbf5359cbe99af87219c05f9f59c05ea9ace5f8cd672ab397ca6b,0x78092be576c143205])
def n24x6 := (B n24d6)
def n24d7 := F Wd 414 (Y n24w 430 512 [0x2278fc4795d77c28660a865d9a0ced6419c08338baab3907ab39733f59cbd99ace5f9359cbf5359cbf3eb397aa6b397a4d672f8bace5e6face5ef4d672fa7])
def n24x7 := (B n24d7)
def n24d8 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 9 := by
  have f3 := S n24cfg (nx := B []) (nl := 0) (Z n24T 2) rfl rfl
  have q3 : L n24T 3 n24d3 := (f3 n24d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n24d3.length := by decide +kernel
  have f4 := S n24cfg (nx := n24x3) q3 e3 rfl
  have q4 : L n24T 4 n24d4 := (f4 n24d4 (U 64 85 [0x26c3050f]) (by decide +kernel))
  have e4 : 8 = n24d4.length := by decide +kernel
  have f5 := S n24cfg (nx := n24x4) q4 e4 rfl
  have q5 : L n24T 5 n24d5 := (f5 n24d5 (U 64 85 [0x272379b61c6d586c69f6194d740b2b2cb1db1db36b35c5dcc23c508f77009b0051450000341c60c2cc10c2cabc5ccab73072b71c7303cd36b9b71a6]) (by decide +kernel))
  have e5 : 32 = n24d5.length := by decide +kernel
  have f6 := S n24cfg (nx := n24x5) q5 e5 rfl
  have q6 : L n24T 6 n24d6 := (f6 n24d6 (U 128 73 [0x1a14004000c0030008002000400800000261ac84019c1830161419311a044030e083020324128603468d4aa86a64ca5284080cf050aa12a8a6343070418302,0x70e1c3830618304083468d6a1468110002000afc0070c18106041c3060418106041c32d0c0c1980c18303060c186043c3020c08a8404183020c082800600002,0x40810c87321c3870e1c207081c207081d62c3c603876061a07060c50658196070e60c030a142a50a65b251a142990a14c050a942850a202850a106b66a34f0d,0x2000400800000060e183981a3468e301c3060e6068d301c3060e3468d1a183860e183060c183860e183860e6438d0e642040810c8708103990810c870810384,0x40008000000000000100200000002000030a082b10a15d850a0c2870a082860a042880a0028400d01d40408138060803906001006e002801a001800600100,0x1a04001081400008100000600180040010002040001a0400010140000800003000c00200080010200001000000004100020660d430018055040818d2000683,0x180414705001018004000800a00680060018004001000200080000028332142823014182300828102340850664c830460c027c14004080018006001000400081,0x420e0c19c120ce0307586800814681101404400082000c001850a186850000000061438504143050214405001420080200940c180860e1c3400221b840406502,0x19320c118300828d2e20405060018004001000af8004080021700204003064c051a082cb0a0920d1a3e1060c4068000346921e442101e0408782081030670e03,0x62851413a1008088083c28332142823014000061438504143050a3429710144050a140880a202850a0020508002810a00284001040304601030a642820a60283,0x212085090c6194830283061408489046014704281060409c020424140051410706181487a0840202203830c0a3bc041013b1ae424510183140e183071004213,0x30a1c2850c1c38504182b30a140880a1c585001000d0e6438d326410d041c107046468d32383871c0870e046410d04341070408102043410d04283180d18c18,0x4c0e183078e110850a14385061c2850c141060a60c4632602cd0a044050b302800800ce131042990a141850e142860a083050a2028110142840a002000614285,0x3080d3c6cd90200860818a0d]) (by decide +kernel))
  have e6 : 45 = n24d6.length := by decide +kernel
  have f7 := S n24cfg (nx := n24x6) q6 e6 rfl
  have q7 : L n24T 7 n24d7 := (f7 n24d7 (Y n24h 48 256 [0xd7577efd9b6dbf7effae5cfd173f53f2a8e1aadf861bf18dfffffaf5fffffaed98599d995fa49249249240781e3c78f1ebd24852ca928a92a24bba4925e92092,0x31418f8a717370def776ecb4da6d32e616736bee66eddcbe38bdbb361bed4c6b78daf42defefda6ef4da532d1c3ab0df0c35367e57e95fafecd9abff513304d5,0x335bf888ce538cc538cd30cf7c3222294fe55ff3299e54f22e61ede198dff9e59e5cc132b5c3ff3f8b98777972b5cf3abf132e53ffca6773ef94342098c54624,0x518aeba1ad51806175c0ad404222923117131171312a262544c44408981133ab3f9d9ef7e3e43bc3e8451d09f21c0490241e4edf7234e42b94108a950b51b111,0x19d3a52528209484a41d483a91948ca5242a7fffffffd8acd6d26d22c2492492492000000000412497a4bd259525152544977492485235d733ad4eabd51efd211,0x1f9c3e1da2e9be98f4c9b798784cb3e61f5061224f2791a93418215ca758977ba7cffd2729e9314f49032a0c8853de9221fce26fc7c977924123a47c961224f27,0xe6492598964a890896f4b65c5a2e2c2b2486186cdb6cb2cb39de19633ae67aa67d5c7e0cebae7d5ae07f3e01e4f3a74891201f9e2cf9f2cfeef3fa92bc64429f,0x8013ac249211411e59ae22e6d367512a755ea9f68d2f492eba55aa14795747157474aa3ef5469207e0185d779b15aa65a4bd2468b6912d56e824782608261366,0x155b4fb3e61f6ee1ca8345864ca978f8fb6d8640bc353245e52bdfffffffec766d6a76a5623e223e223144472888f7111a088a1f42850a142223c000001eec0,0x6ac979b29bbd0f2e50e2e50fff1ff9d05cc1356b84d0834467bcff66c4176a606c3786a1fefc7b787cca76abddb4d43d32b5e5a6a0dd3f7d29bbd0f4a647b32b,0x1ddaed777752daa1aea1d111115b44aa05740d023a3a046e8422abbfa37f0dfc362e1b976eddbb70efaa05740d1cb4756dbbab86dc301861a830c31af8743fdf4,0x35cdcda5377373bf7defb4d56bcb4da99dae5d47bad1d5df73373772a522ddd477efa37b7efb1731eaf73beea6de24da1da9da5dd744d1dfa8eacdd4762e8ee5,0x290a1428501111102000000000844421e0fac450000241947fffb5d8ee0003b7141fffecb6716b76a962101080000000000000000f000000000000efbf5fd5ab,0x3fbfb097f976bbfbfdf7f7ebf4aeeee8fad1d5f5fff12ba209a26e883ff46ffd7febbffbfbbffffe928a22223947ffffb88888d07fffd9ace6d72d56c444452f,0x1ffa9fdfc5d]) (by decide +kernel))
  have e7 : 21 = n24d7.length := by decide +kernel
  have f8 := S n24cfg (nx := n24x7) q7 e7 rfl
  have q8 : L n24T 8 n24d8 := (f8 n24d8 (U 128 73 [0x671acd390c623e8eca0bd6ac21bb468eacf448a03a2c5a1394082a4d3e7dfb86cd1e37]) (by decide +kernel))
  exact lowSearch n24B q8 (by decide +kernel)
def n25T := 0x3ea03ea03ea03ea
def n25R : List Nat := [0,1,2,3]
def n25E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n25B : Bp n25T n25R n25E := by decide +kernel
def n25z0 : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n25Z : List SliceD := n25z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : GoodSlices n25R n25T n25Z :=
  (show GoodSlices n25R n25T n25z0 from zCons (mkMap (m := 0x6420) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n4B n4L (by decide +kernel)) (zNil))))))
def n25C := (BC (C 10 33554432 20 [0x20008e10004508002184001042000430000004000003000000800000000000]))
def n25X := cutIndex n25Z n25C
def n25t : Tabs := (n25C.flatten.map (mkCut true n25Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 10 7 9 n25X := mkDagCfgOf n25B n25tp (cutIndex_flat _ _) (by decide +kernel)
def n25d5 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 6 := by
  have f5 := S n25cfg (nx := B []) (nl := 0) (Z n25T 4) rfl rfl
  have q5 : L n25T 5 n25d5 := (f5 n25d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact lowSearch n25B q5 (by decide +kernel)
def n26T := 0xfe8ee000fe8ee
def n26R : List Nat := [0,1,2,3,4]
def n26E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9),(4,0,16)]
theorem n26B : Bp n26T n26R n26E := by decide +kernel
def n26z0 : List SliceD := [(0x55555555,5,[2,4,3,1],false),(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,5,[2,4,3,0],false),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f,6,[0,1,4,3],false),(0xff00ff,4,[0,4,1,2],true),(0xff00ff00,5,[1,2,0,4],false),(0x22222222,3,[3,2,4],false)]
def n26z1 : List SliceD := [(0x44444444,3,[3,2,4],false),(0xaa55aa55,6,[1,0,2,4],false),(0x550055,3,[1,4,2],false),(0xcc33cc33,6,[0,1,2,4],false),(0xf0f,4,[0,1,3],false),(0xff00,4,[1,2,0],false),(0x21212121,4,[0,3,4],false)]
def n26Z : List SliceD := (n26z0 ++ n26z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : GoodSlices n26R n26T n26Z :=
  (zAppend (show GoodSlices n26R n26T n26z0 from zCons (mkMap (m := 0x56390) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x92461) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x56309) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x92416) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x68042) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x40963) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x81427) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x63401) n2B n2L (by decide +kernel)) (zNil))))))))) (show GoodSlices n26R n26T n26z1 from zCons (mkMap (m := 0x63410) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x84624) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x40620) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x84642) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x1427) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x64202) n4B n4L (by decide +kernel)) (zNil)))))))))
def n26C := (IC 16 (BC (C 16 67108864 19 [0x940019740000090000010000002000001100021040019f8000000000001800000c0000014000007000000c000008000000400000])) (BC (C 6 67108864 19 [0xb00000190006ab40018a8000009400185900061])))
def n26X := cutIndex n26Z n26C
def n26t : Tabs := (n26C.flatten.map (mkCut true n26Z),[],[[],[0]],[1,2,3,5,6,7,11,13,14,15,16,17,18,19],[0,4,8,9,10,12,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 22 14 18 n26X := mkDagCfgOf n26B n26tp (cutIndex_flat _ _) (by decide +kernel)
def n26w : Code := (J (J (V 346) (J (J (V 430) (J (V 22) (V 34))) (V 205))) (J (J (J (J (V 249) (V 369)) (J (V 372) (V 414))) (J (J (V 415) (V 416)) (V 181))) (J (V 270) (V 322))))
def n26d5 := F Wd 414 ((U 512 56 [0x2b542873356a22]).take 6)
def n26x5 := (B n26d5)
def n26d6 := F Wd 414 (Y n26w 430 512 [0x293b2c4eea761db93bca])
def n26x6 := (B n26d6)
def n26d7 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 8 := by
  have f5 := S n26cfg (nx := B []) (nl := 0) (Z n26T 4) rfl rfl
  have q5 : L n26T 5 n26d5 := (f5 n26d5 (U 16 128 [0x20931]) (by decide +kernel))
  have e5 : 1 = n26d5.length := by decide +kernel
  have f6 := S n26cfg (nx := n26x5) q5 e5 rfl
  have q6 : L n26T 6 n26d6 := (f6 n26d6 (U 32 102 [0x31940001ca02800f038050140300d4a05805018040200518843188020800108000000e205254914a5296542d241294a128661904a1294e590641284a108421,0xb2960213a05814a2114a5294a581605088412942528621804a128401300042800529440]) (by decide +kernel))
  have e6 : 4 = n26d6.length := by decide +kernel
  have f7 := S n26cfg (nx := n26x6) q6 e6 rfl
  have q7 : L n26T 7 n26d7 := (f7 n26d7 (U 32 102 [0xce314a52958c330c52e979e16b532cab614b63f7056b4c729d8559ee7]) (by decide +kernel))
  exact lowSearch n26B q7 (by decide +kernel)
def n27T := 0x2ccce0002ccce
def n27R : List Nat := [0,1,2,3,4]
def n27E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,2,18)]
theorem n27B : Bp n27T n27R n27E := by decide +kernel
def n27z0 : List SliceD := [(0xaaaaaaaa,4,[2,1,3,4],false)]
def n27Z : List SliceD := n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : GoodSlices n27R n27T n27Z :=
  (show GoodSlices n27R n27T n27z0 from zCons (mkMap (m := 0x86341) n5B n5L (by decide +kernel)) (zNil))
def n27C := (BC (C 2 2097152 24 [0x20008200000]))
def n27X := cutIndex n27Z n27C
def n27t : Tabs := (n27C.flatten.map (mkCut true n27Z),[],[],[1,2,3,6,7,10,11,14,15,17],[0,4,5,8,9,12,13,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 2 10 22 n27X := mkDagCfgOf n27B n27tp (cutIndex_flat _ _) (by decide +kernel)
def n27d4 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5 := by
  have f4 := S n27cfg (nx := B []) (nl := 0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4 := (f4 n27d4 (U 2 512 [0x4]) (by decide +kernel))
  exact lowSearch n27B q4 (by decide +kernel)
def n28T := 0x6000600060006
def n28R : List Nat := [0,1,2,3]
def n28E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n28B : Bp n28T n28R n28E := by decide +kernel
def n28z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n28Z : List SliceD := n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : GoodSlices n28R n28T n28Z :=
  (show GoodSlices n28R n28T n28z0 from zCons (mkMap (m := 0x6042) n14B n14L (by decide +kernel)) (zNil))
def n28C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n28X := cutIndex n28Z n28C
def n28t : Tabs := (n28C.flatten.map (mkCut true n28Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 5 2 14 n28X := mkDagCfgOf n28B n28tp (cutIndex_flat _ _) (by decide +kernel)
def n28d4 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5 := by
  have f4 := S n28cfg (nx := B []) (nl := 0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4 := (f4 n28d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact lowSearch n28B q4 (by decide +kernel)
def n29T := 0x22e0000022e
def n29R : List Nat := [0,1,2,3,4]
def n29E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,1,17)]
theorem n29B : Bp n29T n29R n29E := by decide +kernel
def n29z0 : List SliceD := [(0xaaaaaaaa,5,[1,2,3,4],false),(0xf0f0f0f,4,[0,1,3,4],false),(0xff00ff,4,[0,1,2,4],false),(0xffff,6,[0,1,2,3],false),(0xa5a5a5a5,5,[0,1,3,4],false),(0xaa55aa55,5,[0,1,2,4],false),(0xaaaa,4,[2,3,1],true),(0xf0f,3,[0,1,3],false)]
def n29z1 : List SliceD := [(0xff,3,[0,1,2],false)]
def n29Z : List SliceD := (n29z0 ++ n29z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : GoodSlices n29R n29T n29Z :=
  (zAppend (show GoodSlices n29R n29T n29z0 from zCons (mkMap (m := 0x86531) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x86042) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x8642) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x86242) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x82642) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x4271) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n2B n2L (by decide +kernel)) (zNil))))))))) (show GoodSlices n29R n29T n29z1 from zCons (mkMap (m := 0x642) n2B n2L (by decide +kernel)) (zNil)))
def n29C := (BC (C 14 67108864 19 [0x8000000d000693400198d000653400118d0004560000014000004000000d0002220000004000007000000000000]))
def n29X := cutIndex n29Z n29C
def n29t : Tabs := (n29C.flatten.map (mkCut true n29Z),[],[],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 14 5 27 n29X := mkDagCfgOf n29B n29tp (cutIndex_flat _ _) (by decide +kernel)
def n29d6 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 7 := by
  have f6 := S n29cfg (nx := B []) (nl := 0) (Z n29T 5) rfl rfl
  have q6 : L n29T 6 n29d6 := (f6 n29d6 (U 16 128 [0x1737d317271232c21777713ba3298217000136032502040000]) (by decide +kernel))
  exact lowSearch n29B q6 (by decide +kernel)
def n30T := 0x1a801a801a801a8
def n30R : List Nat := [0,1,2,3]
def n30E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem n30B : Bp n30T n30R n30E := by decide +kernel
def n30z0 : List SliceD := [(0x3333,5,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n30Z : List SliceD := n30z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : GoodSlices n30R n30T n30Z :=
  (show GoodSlices n30R n30T n30z0 from zCons (mkMap (m := 0x6402) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n4B n4L (by decide +kernel)) (zNil))))
def n30C := (BC (C 13 16777216 21 [0x100047100046100045100044100043100042100041100040800000100021100020400000000000]))
def n30X := cutIndex n30Z n30C
def n30t : Tabs := (n30C.flatten.map (mkCut true n30Z),[],[],[3,5,7,8],[0,1,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 13 4 12 n30X := mkDagCfgOf n30B n30tp (cutIndex_flat _ _) (by decide +kernel)
def n30d5 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6 := by
  have f5 := S n30cfg (nx := B []) (nl := 0) (Z n30T 4) rfl rfl
  have q5 : L n30T 5 n30d5 := (f5 n30d5 (U 16 128 [0xcba90000000000000876544321100]) (by decide +kernel))
  exact lowSearch n30B q5 (by decide +kernel)
def n31T := 0x2bff0a002bff0a
def n31R : List Nat := [0,1,2,3,4]
def n31E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,1,5),(3,0,8),(4,0,16)]
theorem n31B : Bp n31T n31R n31E := by decide +kernel
def n31z0 : List SliceD := [(0x55555555,5,[3,1,2,4],false),(0xaaaaaaaa,5,[1,3,2,4],true),(0x33333333,7,[0,2,3,4],false),(0xf0f0f0f,5,[1,3,0,4],true),(0xf0f0f0f0,5,[3,0,1,4],false),(0xffff0000,5,[0,1,2,3],false),(0x330033,4,[0,4,2],false),(0xff0000,4,[1,2,0],true)]
def n31Z : List SliceD := n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : GoodSlices n31R n31T n31Z :=
  (show GoodSlices n31R n31T n31z0 from zCons (mkMap (m := 0x82640) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x94721) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x94026) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x82165) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x18652) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x40602) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x10426) n0B n0L (by decide +kernel)) (zNil)))))))))
def n31C := (BC (C 12 33554432 20 [0xe00000240011920008a80000060000024001092000824000008000005000003000000000000]))
def n31X := cutIndex n31Z n31C
def n31t : Tabs := (n31C.flatten.map (mkCut true n31Z),[],[],[1,3,8,9,10,11,12,13,14,15,16,17,19,21],[0,2,4,5,6,7,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 12 14 18 n31X := mkDagCfgOf n31B n31tp (cutIndex_flat _ _) (by decide +kernel)
def n31d7 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 8 := by
  have f7 := S n31cfg (nx := B []) (nl := 0) (Z n31T 6) rfl rfl
  have q7 : L n31T 7 n31d7 := (f7 n31d7 (U 16 128 [0xb22132373a79318822811818117331402016054040301040]) (by decide +kernel))
  exact lowSearch n31B q7 (by decide +kernel)
def n32T := 0xbf0f2000bf0f2
def n32R : List Nat := [0,1,2,3,4]
def n32E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,1,9),(4,0,16)]
theorem n32B : Bp n32T n32R n32E := by decide +kernel
def n32z0 : List SliceD := [(0x55555555,5,[2,1,3,4],false),(0xaaaaaaaa,5,[1,2,3,4],false),(0x33333333,5,[0,2,3,4],false),(0xcccccccc,5,[2,0,3,4],false),(0xf0f0f0f,5,[0,4,1,3],false),(0xff00ff,7,[0,1,2,4],false),(0xf000f,4,[0,4,1],false)]
def n32Z : List SliceD := n32z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : GoodSlices n32R n32T n32Z :=
  (show GoodSlices n32R n32T n32z0 from zCons (mkMap (m := 0x86240) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x86431) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x86215) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x48062) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x40062) n0B n0L (by decide +kernel)) (zNil))))))))
def n32C := (BC (C 13 33554432 20 [0x150006ba80034d400119000001500045a00000540010aa000824000006000006000002000000000000]))
def n32X := cutIndex n32Z n32C
def n32t : Tabs := (n32C.flatten.map (mkCut true n32Z),[],[],[1,4,5,6,7,12,13,14,15,16,17,19],[0,2,3,8,9,10,11,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 13 12 20 n32X := mkDagCfgOf n32B n32tp (cutIndex_flat _ _) (by decide +kernel)
def n32d7 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 8 := by
  have f7 := S n32cfg (nx := B []) (nl := 0) (Z n32T 6) rfl rfl
  have q7 : L n32T 7 n32d7 := (f7 n32d7 (U 16 128 [0x7272c1b172172139393797323a983140402707401605404030]) (by decide +kernel))
  exact lowSearch n32B q7 (by decide +kernel)
def n33T := 0xaee0aee0aee0aee
def n33R : List Nat := [0,1,2,3]
def n33E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n33B : Bp n33T n33R n33E := by decide +kernel
def n33Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : GoodSlices n33R n33T n33Z :=
  zNil
def n33C := (BC [])
def n33X := cutIndex n33Z n33C
def n33t : Tabs := (n33C.flatten.map (mkCut true n33Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 0 8 8 n33X := mkDagCfgOf n33B n33tp (cutIndex_flat _ _) (by decide +kernel)
def n33d3 := F Wd 414 ((U 512 56 [0xa14399ab5]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 4 := by
  have f3 := S n33cfg (nx := B []) (nl := 0) (Z n33T 2) rfl rfl
  have q3 : L n33T 3 n33d3 := (f3 n33d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n33B q3 (by decide +kernel)
def n34T := 0xaccee000accee
def n34R : List Nat := [0,1,2,3,4]
def n34E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n34B : Bp n34T n34R n34E := by decide +kernel
def n34z0 : List SliceD := [(0xaaaaaaaa,4,[3,1,2,4],false)]
def n34Z : List SliceD := n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : GoodSlices n34R n34T n34Z :=
  (show GoodSlices n34R n34T n34z0 from zCons (mkMap (m := 0x83641) n33B n33L (by decide +kernel)) (zNil))
def n34C := (BC (C 1 2 512 [0x0]))
def n34X := cutIndex n34Z n34C
def n34t : Tabs := (n34C.flatten.map (mkCut true n34Z),[],[],[1,2,3,5,6,7,10,11,14,15,17,19],[0,4,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 1 12 20 n34X := mkDagCfgOf n34B n34tp (cutIndex_flat _ _) (by decide +kernel)
def n34d4 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 5 := by
  have f4 := S n34cfg (nx := B []) (nl := 0) (Z n34T 3) rfl rfl
  have q4 : L n34T 4 n34d4 := (f4 n34d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n34B q4 (by decide +kernel)
def n35T := 0xfa2ae000fa2ae
def n35R : List Nat := [0,1,2,3,4]
def n35E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
theorem n35B : Bp n35T n35R n35E := by decide +kernel
def n35z0 : List SliceD := [(0xaaaaaaaa,4,[3,2,1,4],true),(0x33333333,4,[2,4,3,0],false),(0xcccccccc,4,[0,2,4,3],false),(0xf0f0f0f,4,[0,1,4,3],false),(0xffff,4,[3,1,2,0],true)]
def n35Z : List SliceD := n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : GoodSlices n35R n35T n35Z :=
  (show GoodSlices n35R n35T n35z0 from zCons (mkMap (m := 0x92471) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x56309) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x68512) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x68042) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x2658) n3B n3L (by decide +kernel)) (zNil))))))
def n35C := (BC (C 5 33554432 20 [0xc000002000002000002000000000000]))
def n35X := cutIndex n35Z n35C
def n35t : Tabs := (n35C.flatten.map (mkCut true n35Z),[],[],[1,2,3,5,7,9,13,15,16,17,18,19],[0,4,6,8,10,11,12,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 5 12 20 n35X := mkDagCfgOf n35B n35tp (cutIndex_flat _ _) (by decide +kernel)
def n35d5 := F Wd 414 ((U 512 56 [0x15aa14399ab5]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6 := by
  have f5 := S n35cfg (nx := B []) (nl := 0) (Z n35T 4) rfl rfl
  have q5 : L n35T 5 n35d5 := (f5 n35d5 (U 8 170 [0x91a688]) (by decide +kernel))
  exact lowSearch n35B q5 (by decide +kernel)
def n36T := 0xddddddf1ddd8dd10
def n36R : List Nat := [0,1,2,3,4,5]
def n36E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,3,19),(5,0,32)]
theorem n36B : Bp n36T n36R n36E := by decide +kernel
def n36z0 : List SliceD := [(0xaaaaaaaaaaaaaaaa,5,[5,3,4,2,1],false),(0x3333333333333333,7,[2,5,3,4,0],false),(0xcccccccccccccccc,6,[2,5,0,4,3],true),(0xf0f0f0f0f0f0f0f,6,[4,1,5,3,0],true),(0xf0f0f0f0f0f0f0f0,6,[3,1,4,5,0],true),(0xff00ff00ff00ff,9,[4,1,2,5,0],true),(0xffff0000ffff,8,[2,5,1,0,3],true),(0xffff0000ffff0000,5,[2,0,3,5,1],true)]
def n36z1 : List SliceD := [(0xffffffff,6,[2,0,4,3,1],true),(0xffffffff00000000,6,[3,1,4,2,0],true),(0x9999999999999999,7,[4,0,2,5,3],true),(0x4444444444444444,5,[2,4,5,3],true),(0xa0a0a0a0a0a0a0a0,4,[5,3,4,1],false),(0xaa55aa55aa55aa55,8,[2,4,5,0,1],true),(0xaa00aa00aa00aa,4,[5,4,2,1],false),(0xaaaa5555aaaa5555,8,[2,5,0,3,1],true)]
def n36z2 : List SliceD := [(0x555500005555,5,[1,2,5,3],true),(0xaaaa0000aaaa,4,[5,3,2,1],false),(0xaaaaaaaa00000000,4,[2,3,4,1],false),(0x33003300330033,5,[2,5,4,0],false),(0xcc00cc00cc00cc,5,[2,5,0,4],true),(0x333300003333,6,[2,5,3,0],false),(0xcccccccc33333333,5,[2,0,4,3,1],true),(0xf000f000f000f,5,[0,1,5,4],false)]
def n36z3 : List SliceD := [(0xf000f000f000f0,5,[1,4,0,5],true),(0xf0f00000f0f,4,[0,1,5,3],false),(0xf0f00000f0f0,5,[1,3,0,5],true),(0xf0f00000f0f0000,4,[3,0,5,1],true),(0xf0f0f0f00f0f0f0f,6,[2,4,0,1,3],true),(0xf0f0f0f,4,[1,0,4,3],false),(0xf0f0f0f0,4,[3,1,4,0],true),(0xf0f0f0f00000000,4,[3,1,4,0],true)]
def n36z4 : List SliceD := [(0xff0000ffff0000ff,8,[2,5,1,0,3],true),(0xff000000ff0000,4,[2,0,5,1],true),(0xff00ff,5,[0,1,2,4],false),(0xff00ff00000000,5,[1,4,0,2],true),(0xffff,4,[0,1,2,3],false),(0xffff0000,4,[2,0,3,1],true),(0xffff00000000,5,[1,3,0,2],true),(0x44004400440044,4,[4,5,2],false)]
def n36z5 : List SliceD := [(0xa000a000a000a0,3,[5,4,1],false),(0xa0a00000a0a0,3,[5,3,1],false),(0x5500000055,4,[2,5,1],false),(0xaa00aa00000000,3,[2,4,1],false),(0xaaaa00000000,3,[2,3,1],false),(0x3300000033,4,[2,5,0],false),(0xf0000000f0000,3,[5,0,1],false),(0xf000f0,3,[0,1,4],true)]
def n36z6 : List SliceD := [(0xf000f00000000,3,[0,1,4],true),(0xf0f0,3,[0,1,3],true),(0xf0f0000,3,[3,0,1],false),(0xf0f00000000,3,[0,1,3],true),(0xff0000,3,[2,0,1],false),(0x909090909090909,4,[4,0,5,3],true),(0x999900009999,5,[0,2,5,3],true),(0x99999999,4,[2,0,4,3],true)]
def n36z7 : List SliceD := [(0x2121212121212121,4,[5,3,4,0],false),(0x8484848484848484,5,[0,4,5,3],true),(0xa500a500a500a5,7,[1,0,4,5],false),(0xa5a50000a5a5,6,[5,0,1,3],true),(0xa5a50000a5a50000,4,[3,0,5,1],true),(0xa5a5a5a5,4,[1,0,4,3],false),(0xa5a5a5a500000000,6,[0,3,4,1],true),(0xa050a050a050a05,5,[4,0,5,1],false)]
def n36z8 : List SliceD := [(0xa050a050a050a050,5,[0,4,5,1],true),(0xaa550000aa55,7,[2,5,0,1],true),(0xaa55aa55,5,[4,0,2,1],false),(0xaa55aa5500000000,5,[0,2,4,1],true),(0xa0a05050a0a0505,5,[5,0,3,1],true),(0xa0a05050a0a05050,5,[0,3,5,1],true),(0xaa005500aa0055,7,[2,5,0,1],true),(0xaaaa555500000000,5,[0,2,3,1],true)]
def n36z9 : List SliceD := [(0x2222222211111111,4,[2,3,4,0],false),(0x8888888844444444,5,[0,2,4,3],true),(0xa0a0a0a05050505,4,[1,0,4,3],false),(0xa0a0a0a050505050,6,[0,3,4,1],true),(0xaa00aa00550055,7,[1,0,4,2],false),(0xaaaa00005555,6,[2,0,1,3],true),(0xc3c3c3c3,4,[3,4,0,1],false),(0xc0c03030c0c0303,4,[3,0,5,1],true)]
def n36z10 : List SliceD := [(0xc0c0c0c03030303,4,[3,4,0,1],false),(0xcc00cc00330033,4,[2,4,0,1],false),(0xf0f00f0f00000000,4,[2,1,3,0],true),(0xa0a0a0a00a0a0a0a,4,[2,3,4,1],false),(0x3030303003030303,4,[2,3,4,0],false),(0xf000f0000f000f,4,[1,0,4,2],true),(0xf0f000000f0f,4,[0,3,1,2],true),(0xf0f000000f0f0000,4,[2,0,3,1],true)]
def n36Z : List SliceD := (((n36z0 ++ n36z1) ++ (n36z2 ++ (n36z3 ++ n36z4))) ++ ((n36z5 ++ (n36z6 ++ n36z7)) ++ (n36z8 ++ (n36z9 ++ n36z10))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : GoodSlices n36R n36T n36Z :=
  (zAppend (zAppend (zAppend (show GoodSlices n36R n36T n36z0 from zCons (mkMap (m := 0x2649b1) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x48620a) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x58a316) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x63805b) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x86315b) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x83065b) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x50a369) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x8163a4) n27B n27L (by decide +kernel)) (zNil))))))))) (show GoodSlices n36R n36T n36z1 from zCons (mkMap (m := 0x683a4) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x16385b) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x83a655) n29B n29L (by decide +kernel)) (zCons (mkMap (m := 0x658310) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x264191) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x6483a8) n31B n31L (by decide +kernel)) (zCons (mkMap (m := 0x240791) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x4683a6) n32B n32L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n36R n36T n36z2 from zCons (mkMap (m := 0x608520) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x204791) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x164291) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x460208) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x580316) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x406208) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0xa683a4) n34B n34L (by decide +kernel)) (zCons (mkMap (m := 0x790043) n12B n12L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n36R n36T n36z3 from zCons (mkMap (m := 0x850137) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x709043) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x805137) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x613084) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x34a387) n35B n35L (by decide +kernel)) (zCons (mkMap (m := 0x79025) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x63159) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x163059) n5B n5L (by decide +kernel)) (zNil))))))))) (show GoodSlices n36R n36T n36z4 from zCons (mkMap (m := 0x5aa369) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x610384) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x90743) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x150837) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x9743) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x16384) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x105837) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x420710) n0B n0L (by decide +kernel)) (zNil)))))))))))) (zAppend (zAppend (show GoodSlices n36R n36T n36z5 from zCons (mkMap (m := 0x240171) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x204171) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x400260) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x140271) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x104271) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x400206) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x210074) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x60142) n2B n2L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n36R n36T n36z6 from zCons (mkMap (m := 0x160042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6142) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x12074) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x106042) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x10274) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x638055) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x608522) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x68344) n16B n16L (by decide +kernel)) (zNil))))))))) (show GoodSlices n36R n36T n36z7 from zCons (mkMap (m := 0x264808) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x658313) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x970525) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x308565) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x613484) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x79525) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x164282) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x724094) n15B n15L (by decide +kernel)) (zNil))))))))))) (zAppend (show GoodSlices n36R n36T n36z8 from zCons (mkMap (m := 0x642182) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x406386) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x24794) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x162482) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x346084) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x624182) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x460386) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x126482) n18B n18L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n36R n36T n36z9 from zCons (mkMap (m := 0x864208) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x368513) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x579025) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x264182) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x570925) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x508365) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x42996) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x683084) n5B n5L (by decide +kernel)) (zNil))))))))) (show GoodSlices n36R n36T n36z10 from zCons (mkMap (m := 0x942096) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x940296) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x136359) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x264291) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x264208) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x870835) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x805862) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x316384) n5B n5L (by decide +kernel)) (zNil)))))))))))))
def n36C := (IC 144 (IC 64 (IC 32 (IC 16 (BC (C 16 268435456 18 [0x240000040000009c00000ec0000010000002c000004c000007400000640000048000004400000000000008000001c0000038000003000000])) (BC (C 16 536870912 17 [0x9800000054002342a0011834000000a000003a0000002a0011215000880a80043854002140800000180000054000000800000018000013400000]))) (IC 16 (BC (C 16 268435456 18 [0xcc00000c0000007c000000500020680000060000007800000a400000a000000150006b150006a15000691500068150006515000471500045])) (BC (C 16 536870912 17 [0x80000003b400118120008216087896a000002b00000160000004d0006b140000005400210d80000054000002e000002e0000018800000bc00000])))) (IC 32 (IC 16 (BC (C 16 536870912 17 [0x3010900581a2102c108d055000207c80022cb400115f8000012c000007c0000005821da1c000001310002012800438440021dd200040e400000])) (BC (C 16 536870912 17 [0xb035420581a610aa0004216084690b043b4814000842410e8256021202b01010b200000002000c031000450301010d40000000a000460500022]))) (IC 16 (BC (C 16 536870912 17 [0x22800200e4001025a000c2f90006103040b105822614120008a510004102800408140023c520004650000008600000058211a82c10ed45500022])) (IC 16 (BC (C 16 536870912 17 [0xb051c28140021e62000448c000004a00000260000010800000190006974800111440011c2c11b0a520854305052a18282851c120008eb400000])) (BC (C 16 536870912 17 [0xa600000064000802c10ad01a020690b034428582150c0a000c505000690b021c2874001852a000821d000412480022874001a4020008a090006b])))))) (IC 64 (IC 32 (IC 16 (BC (C 16 536870912 17 [0x9020c3cb81898d2000000990004334800219840010c2c10b1335000467c800314b40018a48000003c000006800000064001ac12000861608987])) (BC (C 16 536870912 17 [0x80800208581ae1c2c0d50e16068877d03131ba40008e100000009000686c00000068081ac9a000841608d8703052c19482051db8000008d00043]))) (IC 16 (BC (C 16 536870912 17 [0xb0449185808e26380000114000007c80030014002080a0010a0500080a0000004c40019e780000016068860b04334054002182c0d30e2900069])) (BC (C 16 536870912 17 [0x94000001540019e4000000160b369880000005828e24e000000160688930800328581a2342c11ad12d000632a800308582250c2c087124d00068])))) (IC 32 (IC 16 (BC (C 16 536870912 17 [0xa80040ba40019c2c112d089000437480022ce000001e800000e9000602a800334c400181e000001310006502800433a400194aa000c54800000])) (BC (C 16 536870912 17 [0xa800330582c5982c08ac21606145268002305828d16880000058000000a80022220000002c164c95c000004280020c600000208000008000000]))) (IC 16 (BC (C 16 33554432 20 [0x305691182bc86c046d3a0a9203031111808588c144cc60af20b02191d808d0ea00047a06920b05891d40008720008560a147])) (IC 16 (BC (C 16 536870912 17 [0x8280010058285a02c0d2d158000007c80020be40018c2c0d28705000210b021b49740010c2a00086160416a82800110581a9042c166821500041])) (BC (C 9 536870912 17 [0x160a16a0b051b48581a1a5da000400204560748003255000000d2000cb0602120])))))))
def n36X := cutIndex n36Z n36C
def n36t : Tabs := (n36C.flatten.map (mkCut true n36Z),[],[[],[4,3,2,3,4]],[4,8,10,11,12,14,15,19,20,22,23,24,26,27,28,30,31,32,36,37,38,39,40,42,43,44,46,47,48,50,51,52,54,55,56,58,59,60,62,63],[0,1,2,3,5,6,7,9,13,16,17,18,21,25,29,33,34,35,41,45,49,53,57,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 281 40 24 n36X := mkDagCfgOf n36B n36tp (cutIndex_flat _ _) (by decide +kernel)
def n36w : Code := (J (J (J (J (J (J (V 85) (V 402)) (J (J (J (V 412) (J (V 34) (V 268))) (V 385)) (V 419))) (J (V 405) (J (V 307) (J (J (J (V 332) (V 394)) (V 303)) (J (V 313) (J (V 132) (J (V 22) (V 111)))))))) (J (J (V 416) (V 259)) (V 181))) (J (V 390) (V 346))) (J (J (J (J (J (J (J (J (J (V 236) (V 242)) (J (V 245) (V 271))) (V 338)) (V 249)) (J (J (V 185) (V 372)) (J (J (J (V 283) (V 45)) (V 317)) (J (J (V 68) (V 72)) (J (V 101) (V 217)))))) (V 417)) (J (J (V 418) (J (J (V 381) (J (J (V 219) (V 282)) (V 25))) (J (J (V 409) (J (V 329) (V 35))) (V 148)))) (V 415))) (V 322)) (J (J (V 205) (J (J (J (V 420) (J (V 421) (J (V 117) (V 133)))) (J (J (J (J (V 41) (V 173)) (J (V 229) (V 294))) (V 378)) (J (J (V 37) (V 184)) (J (V 369) (V 407))))) (V 414))) (J (V 430) (V 270)))))
def n36h : Code := (J (J (J (J (V 8) (J (J (V 11) (J (J (J (J (J (V 144) (J (V 257) (V 78))) (J (V 25) (V 96))) (V 64)) (J (J (J (V 160) (V 165)) (J (J (V 94) (V 105)) (J (V 233) (J (V 60) (V 87))))) (J (J (J (J (V 101) (V 109)) (J (V 140) (V 141))) (J (J (V 159) (V 166)) (J (V 173) (V 198)))) (J (J (J (V 199) (V 205)) (J (V 207) (V 216))) (J (J (V 218) (V 236)) (J (V 248) (V 252))))))) (J (J (J (J (J (J (V 265) (V 276)) (J (J (V 74) (V 75)) (J (V 81) (V 95)))) (J (J (J (V 129) (V 136)) (J (V 153) (V 161))) (J (J (V 162) (V 171)) (J (V 174) (V 175))))) (J (J (J (J (V 176) (V 186)) (J (V 192) (V 200))) (J (J (V 206) (V 208)) (J (V 214) (V 220)))) (J (J (J (V 235) (V 244)) (J (V 259) (V 264))) (J (J (V 266) (V 267)) (J (V 273) (J (V 29) (V 30))))))) (J (J (J (J (J (J (V 34) (V 68)) (J (V 77) (V 89))) (J (J (V 92) (V 117)) (J (V 119) (V 125)))) (J (J (J (V 131) (V 133)) (J (V 135) (V 158))) (J (J (V 164) (V 167)) (J (V 169) (V 179))))) (J (J (J (J (V 184) (V 187)) (J (V 190) (V 193))) (J (J (V 196) (V 203)) (J (V 211) (V 213)))) (J (J (J (V 215) (V 217)) (J (V 222) (V 237))) (J (J (V 246) (V 249)) (J (V 250) (V 251)))))) (V 104))) (V 66)))) (J (J (J (V 46) (J (V 155) (J (J (V 22) (V 23)) (J (V 147) (J (J (J (J (V 253) (V 254)) (J (V 255) (V 258))) (J (J (V 263) (V 271)) (J (V 272) (V 275)))) (V 107)))))) (V 15)) (V 100)))) (V 0)) (J (J (V 4) (V 281)) (J (J (V 41) (J (J (V 86) (J (J (J (V 103) (V 201)) (J (J (V 170) (V 188)) (J (J (V 143) (V 145)) (J (V 146) (V 151))))) (V 20))) (V 12))) (J (V 9) (V 5))))) (J (J (J (J (J (V 14) (J (J (J (J (J (J (V 228) (V 238)) (J (V 262) (V 270))) (V 31)) (J (V 113) (J (V 69) (V 93)))) (V 85)) (V 51))) (J (V 39) (V 17))) (V 7)) (J (V 6) (J (J (J (J (J (J (J (V 226) (V 234)) (J (V 243) (V 148))) (V 62)) (J (J (J (V 182) (J (V 24) (V 84))) (J (J (V 106) (V 126)) (J (V 178) (V 230)))) (J (J (J (V 231) (V 239)) (J (V 242) (V 269))) (J (J (J (V 114) (V 138)) (J (V 183) (V 189))) (J (J (V 191) (V 194)) (J (V 209) (V 225))))))) (V 57)) (J (V 123) (J (J (V 47) (V 67)) (V 49)))) (J (J (J (V 112) (J (V 52) (J (J (V 80) (V 90)) (V 154)))) (J (V 19) (V 48))) (J (V 43) (V 58)))))) (J (J (J (J (V 40) (J (J (V 26) (J (J (J (J (J (V 260) (V 268)) (V 54)) (J (V 116) (V 139))) (J (J (V 168) (V 223)) (J (V 245) (V 256)))) (V 61))) (J (V 42) (J (J (J (J (V 261) (J (V 279) (V 28))) (V 76)) (V 227)) (V 71))))) (J (J (V 50) (J (J (V 122) (V 157)) (J (J (J (V 79) (V 27)) (J (V 73) (V 115))) (J (J (V 127) (V 137)) (J (V 142) (J (V 32) (V 55))))))) (J (J (J (J (J (J (V 197) (V 274)) (J (J (V 83) (V 108)) (J (V 130) (V 149)))) (J (J (J (V 202) (V 224)) (J (V 280) (J (V 70) (V 91)))) (J (J (J (V 99) (V 132)) (J (V 163) (V 185))) (J (J (V 195) (V 210)) (J (V 212) (V 221)))))) (V 111)) (V 21)) (J (V 18) (V 16))))) (J (V 2) (V 3))) (J (J (J (J (V 121) (J (J (J (V 120) (J (V 82) (V 56))) (J (J (J (V 33) (V 65)) (J (V 97) (V 118))) (J (J (V 172) (V 177)) (V 156)))) (J (J (V 44) (J (J (J (J (V 278) (J (V 277) (V 38))) (V 98)) (V 35)) (V 152))) (V 110)))) (V 45)) (V 10)) (J (J (V 1) (J (V 13) (J (J (J (V 72) (J (V 232) (J (V 36) (V 63)))) (J (J (J (V 88) (V 181)) (J (V 204) (V 241))) (J (J (J (V 150) (V 180)) (J (V 219) (V 229))) (V 59)))) (J (J (J (J (J (V 240) (V 247)) (V 37)) (J (V 102) (V 128))) (V 124)) (V 134))))) (V 53))))))
def n36d2 := F Wd 414 ((U 512 56 [0x60a0655]).take 3)
def n36x2 := (B n36d2)
def n36d3 := F Wd 414 ((U 512 56 [0x18281b356b9eaf50a0655]).take 9)
def n36x3 := (B n36d3)
def n36d4 := F Wd 414 ((U 512 56 [0x57a8503d060606e866ad73d8181b356a93cf60606cd4a21b3d97a140caa28]).take 27)
def n36x4 := (B n36d4)
def n36d5 := F Wd 414 ((U 512 56 [0x5a8d33d95ad5499a551967b2f4281b356b9fcad0a06b54a67f25428740f4195a140d6a551467b0d425c1544b9fc950a1da1cad096a55118673d9987335720f,0xad5499ab54a67eb55266ad4aa3ecf65702cd5ae7eb54266ad50a3bcf50a06e566ad4739ec356aa4cd2a8df3d86c1d699ab5cfe4ab552669546d9ead52606cd,0xa66832b7aba50b4168ad50a07a0cae06a5a1cde0606cd5a9573d5aa140df2cdcfd6a8503669549d9ecce061ccd5a9233d97ad50a06552267ab54781b356b9f,0x81b355485cf656f54266ad4d99ec956aa54cd064af574a143b3f97ad50a7303cfe4b0352876832b81a5e87338199e8735818740f415aa140dcccdcfe56b552,0xcf656b552a66832b81a9687378181b356a94cf56a850366ad5279ead50a06cd5aa4b3d5aa95099ab548e7ab54281b352886cf606a5a1ad54a98cd5ae7eb542,0xc3606ada1c3606aba1c3606a9a1cce0677a1cce06570ed0657034ad0e0693a1cae068f03d056a850374682b54281b9b415aa9509cacd5ae7b2b7aa13356ab1,0x32b5aa952b415aa9527417aad52685a0]).take 350)
def n36x5 := (B n36d5)
def n36d6_0 := F Wd 414 (Y n36w 430 512 [0x4f08afe01b4ea768aba78fc6d6be78117dad5882795583cd4841f6af99083df7afb89cc005bef5f71b9e675f3c483e75f71b9819570035ea412fbd632fe78087,0x3b54f120207dad6e3c906bf422d7ed6455d7bf146b48abefd7c032afe0130e4d35838aa76bc22bf86e722ac46057e2857002560f07ae454f06ee6bca29305f,0x98f5f2b582637735ef53ce5e60d7cc88d4f00da7669be643955172728f861defc5586bc516879957e99d39558f22bf4c032af9e5c3954c846ce90dabe642217,0x700173ed5f322be7915cc3b57cc8454fb57207815ed5b8f8a2928af04c17e879957e99d3957e9800a1f6a856209e565a6c5511eb115677be7995a9dac0ceac41,0x2af9e74e55f3])
def n36d6_1 := F Wd 414 (Y n36w 430 512 [0x2b595bc56b2778ad6a93ccc1ad0c0cad4f2e11b3ed1a9e74e753ce5e60d7cc88d4f001abef5a1e72f306bf42235a600347da35a180327deb43c18bed6be78307,0x76b5f00e1203eeaf53cceb43ce9ceb43c007cfb46a783b7dab54fc55f4acf336879cbcc17e86445a1e01957cf2e11cbed55ea7995ad0c01bbed59df58ad676f1,0xeb15430348b5afc51ad22afc027995afe74e56bf805c3b5af9e119f6b5f6ab93d7ad0f33ad0f39795afe191f2b5b8f241afd088d69801c3b5af990e56be78417,0x7d62f2ce2d1a93acf9c9d72ba475a2566446b4663e656be6887ceb43ce5e51ad33f8cad7ccb6e06f5a1e139f68d5e0f328d49d7c9d68780135f68])
def n36d6_2 := F Wd 414 (Y n36w 430 512 [0x300b9c6bf422d7dcce45ad0a9241ad3e13cad6876bcaaba1255a1f58ad626fe4450e251871628d5e284455e251a06c56a6b92aeaf7e28d7211450c336fad0f00,0x70bafb46b43ca35a1e159f7050e260c38b183578fa660abc4c1a06c56b327f22d588c1afe408b5620ae4f5e251a96f62691706ac451adc460d4618c1430cd38b,0xda1e231f7adc50f35789d0363ae423430d861c527578a475a39dcf33ad0f12cf9d6879d3cbda35a674ff1b46b43c353ed6be4395ae40f1e1da35a1e191f6b5f3,0x51430cdb8bf5ea4eb95d0f3a76b5f3c493ecd3afc75a1e245f6b5f3c473ed6])
def n36d6_3 := F Wd 414 (Y n36w 430 512 [0x916b42a48aaefb45cf36b5f3c573ed6b7115acb1fc88d6300bc8bebf43cad7ced7946b43ccad7cd5ef15ed6a642a27da35a1e255f68c38b146af1422340d3ce9,0xc550b2778ad63cf1542d53e4b73e1687c4a3529c9cb4928d477b1f5eaf1145789b3c51ac89e3677d7e845afbcdc8b5f74b911ad1cee45afb99c869d7e3ad12b,0x990ed142ae28aba18a30afa28abc38a4455eaf048285593055d0930615f05847c4ad587256ab392b555c95aa8e4ad467b1543034eb3b78aa181a7595bc56b2a7,0x56ac50a93dad7db8f95a90f15617271cf862df09c625515ef916b08722d60ee446b4])
def n36d6_4 := F Wd 414 ((U 512 56 [0x197ad50b438aad50a1d037ce7f2b5aa140df0cd]).take 17)
def n36d6 := ((n36d6_0 ++ n36d6_1) ++ (n36d6_2 ++ (n36d6_3 ++ n36d6_4)))
def n36x6 := (I 128 (I 64 (B n36d6_0) (B n36d6_1)) (I 64 (B n36d6_2) (I 64 (B n36d6_3) (B n36d6_4))))
def n36d7_0 := F Wd 414 (Y n36w 430 512 [0x9e11df2af9e24010fb5af9e00077dad7cc840afb5afd209e56be64395afd0c0cad7e099af2af9e1af52047dabe7815809f7af9e3e32b5f3c0002fb57cf120007,0xa5c0978c7d7c95ad09d7dc4e7845af9acdc9af9e3e00cebe780131f2af9e0579d4f1f045a9e006bcabe7890cad7f0022a786bd4825f706bf04f3af9e131f2b5f,0x4f3a73af9e23df3af9e225f3af9e72f3af9e74be32b5f3c353e56be78f0e56be645af9e165f2b5f3c2c3e56be78577cc1a92b563cc8b5f3b59150ebf1453a928,0x15ab1e645af9e000b7dad7cf00053ee0d7e0916be809e56be6439b6b8bb33ebf15afb91e3afb89cf32b5f322d7cf22bcad7cf130f95af9e25df284b835f256b4,0x2b5f3ce9cad7cf1e1cad49])
def n36d7_1 := F Wd 414 (Y n36w 430 512 [0x3b5af9e05df6aaefc51ad0f32af9e4c2fc6d6be78157dad7cf32af9e056147debe786d7cad7cf00073ed6b61f3c06bed5f3c0ac18fb5afc13cad7cd88f80b7,0x49835fa455f803c55f7eb9916be76bccad7f1e1cad58f2216bf15afd300cabe7930e55f3c13be50a92ab04c0af9e1153c65915fc00d7957cf369d4ed6be78187,0xabe786b486d60b5f3c10bed5f3c4807df6b5f3c0f3ed6be781d7dad7cf038fb5af9e06df6b5f3c0d3ed6bedc722b5be0abaf82ae3e138d495adc7c56b0878a35,0x15af9e01b4ed563e09e55f8abf04c872858229c13ae92ab04ab157f8abf48abefe78abf483157c01322be6439957f3a72af9e32f2afe019])
def n36d7_2 := F Wd 414 (Y n36w 430 512 [0x15afbd9e2b5f723c56bece7322d4ed7995a9e72f2b5f3c373e56ac4605af9910b52514df3c032af9e0b1f2af9e0adcd7b57cf058e247da358c1afc56bf04f369,0x7cf05cfb5af9e0130ed5f3c153ec405c0b04eba4ab387f8abf43ccabe78cb0af6b05afc55c1578fa1e0a1f69d77cf04efb5af9e099f6b56209e55a5f05627bf1,0x285ebf140bd68784d7dad7e2b5fa456bf04f2e1dad7cf08afb5adc7c51a9306bf43ccad7e9801c3b5afd209e555ebe7995afd0c0cad7cf0e1203ed5f3c17bed5,0x2b5f6bb9910b5f663916be76bccad7cf140f95af9e72f285a29d7cd04f95ad0f197942d7f3f8cad7cf0b4e06d6be780151f6b5f404ca4fb46b1])
def n36d7_3 := F Wd 414 (Y n36w 430 512 [0x22f3ae97eb4bcb3a16aac5aaebea4ad67ce4ad6e095ae564ad6a9256b167f8ad7f2115afc25e2b5f82bc51a9284b812f18fafd22b5f7ebc56be95c56b4f84f00,0x2b5622b5b88c0b51862b5c07c902d7e12e4835256ac12b5b8fa116a4ad58f2a4902d495ab1ff09e56be6ba7cad7ced7942a1d7c8a875256af1f422d7e9048208,0xed6be78877313ed6be785a7da05c0b58ad588ad638fe45afb61cf285af9e656be6cb2cbed0b5f3ca16be78567daa1d58fcad58f839108309c61eb5ac4412e0,0xad58f839105a92b5973fc56ac12b5fa1916beca7c7876b5b8f8ad7e878647])
def n36d7_4 := F Wd 414 (Y n36w 430 512 [0x6befa9e656be715e56b43ce9ceb43c7c32f6b5f3213a3ed1ad0f0e6fb5af9e1c9f6b5fc38bed6bf8707da35a1e650b5fce9fe3685afc56bf43c353ed6be78667,0x70fefb5af9e1f9f6b5fa1e1f5f6b5f3c3e3ed6a787b7dad7cf0f4fb5af9c56797dad7cf0f0fb5af9e1ddf68a753c3b3ed6be809e56be643955782bcbe0ac0f82,0x1dad7cf122fb5af9e235f6b5256ac79e231f6b5f3c44bed6be78887d886bf140bd49d7e915afb9dcf32b5f3c4b3e56be79d3cbdad7cf106fb5afc13413ed6bf43,0xed6be809e56be6429d7dad7cf132fb42d7cf130fb42d7cf12afb5abc7d08b5fa4127ad6a4ad6e095ae57f15afc25e28d49425c1afd0c8b5f3b5e656be78a07e9,0x15afd0f148fb5af9e28df6b5f32150bed6be789f7])
def n36d7_5 := F Wd 414 (Y n36w 430 512 [0xe56bf4321caa1d7e2b5a1daf2b5fa1addf2b5f35b3e6d1ad0f168fb42d62b5622b596bf916bf43ca16bf15afd0f22bdad7e878a77dad7e878a67dad7e878a57,0x1a1b31f2b5f364be56be6c67cad7cd8af95acb9fe2b56286c47cad6e3cd86f9453a9b09f2b5f360be56b809b01f2b5cae2b5c06338d49d64afe6bf7cad7e86bb7,0x48b5f82ea72216bee7722d7d2b2229d7dc2e45afb81c88a75f6e3916a4ad58f2a48b5f6d39114eb15a8c3ff0916bf46ab916bf468b916becf722d7e8ce73ca35,0x1b3f7260d5e0955e26ce4ad64ee4ad644e4ad6a9fa1155ebf15afe422b5f823c51ad20916bef7722d7de8e457e906012082d7de2e45afbb9c8b5f76b915f80401,0x1c438b82875256])
def n36d7_6 := F Wd 414 (Y n36w 430 512 [0x18ad622fe446b15ad862b562306bf9022d7e16e45ab115597bf0a722d5883393d7822af0450e0875eb146af118356228d6e23ae571c7b8bc638b9c0bc4bebf43c,0xdb9f056c7c15a9f05687c1595f05637d6220b59e3c56b3b78a10b4522d55eaf115acc9e2b5983c5558b543a92b578b88ad656f15ac9de2b58fbc56b54c56b137,0x285ac56b3478ad58f22d7e8643b5afc13b5ed6ac79addf68abd48b50de2aae8494ebb5b92ab6e4abf3e0af8f82bdbe1055e0aeef82bb3e0ae6f82b93e0adef82,0x56ac7c1623ed6bf04d74fb])
def n36d7_7 := F Wd 414 (Y n36w 430 512 [0x884184e30f5ad62b5b88ad701f241a92b56095adc7d20e50b5f7c3e5563e0c0395ab1ef17cad588200e56be80badf2b563ca93])
def n36d7 := (((n36d7_0 ++ n36d7_1) ++ (n36d7_2 ++ n36d7_3)) ++ ((n36d7_4 ++ n36d7_5) ++ (n36d7_6 ++ n36d7_7)))
def n36x7 := (I 256 (I 128 (I 64 (B n36d7_0) (B n36d7_1)) (I 64 (B n36d7_2) (B n36d7_3))) (I 128 (I 64 (B n36d7_4) (B n36d7_5)) (I 64 (B n36d7_6) (B n36d7_7))))
def n36d8_0 := F Wd 414 (Y n36w 430 512 [0xebe78b27cad7cf13af95af9e3e32b5fc36be56be784c7033ed6bf04f2b5fa1916be6ca722d7cd7ef995af98195af9e1af2b5f3cd4811f6b5f3c01bed6be78017,0x56be78b27cad7cf3a7292f5f3c7c656be78737cad7cf0daf95af9e019497af9e131f2b53c35e56be79a9cad7cf1f804bed6bf15afc13c043ed6ac7c56bf43cca,0x76b5256b61f3c063ed6a4ad58f3c05bed14eb140b805a2916a845a75ea4ad6c24ad58f8ad6915afc18ad7da0e645af9b2dc8b5f3653916be76bccad7cf166f9,0x15afd0f32b5f3c4ebe56be78cbcad7f00cabe786bd4ed0b5256ac7c56bf43ccad7cf197957cf352fc6d3af5f3c09bed6be78127da168a75f3c073ed6be780d7])
def n36d8_1 := F Wd 414 (Y n36w 430 512 [0x1c13bed0b58ad588a29c326e9702d7e2b5f827995af9e2c9f2b5f3c7c656a78cbcad7cf0daf95af9e006bdad7cf369dac16bf142d6bf04f121b42d495ab1e79a9,0x1f3caa1d7c8b5f82442168a75256ac12b5187e2b5fa456bff09e656be78cb036b5f3c29bed6bf43c3876b5f8ad7e878407dad7cf261dac16a4ab61f3c0af6b5f3,0x7cf0d4fb5a92b563cf1e1dad7cf0c6fb5ad87c8209684b812f1ae85a29169d62d591f5256ac7c56bed673ccad7cf1f0627dad7cf0c2fb5af9e56be78597dad58,0x56be78f865ed0b5256ac7c56bf43ccad7cf196737da12d6be79fc6d0b453af9e1adf6b5])
def n36d8_2 := F Wd 414 (Y n36w 430 512 [0x1da12d6be79cbda168a75f3c413ed6be787f7dad7cf32b5f3c5939d9f68a758a2916a845a75ea4ad6c3f15ad22b5f82645af9b29f32b5f3c593e56be79d2cb,0x1d7cf140fb5af9e279f6b563cf2b5622209684b812f20e85a29d495ab1e645af9b29f13afb5af9e271f6b5f3c4c3ed6bf04885a92b563e2b5fa1e74ed6be788b7,0x57ef95af9af9f2b5f35ebe56be6ba7cad7cc872b5f3b5e56be6b77cda12d6be78b47da168a75f3c583ed6be795af9e457b5af9e2b1f6b5f3c53bed6be78a57da,0x56bf040122d7db8e45affc245afb49c8b5f68b916bed0722d7d9ce7942d7cd98f95ab1e6c47cad7cd84f95ad87c884b816a4ad58f3])
def n36d8_3 := F Wd 414 (Y n36w 430 512 [0x116a845a75ea4ad6c24ad5e095ab04ad6e3e845afc05c8b5f803916beff722d7dfae442168a45a75ea4ad58f8ad7e9048afc18048b5f78b916beef722d7c013c,0x1d646f15ac81e2b51862b58b3c56b1478ad624f15ac41e2b5c07c82096b5fc81326e96b5f8539204b5afc25c8b58ad7e10e45afc19c88d6281700b42168a45aab,0x382b83e0ad6f82b23e0ac4f82aebe0ab8fac56b4078882169d7ad862b59d3c56af1156c337788825e4dd2e042d508b4ebd588ad662f15adc456b2878ad72b8a,0x2af0eeb])
def n36d8_4 := F Wd 414 ((U 512 56 [0xc356a850e77b373d86ad50a1ccd5ce7b3995d1e7325a3c568f3ba4cc6932f86d1e1b01a3c35ff4786bd68f0d78d1e570d74d1e570da4c35fee35aa14399ab5,0x61ab54299c39f39f]).take 63)
def n36d8 := ((n36d8_0 ++ n36d8_1) ++ (n36d8_2 ++ (n36d8_3 ++ n36d8_4)))
def n36x8 := (I 128 (I 64 (B n36d8_0) (B n36d8_1)) (I 64 (B n36d8_2) (I 64 (B n36d8_3) (B n36d8_4))))
def n36d9 := F Wd 414 (Y n36w 430 512 [0x245afc13cad7cd7ef9b5af9e275f6b5f3ce9dad7cf197b5af9e1cdf6b5f3c313ed6be7806d6be786bdad7cf353b5af9e3f1b5af9e025f6b5f3c033ed6be78047,0x142c114e0a8704ebd62b5b0c56ac7916bf4])
def n36x9 := (B n36d9)
def n36d10 := F Wd 414 ((U 512 56 [0x30d5aa14399ab5]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 11 := by
  have f2 := S n36cfg (nx := B []) (nl := 0) (Z n36T 1) rfl rfl
  have q2 : L n36T 2 n36d2 := (f2 n36d2 (U 2 512 []) (by decide +kernel))
  have e2 : 1 = n36d2.length := by decide +kernel
  have f3 := S n36cfg (nx := n36x2) q2 e2 rfl
  have q3 : L n36T 3 n36d3 := (f3 n36d3 (U 512 56 [0x23319]) (by decide +kernel))
  have e3 : 2 = n36d3.length := by decide +kernel
  have f4 := S n36cfg (nx := n36x3) q3 e3 rfl
  have q4 : L n36T 4 n36d4 := (f4 n36d4 (U 512 56 [0x8d464b319]) (by decide +kernel))
  have e4 : 5 = n36d4.length := by decide +kernel
  have f5 := S n36cfg (nx := n36x4) q4 e4 rfl
  have q5 : L n36T 5 n36d5 := (f5 n36d5 (U 512 56 [0x8e1595e08039584f1a8d952365604468846e2b1ba0c6e3701d349b8ca693e9f4fa69369b4d1584e9f8e150a8081395862568cc7633194da6c0201412080282,0x4158ac562b208a8562b1b8ac6e2b4522854]) (by decide +kernel))
  have e5 : 62 = n36d5.length := by decide +kernel
  have f6 := S n36cfg (nx := n36x5) q5 e5 rfl
  have q6 : L n36T 6 n36d6 := (A (A (f6 n36d6_0 (U 512 56 [0x15c6e351bac82806861438dc6e3431bcde86430210c86432190c8671a1850074300004130080632830095003570095102810080402020100802024e4701c04,0x4e0287c138e04c269c4d84c269b0726eb213098f87c13099ad360502a6d389b8da6e3413098adc6e32b0ae34582b2190ce3432190c864338c0e86432190c86,0x28100005000000c0a0200002010080400000080402353c9e46a0000000047900008f639028146a05028d40a051a8a07c044dc6e383e4e262349b4dcc8000e,0x8f202011e40c35030d4f26f378180c0201008f2020109c00001a8d44e552a800006f000d44e86430d40000008040c04008100006008000800020f40201,0x40a40e860300402010080402018c805040141004f2321ca146a84140140a352a1510854420146a05028e80c06030d45005028d40a86430140a79030d40000,0x1a8d464581a95a411d8f8d46a35192190c5803c823d1f8ec7ab80a200e40a131415a0c133d002382837958ac6f37c18de6f378201106041bcde084dc6e349b,0xf2791a9e4047900804020002010040102010f2791a8d46a793d8a00402011e406f8200c864e4]) (by decide +kernel)) (f6 n36d6_1 (U 512 56 [0x1389c7325218064835039246a499190c0c08149b8dc6e371b8dc082b1b81008371b8109a4d020522724c89349a909084e6e371bcde6e371b8aa5504154aa27,0x438c506f37ca810279489e569a0409dc60771b8c0e8694219c60771c9c62e3038200e8603a180e8643498126e37418dc6e371ba2a6e371b8de6f37a693526,0x13954aa000000000864309c4f2d13dae5a0000000000000018512c239548b2c4f4b15608000ec0006000ec0006022ac0e080438dc6e3718adc6e3158201008,0x55a510810420400084080010810002100000002150c8400180c052302a9565d2f180a4aa552a95410e4860012e081489c0027]) (by decide +kernel))) (A (f6 n36d6_2 (U 512 56 [0x39cd47643211080d339dde6649b0193009334d802689a004767408004cd369b2b0a10c0794cc6689a90d244eaf1390c1006984c535382b09c4f4c9810a9600,0x9da6a791e9d26e77639ca6a473c1f10c864221268849a4d10a5c9b4da6934422126d369a4d4b274429a954aa429c4dc84422102085364d5d673362110884a3,0x2b1b8dc6e371bcde6e37020aa553715410552acfcab3e2b1bc854a0000402010080400040201008060400010424d158100804158109a04020104221020aa9b,0x2b1b8dd402b1b8106e374fcdc6e37418dc6eaa9b8dc6e371bc746f378207408379bc746f041bcde6f37158ac6e37500dc563715a29142b1b8dc6ea69b8dc6e,0xa2d068800a19081000a1810ac082b9581056045081008040fc10082a9540c6e371bcde6e3715410552a954aa0837c9cac6f2b1bcac6f379bcde6faa1bcde56,0x28b462b09c4f4e]) (by decide +kernel)) (A (f6 n36d6_3 (U 512 56 [0x4020100804020aa08041540c28038086a56190c86435290d50c861a8c8acbc5e2f0acbc040000201008040804020100200041568f1f044aa8d47a109c4f56,0x15cc89e080053aac6e37534ac6e2a9560d54370fcdc6eaa9ba0d2237154aa552a820012ba6126406f9d0d4002802020854a02158100993158105604524103f,0xa92a6a24913d405231a809d3b4f00d4c5602a79e4044b00d48944b00d44946f191bc6a6f1a9bd0c861a8d4643537954aa08190c86a351aa190c3519154aa35,0x43219c6e371a19c686432190c072b0ad0c58999610c08431590c8671b8d0c0771a1a22862b31d0d1103a180e86140bd8e2815ced8e082b0c81000b154c9202,0x1a8e8aa55030180c06138004e35000d50c861a89caa55000000000000010c08431590c8643219c6e3158a1c68603ca10ce34321a7a862b31d0d48718a10c08,0x20100804138184e27138000000210000000138184e271380000003980000000080404020080402010080402011d01874351a8e80c060301874061d0d40006,0x8040201008000804020100201008040006028000200020100804020100201008080200020100804008040201000180a00008000804]) (by decide +kernel)) (f6 n36d6_4 (U 512 56 [0x154aa6e2a9b8dc55979bcde6e37154aa552a954aa552a9548455040004e270002010280409caa55000000000040000000]) (by decide +kernel)))))
  have e6 : 259 = n36d6.length := by decide +kernel
  have f7 := S n36cfg (nx := n36x6) q6 e6 rfl
  have q7 : L n36T 7 n36d7 := (A (A (A (f7 n36d7_0 (Y n36h 281 1024 [0x7eb59116bed5f6afb5716b586b4035faa0aa655fa0aaaab6d05bca3b57dab0ebf5f87f795556b5ac3ad7e59eb0eb4fabeb5c85516bc8ebdaeeab24ef25ad6b,0x5555663b53eafdfbf7eaaaaa42aaa45e5afc7afd3e10afacc56a2ab973bd556db51a90b57556d4a00350c1bfdeade870ffffc3ad0ccb5ad61d6ac3ac3ad53a,0x146493c466961ca91585a9f564fbf76a44abef7dfb35488f5fa7fe455abb552255fbcb74a0df57efd93efd522555b6aaa91796bf1ebf4f83ebeb316a8aae5cef,0x7a3f4750532aba674b49ad29a355f5a16fffff93ffffff9399fffff5bff93fa5b5ff8efffffffe791e7c23e1111111554117bc79f212a28cf2493c92722ffe7,0x3ff93ffe437cdfffcdf37cd27d7ffac35ab430731384801800007680002355d1c279fa9153da0fd55917ff6455faffeffff590f5fa7fd723aed548957ef2d1aa,0x2637470ceaeae8569aaeabd1d6f28e8e69a36f937404db2d511dabec7b686efb5b682b2d5b69a94d6d5b982daab2855b6a395b1fd5a4ec551899a4ffcc6fc9f,0x40c0603000180c060305b42180c06232db4218c6232db414c632994545b4540a8b6f4745b7a3f471502a3a3f471502a2da8dd497bdb7a363db7a3db45435756d,0xa8d3da9b77740c060dd9240301800c06000fbf40c06534922994ce60a659244510812488c92286a8b955156454768ca6505318ca650dddddd0000030182da006,0x13018376480100c0600000318099327f5bfffffff932db8d2dffad7f0ff27fffddf2a3fdfeef57cb6e3416ff782be653284318c4650863188ca136433472adb70,0x20aa44a6532fd5fbf5917ffffd915555564f2d7e3d7e9ff572e77aa9128130ff27fff37c3903eb5fcdff9be04c9fe4fffe6903eb5fcdff9be16d32994c6dddd0,0x22a2db0dbdedba343adac75747455d57b6a996f2848414cb6d32eef280532a31146490388c92492496dbc591435462c59017efd59140c069154164f29bc7a98f,0x132db6e0a65532db6e6302994545b4540a8b6f4745b7a3f471502a3a3f471502a11eab6aaf4744361b6d]) (by decide +kernel)) (f7 n36d7_1 (Y n36h 281 1024 [0x14de635b4cb0dd8e6532ad9ab64536ec9ba636cdb90c1eeeec86dd307fc9f37cdb349758665fd5fbf56459b37efd55555b6917bcbf565e2aab94cb6d5b98c0a65,0xad679e7acf844a4a4b23c8f28509c5b2223cf3d67c225252591e4794284e2d911070ff8b0f16b5996b561d61d717172a17b5c5ad7bab774cb59b764559374c6,0x56b5ecb592d61e56b5ade7a95fc326187f021fffde91d7bfff27f0e67339925f7a099c224cff223f0ff3ffc87f0ff321c3fc3ac386b5912d6ab0eb81ac3592c8,0x2bdad669bef9bfef7cdff7962fcb2f1fff1fe5c9f7fdff11797e0e1fcb8bf875f88bcbf2c88f5f97e5c5f97e5f88961c3875ffe91d2dffc3af23ad0d644bfcd0,0x208295d26010419512a233a49297574106f705317d861ed7576e9dd306e9861ef61c3ffe9352dffc3ad496bf1452494fa85ab587fad6bdaeeb5ad61d6b95ad6b,0xdfe614aaf987bef7cc7cc40fef4a69654a84aa9ead25a526970993041f96f93ffdefcb7fe4fffdbffffff7fffe4fdefffffffe7d75751aa4a69757414aa815d,0x15ac896b2dad7ff96730b5cc167a94d3d682cb56fbd26a5bef5ae616ad5ab56b980d6ad5b16a51497514dea4f4f5ebdffd2baf9807e6017b1452414f76d830f6,0x5d131a492814d2ab511bd5d35a73475dbc387f874bea3cc2d5ac3fd6b5ed7b2d6ab0eb81ad56a55696b5ad7b5ac387f870415ab587fad6bdad2685996b0eb9e,0x1d98dbdf1c497270a8856f7a2da05757415de8e9886a6018682baba988de92ba0530082babb0d86e8f46980747a35d5d15931ef25f40c59498d25350d4c261a4a,0x15affbdbf7fdeff27fffbdff9326b7ffffc98eadfffff26b5ff658a77fa61575a3fff93ffe67ff4b697b6dc99d3cd444b7828a2fa7bc71c70f5ef1c5efedfb6e,0x2bfffcb13264fe91fe9357bffefffc9ccb7fe4b3dfbd4c6869bed41f844fffff47e4ff3ffcccbc74efd7e41d53ff7a92d2694f7d49e3c5509935bff935bff93,0x1dae1df606f7bdccaa6dae8af5e8cf24e1877bde42551633baf6db935a7ee8896f2d17cb13264fffffc9ccb7fe6751e7ff3bdc157ffffdf93fcfff3337bfd610a,0x56b43870ebffd7ff875cb7ad6b4a6bf34ca93cc2d6abdad6b5ac3cae56b5ad6870e1d6bffc3af6b5adf35f9deeb5dad6b5ac3cd5dd6b594f65ebf65ef765ebc3,0x56b59eb0eb95c5f97b5d4d64e25afe5899327ffffe4fd2dfff7f6fff6e55fffe4e67def942f45f5ad0e1c3ad7ff875cb7ad6b49a01056bb5ad64b0f2bf2d644b,0xaf5eb56dfcc1bdef70525f96bf1ebd79f324f976e05a4e2a8dbacc1c3875afff0f2deb5f682d56b59eb0eb95c5f97dabed225ad6870e1d6bffc3ed6bf3ddc17e,0x10ebf2c3586bb86b24ef25ad6b5ad0e1c3ad7ff8796f5af605aad6b3d61d72b8bf16d6e72c896b31327f37ffffffe6058bf2d7e3fe63e5727ca6f988bebd7f9af,0x1e03afeb8b0d61aee1ad37a8b5ad5ad0e1c3ad61e2d7ff8796f5ac38b5861860b55ad67ac3afcb8bf2c3586b2712d61c3fd6fc3fbc186b0eb5c5cad6b5ab559eb,0x1fadf87f7830d6ad567ac3afcb0d61aee1ac896b5875ae2e56b592d7b5ad7c2d0fc3980f3f3f38ff13eb77b5a1f7b0ff93f2f16c46079249bdcbed6ad6ac3f0b,0x9277e4722dec8888f3e7bc44bf171f4fe14f8b13aa9c23c43caeb1f5129707f04795e2774536abb3f7b3f726efbdf97d34fe38e3c7fa40efe20d417bdbf6c387,0x12223cf2f5cbc44b5ff4f5ea7c589e545e8af87929291e479429755c8e7e47c8e7de4c8fbdefcbe9a7af5ebfc7fa40fc45ef5fd91cf3e29f21111129291e4794,0x62e2e4f7fde849cd17d3aa8b72945159f9167e7e1e45f9f93e5211489df0a49f47d3cb8bfc3cf3e129291e4794285bd9108f91c894948f23ca1420d467791647,0x193fe9e8b8bf45a4e2a7b4b3e4e43fe4cf55fe47dfe4552b97d3aa4f2bfff93fffcbf2fff27356ffe1c734b7de50297dee0ff7941a27e3d6bf647df8bc5ef7bfe,0x5494f3cf223e1143e6cb644096472222d92c8896b3c964479e4a4a4791f14f85365b224ef2c8e4445093bad19111e7f88973de24518b3f3f0f9ffc5aff27ca14,0xe77a91e508888b3bc8f3c74bc5e8a8c87a2b2489ed2c461690b1429279716bf4518b438b55ad0e1c3ad67fe2e7e6d6bc8eb2595d724936b5ac96b5878b5ad6b2,0x1f17a3ba5a7a854a7c59f89c57e45a87ad555a7e47cef3ff27c94948f23ca1420d4677908f91fcbf2cf47e9708d797e5c5f97e5defe3cf3e129291e4794281a82,0x2a1d2494a2548f413cae4cedde51b5b7f4b3cf523ca29f0a11277911142222d1a7745a33cff14]) (by decide +kernel))) (A (f7 n36d7_2 (Y n36h 281 1024 [0x3ef9b8d69877186a1d062def7107b8fbee3c7df86e3f7e3efc7df8fbc3f78c4e18c1a66f66669c3496830099ccd44a0e79c39e7189e70e70d721cd7ba889772,0x87f2c35912c885ac3cff9fe1ff3561d6bfae573ad561d61d7f58cd0bdaeeb55ad7ef9f7ce1036130619f7e1f7c818c129357bfdef66e3c386e351680cf4c13ef,0x1868298e8e955262db6d512929a4c04e1ad50eba2573361e7fcff0ff9ab0eb5c5cae75aac3ac3afeb19a17b5dd6ab5ad7b5ad61e7fcff0fef2c3ad7161ad6ab,0x4d262187ef7826f8b16f07bc1ef794baf780145a0090030f7812ca95c873ce1ac35aeae82bbd1d310d86aeaea5740fcc020aeae820a601f793123d03d0babb0d,0x82f6b5ad6b0ff5afb7b561c3875fd6ae2d7f0eb95afe0ad5ed6b5ad61feb5eeeb5ad721ad56b95a1ac35861ae43586bed9bec296d7a7f7bcb4fd3f948af7bc6,0x48122d92c896792c88387f2fe1d7e22f2fcb223d7e5f9717e5f97e225a8f537ca654df7bca357bdef7be63def7810e6c890d07e0fde00e1d7f05c5afe1d73fed,0xad77ddc16ab5acf5875cae2fcbdaee44b5a4fff54696ffe4d6fc3fc9fffffbea37f5aa7d7e52afdd52afa9b4a757fff27fffd7f5aa14fa8ffe494f3cf228447c,0x15a1f87301d6fcb7c3f1fe09fd6ef6b43ef61ffbdfd6deeb43f1c07fdeffdef7bbed6ad6ac3f0be03afebfaf6bdaeebbad6b56b43870eb587fad7ff8796f5af77,0x269374d3f3e6dff7b3492f0c65ab774cb5ab3139f20d3e6903fc9fffffca8dfe4f9a5e7ffff93fffebfad1467ff27e490d0b40f11924a89b927d19ffc8bfaf8,0x56bed8b5f6ad0f6b5ad6b582d6b587974640e8a32492233724a892434aa881ae2c30d1456b5660e1c3ad61e2d73f36b5ca85cdad6b5ad6b0f16b59b7640e6dd,0x5301af6e86a603586be0c7f0a7c59f9c7f8879954c7ef67fe4f929291e4794285b2df97e59fc2f8f2fcb8bf2fcbf112d6b43ad61c3875c5ad53a5fffff87ed,0x303c924dcd996ab0fc2f80ebfae2c3586b0d716c663ec29f167e31fc8879954c7b1b19ff93e4a4a4791e50a12af44ac5797e59ec6b63f2fcb8bf2fcbf112d2fa,0x2bb52f741333ba19ccc52b9a266a61cacbd2b99beacbb55c2665abaabaa5127342ed57a19b9e2e5fe8b6c2d3b832f0a68b3f38ff13e655307dec3fe4fc58b11,0x191654ce3115d7ca72f75e322778cb0e1c38523a47c7d518e1009c48672bed2fd473462bcd0d309027ff9470e1471219ccf8e41a6bf515685eabc7179a5eaa7da,0x1304cd4c352d94c3d45622962c7544d48aac0d30540a53cb5f8f566a00a3e612cef6e922bb09514a2734c1d3035164ae6dddddd9374d33202c9e5afc7ee98f9,0xc09ffe4c06030180d20619fe1fcccccc19e33849ccfff306691f0a47948f8ccfff26acb4cd5a0ce7135693566268d5923cfff269583098319580c06034ac1e3,0x3264cc648933ffcc19a47c291e6499f9311906724918aa891e7ff934ac184c12b4c95a4980c06903f3f9031837776146004210661ba006300247632800c609e3,0x148f8cac069581e980d2b031980c0603481f9fc84f386eee845995964ac126030180c013ce0063049e0299426566493cb5f8f031f21022aa980c06220c33fc3f9,0x3288a693cf3cf8be87c8445e6a44f19a9178bc4791e50889c55504120318422031c28e0cd8c0860cc240851a4702148f06691d8d23c92402190a388c8338c5d4,0xefa3a248528f6ad2899324b21445d0ea52eaec357575761b0d5d5d86db4a8f3be1abb0d05ddbd6b908a1a0de1ab5cf56a5eaf57502ba14c7d5fa1d2474a164d7,0x416729cced3b6e9478d92a]) (by decide +kernel)) (f7 n36d7_3 (U 1024 51 [0x7660976c00a002eb0b40065c036aeb1028080b44700c2d039302700a100080b4070d4070a42901d9301009024420029800c0369c0aab8080b40301c29,0x1a2571a15e5a0640426cc426609b26d5b6c8976bc3b0000013de9021930000b00197020070d43501c270fdf309c0711c4701c000004f13d8a108421080800007,0x19b0380900db56d80a100080b4070c40700c4701c00000402444001c0001c0000007024006d00a1000711c070004701d736656d6698b6254367d5f6798f64931,0x290e4070080201c0700803654030243e108080000001c080000401004010410299400c3b24442108080000001c0800009010091000700c090f8420d40000035,0x401c0e66c431580600c096440a7b4020080355c0e66003024047ad9700c09024420219f02403695b90f80a29abc2742f01c02008070080701c314c89c0f898,0x3e0f8aa2a8910f43b024060180701c0401041100031c1a20f89b001a21c003039a56f2bf0284001d4d680096eabd028400200701c0701c004e981010000180a,0x1a7a4442114911140704c130381304c130380e04c4010c43200a804c132443d0ec090080201c070100426c0e2a8aa2a8aa259a6520962a8aa4cc402a84010c42,0x108421089719c3d01dab6beae0297b1000801c0701c681a0681a21e6a00e038681a04310c3e0f8681a0910f40e0f4680f43b0f445108420f43d0f44501221,0xa102472028720280a0280a1c80a1c8000004310c42261ab000009b5ac5b9ad108436cc4310964ad096259446e5606e04310d346f15d6ed7a6eb1baada76b800,0x3d4d4402a8400103b01009020081044001c07010041084210eb7109ae0340d0380d10c420f83e0340d1084310aad0f80e0383e2880d034a20f83e0380a0340a,0x9a10842108426cc431089b1089a108420ec091080926c9b2689a109a901004261b710c426d89b1084010c95108406c0aa2a8aa2a8711a43e0f8aa2a8aa2a891,0x73028730380a028730f87303474028731d073028730280a1cc0a1cc3e1cc0a1cc741cc741cc0a1cc0a1cc0a02873108431083e038420f89b10c9a1089a10c9a,0x130381310db526c4304c130380e04c132749d10c0e014050383e0383e0340d1d00d034740383e1d00d0387410843109aa0f80e0383e1d00d0340d034741cc0a,0x3d0f49b0f40100401004060100401401010000180500001000040013b01404010040040401004010040103d0103d0f8980280e02843038430f80e0f81304c13,0x86f8080200815808108080240a020080f842021bd0203e1080802000010080f40e1a0681a03d1a0682709b0f43d0f83e1a06826ebf0380e1a0680f8910f404,0x80340e15808020081580803408020080209d0207b020300200d02008020090207102000000080a40802008158560200815808024420200810c9a1580802008,0x80a4080280a000080340e15808020081580803408020080209d0207b020300200d020080200802808024710200811408020080a412020290a4080200001008,0x300a4290c4290c0290a4291c4290a4090200801c070f4040a4300c030020290a4080a47b0a49d0a4300a4300a4290c4290c0290a4291c4290a4090282902008,0x7b2747b2740e0380d0c00d0c00d0340e0342902029020430480d03471024710240a02808020082600802869010290c0300c0080a429020291ec29274290c029,0x29004070000001c2900c04018290100402408020080a429020080c4080a429020080c0300c0080200802012020080202902029020290a408020290a40826098,0x29120290100601806018040100402404101c05f0030202d01c2901c0311c0701007744040a4300c0300a4290c4290c0290a4290200600008014020080500430,0x40100b704310c49d008022749d018060180801808018060200b0182901806ab80b19c030202d0a40700c6701c290c0300c0300a4290a4290c4290c00000004,0x40100401018040100500404000060140000400010000100401004010040103d]) (by decide +kernel)))) (A (A (f7 n36d7_4 (Y n36h 281 1024 [0x2c70f5100000863e9c4a009ffe510630900991dca901c4a91ce1d162c12038743bb9dbf3526dddddd31bb4dba600158560520f2d7e3f74c7cc926d92810139c6,0x29bd6a6f6a84ded509bc1379937dd37aa6f3797dc18fe14fe3c7f1c1f161a4f3d389f8879292978bc4791e50a1954dedefc7ef67cf24fb22d9600218cb000160,0x188c98f8541a7240dddddd000301954160796bf1e063e6493045311002a802a8746d4d6f46ada982a8180c06e8d0e8d302aaaaad5a9afd56a85328026f54df53,0x1a1f30a1a1a1a1a172aa8684f3cf3e2fa1f08a111115c14a450a52910ef88a15a59138f2285a8f2284e71142f59de44448c45186ac1868a34343dbe4924933f11,0xfe7c2709c3182c1ce000000003060264c9fcb7ffff93916fcb7feb5fc3fc9ffff77ca8ff7f82db1577a2b8fc799ccf8fc70a1a1a1a1e3d0d0ec143434343c7a1,0x2e22222293f99927367f3f9fcce67f9fccc94e6cccccc939b324ccc84d9e9a24b04d926ccc94c2667ce667a6834c87c2427387f0fff0fe1fe7ffffff930ff33f,0x25f99934d9fcfe4fccc99f7a4d21e79e7c5f43e422252278cd48bc5e23c8f284e2222227155411e79e7c5f43e1142222252521df112c88f23ca1388a17acef22,0x564c993f96fffff27fbfd90ffeb7e5bff5afe1fe4ffffbbe547fbfcf3cf3e2fa1f21292978964791e50a138b644479e79f17d0f909494bc4b23c8f28509c5b22,0x3f5ff909e709bfffe724ef727e613f9ce13ffccdbcd2736f36e121333324d7caf27379bcde66c93264fe5bfffffff27ff82affcb591ff267cae4f8b7f73be45f,0x13ca388889c44516e4b25723cf3cf8be87c84a4a5e2591e4794284e2d9114b9495ca4f3cf3e2fa1f14a111292978964791e508b7089c5b222fcfe5784ebe70f39,0x1812670271c0304628481432112860488c942e7250c091c7a7117438d445b716889eba32cad9348aab2f2d7e3d4c7cc8a6532a9129e79e79f1644508a1a4be22,0x1e3cccb1699f1d5ea726b8e0bed391414333a199d0f1e878f43e3f1b9f542142c8550b8b533a199d0f1d5aaa17d2b8f4212b50f7980a171aa85c7aa1208a1451,0x3f555cca50f7be861f97def7bef83f782499849c745180018221204844a1812499f88c464c0834e3d95245bea67c772e8b71e66a2d039d45a67c758681cda421,0x3cde7cc92ed916c8b70dd968c1417efd55735003019422ac555853cb5f8f531f2514ca6552253cf3cf3e292c88f84c8d1292978964791e50a138b6444befabe,0x82a8796bf1e1cde7cc92e085b22005ebcb0001605eab8d509ad0004a1e5afc787379f324b814b6440bd782be1fa74281057af06ebef0db9102a8796bf1f28,0x234ddba219bb54e2d3ad50698d38e9500d38441a613ffca3cdefad232433f1cc8cb50d348e1264975aad3a9e357528944c99240b03a75c84b003a54000582d6a,0x5cc002103b940010814ea76a9c133313ca60a8bb7ab140bad5b73a95d04528945dd5adb82490924c992574a75e85bdd8a48e91fd51ea858a9d9a7128698d316f,0x316bf49e1e52493278450114510924581027a043c8a481011451ffe49249167e2d7e9f87914fcfc86dddddd31bb4dba6944a0160796bf1fba63e64925338c45b,0xf8fc7e3bf8e4ea62df8e51451fc9f92492459f9b5c5fa4fc3c972499f909c52228a3f59f9214852459f8b5fa7e1e453f3f2233a28cf24922c9]) (by decide +kernel)) (f7 n36d7_5 (Y n36h 281 1024 [0x1fad7f0ff27ffffee2a3fad786bf7257eef257d55a05dfa2d0daac5824077e96bc55fb96bf7796be13c9a6fe399792298af27c77f1c9d4c4e31e6435e48a62bc9,0x1aad72d020afaad0d86951b8a8ddffcce8c97af057addc6d565b0d5ae1a1d7d560f55ae4a0415f55a1b0d2a37151baf7ffff0dfdef169327fffde3a5bff935bf,0x42395524fc9810204981024ffd56a2cb2cb04b16ffcb07aac1cb6e3530596ad5bf78e96fd6ad2d558b38a8cb1686d562cbd782bd6ee36ab2d86ad70d0ebeab07,0x1552b97fb792c8776e94197efd90d34df685485a1faa65a15b0b426569a955642b94c5b97d5fbf7efd552555f2d7e3fea9eb24902b95494942228c000c11924,0x4606271831a792e65530739b67467189e79e4bde5e7bed3c9d79605e0bc0024bd4c168220bc000000240bcb85f60813f24c2d14cc5a199493eaa4bbd14cc89a8,0x269e4b9954c1ce6d9d19c6279e792f7979efb4f2702c0c6c65800080d8002d063009082e3302189c60627189f665530739b67467189e79e4bde5e7bed3c9c627,0x9016d54141541488ad0655aba948b65282fccc989cfe7f3f9933ef49bf320c4e303138c4f70529f2d7e3e7183e679b49e62ee700bdc801d394e3138c0c4e306,0x6664c0ab9f2d7e3e4c7cc92b534918a57af5ebd7af901543cb5f8f5ebcf9852536e99d1e8ca65d896cdbbbbba63769b74c0a41e5afc7ee98f992494ce35f47a3,0x3e602bd21bbbbba00060302c0f2d7e3c0c7cc92aab0c04620b1351b26a3760431960002c0c6121000013ffca20c6120132010c950d38df5037b50cd04036ecad,0x12643b6425a3202c0d340d682c000d3402a8796bf1e03199f2526429b000270380a7f3324c9cfe7f33667de9273ffcc998c877b96437f1cb0b452bfd6c3f3cf5f,0x2ba6d95d9995d0559f2d7e3e79bcf99266497b9992714cad73333b2f5e0af8829e8a0415ebc1543cb5f8f5fcde7cc920dd7dc8b6e642c87a2e5a3df416cb47a3,0x65199164c98791499e993249484526d0a4fcb0b516e4f650480017e802c0f552e145801e9a0002c176d02a8796bf1e1cde7cc92536000004e070104ad7326676,0x317bf4930f2924ae4c9212ca4260e8a7f16e516ba9aea60bf7e87d2555f2d7e3c14f59242282a92ab949519d14564f2294c5afd278794927927924285114564c,0x92311461ab061a28c9244f6bf23d991188c622984a93199196aa190dd4a181a32867249069c05451084b162d7e810f2920480b24291d0a488a328cc92645924b,0x19feb5fc9aac9339987f7b03d3795f98c2d29f41be54dd57df1a1d9993f8d4ce7c28a4fe3536c32594ae432ba6a26afbf2aa512d1486b7285f9872a4985a298b7,0x2b670ff26644ce7c3]) (by decide +kernel))) (A (f7 n36d7_6 (Y n36h 281 1024 [0x26398e3138c0c452164e313cf39b6718559f722ade734fbbbb1485939a40cdda644dba65532c677348ab2f0cd554355f9d6ce4ff14859f273fd6bf935577e455,0x3023181102a6e60f6a608b9831ee84ad2b054d6ada9a2c6c6884800e6e6116ca9c4622e55484491ce04652a3ab43138c0c452164e313cf39b67185574f22ade7,0x342450d0f1e86846f99ccf8fc7a1f1d0d0d0d0d0d09a85b0aa146228cad286112864fc988c461ab061a28cc5c0a9069b9f5286864924c6bea31d4d6b1ada9c0,0x191147f3ff927dfeffa2e1d4834e8686492661c387084812a8d7d50afbd97c691c3851632b1c609ac7090cf1009991a738b914f954f1cf1b414ed571e878fc7a1,0x667e04333338fbe666e392733ffccfe45be09a92ddb3f27f33734073f903ff264c9ffe893f810fff3f9ffbe0caf7ffe4e667f2f4b3d9f82ded150b7c924fa311,0x9a66f4cf7b667c763331eef1c822868482266f5eccf8ec6c7c732fd4f9518872aa8686674333a1e3d0f1e87c7426a16ce998a86ea85d6afc93f999264e7ff,0x555746a313c8c2accc8c4eab3e99f7d9189559dc87b955f5fd3f57efd5559fab166cdfbf571572aaaca8aca44ce8684899b1f1e848a1e3b1ccf8ec6c7c7218da,0x679c6270c62799d899cf3873873cf3cf38738c2ace1804ce661cedad063138c0c2ace311567cb5f8f9c60f59240266e7552b94ff57efd55fab166cdfbf56fb55,0xaad8555facafd5fab8acab374a2dfdb87b70aaaa74bed5f6e1ed0fb7b70f6f6ccbbb430d57eafdfb335b0b335afeac3565534dfbf57b5c1a599ccd5555b6a5,0x1996ffcfb7fffea0ae5f68e8c75b37df8bf7fcb2f1fff1ff0d7e93ff7be5e2f7d567082d850c33fc3f995a5609c65eccfdc67093905509ffe7ee1c3f671c65cca,0x3b2dca2508a28a316045afd1187a32149b8532142934578d71a7e2a2a8796bf1eb4e01a3d65a1be2c9db8a49c4efad5a4c9fe2d7fedafebf7cff933ffff935ac,0x131cbc7289329ecd94fe53d7f68154096bf1eb4e03a3dede54f5eacf4f62e4edc5ef92c9c2b3bff158569a6bc738dfaa8aa1e5afc7ad380a8f59a86f8b264b6e2,0xa92d7e3ea6a7d4d6a753fbf62e4d4d56a7ef12c95b7a5fabf7e92aaf96bf1ff54ffbf62c95502571292e8d6a6192ca5721ccda994c92c8776e942a55e2d918fb,0x198b5d4d753a9d4cc6a9bfd5537fea79422ccbdfaa67d4e04a3ea61ad15db172657ba9d4c32b954c2408583c540256b95cccf96b95cc13532ab535a9fd2f7b655,0x43efb507e2e482d07a0e9e2b90167ad2559d5aac16b56b0e1c3ad67875c5ae57ff87dacbdb5ac964e5b9775f972b95ac38795acf95c5ae57321e56bf4ac9652b,0x2edf8b78bc5e5aafcab5acc1e56b3e5716b95cc9a56b95c9832594ad560b05ac3870eb59e1d716b95ffe1f6b5fb6b2595d77ddd6aa1ffae2fc05303e05a3de96,0x19934ad72b92594929292cf3cf223cf5c2287cd913888897e5f888387f2d67f9716bf7c3f96bf2fc4b2f112fcbef78a2fc137c7f379fe2c1f7de83f173def007e,0x4381eaa7530c30c399ccdb9a0d6ab95ac38795acf95cc84b8b93256b92594916ab995ad61c3cad67cae2d72b990fe5ae5724b295aae656b5983cad67cae2d72b,0x488896ab95ac38795acf95cad8b5cae643cad724b2999ab55cad61c3cad67cae6425c5c992b5c92ca2e481861873cf375066d81a838228399bd9986b3cf39b43,0x13cf3c8f591143e1024444b25aae7805e143895f0b9055995ae43f13c139055095ae43ef61e77b9555555ae57ea875bacaed764a4a4b3cf3c88f3d708a1f3644e,0x7f20ab33333f789e09c82a84fff3f77bfb3bdcaaaaafd657eafd5bacaed76b05adcb5870e1d61d7ffc194b7eb9f875ad6e5cad81e9738ff85534b538d488b64b,0x2b954fbe0baf7cbd9f7c1b5ef92c1865a7dfef97b3ef832bdf3718b7c15571b9d4186f430e7dfef9948ebdfef7b371b7980ee30d9fa0c5bfeab3c02f0a1c4ff8,0x578a2ff6f99a0f3cf3e2fa1f148888a114a148bc79422271111388f3cf3d48bc7945f43e14271138888a168ca56f7cfbdecbdf7cfbdece38fbd75a2d71bd0ee3,0x489c4e22222285d044479e79e4a4a4b221df111e47c5f43e1470a8b3bc889c444444e222285a32225a4c9fe2c1d4b3e4e4f2d7e3fe4cf55fbb3bff27e668552,0x12e83cf3cf3e2c888a102a45e3ca111388889c515717efaa321e8aa28c9241d4b16c461690b142924924879e79e4a4a4aa52c8877c44791f17d0f851c2a2cef,0x13cf3cf8be87c284444445a3]) (by decide +kernel)) (f7 n36d7_7 (Y n36h 281 1024 [0x514649242924924f3cf3d48f222228be87c285088b4608a28ac085214581027a043c8a409039de779de77a218a4c7473bd0c8590e8f4732984c73bcee8f465a3,0x1a188c91a80c34518b2492491aba9250ce5645bc94c5093c0a121e0a8a32490cd2c0810a149249024090f3d48f28a7c2845b1111423cf2f7a17888b465a3451,0x279e794921ba59e87c2271111111111138ba0f3cf3d48bc791f211291113888a11138a508a28a2a53c8c8b31da81c0e2311924924923871b25e5d188a32861ba,0x1f7d0fde5f7bdef7bde066aa86bfeaaf5457868af5e8c590d540e0717a2be23162cb872e1c4623249b4d56e1df69868a51ed34769c97bdf6992910e97bde3c8f,0x1f7aebe5f7bdef7d5fbef7d50c3]) (by decide +kernel)))))
  have e7 : 462 = n36d7.length := by decide +kernel
  have f8 := S n36cfg (nx := n36x7) q7 e7 rfl
  have q8 : L n36T 8 n36d8 := (A (A (f8 n36d8_0 (Y n36h 281 2048 [0x70ae65605c56656b90f8ce12720aa12b5c87c3843cf6f6c91ba55b0aaab5cafd50ebdab2a46a971458c54a78adc1f15e10ee5e38cbbb76bdf6b9775d9646be6b,0x19999fbc4f04e415427ff9fbbdfd9dee555557eb2bf57eadd6576bbb1b5d6db73b5599453dced48ddbfbb559f5c6feed71dcef7bbaed6ebb55aae7082d850c32b,0x15ebfecf51a37cf366def752414b51b729f98eede6b2f74bf3d83f9af0e5e2bfe7b348a7be7f76f6e5ab5cbf3f3f35303551be6e5afd567805e14389ff1f90559,0x19e79ea367bcf7559e79e56b90f38c4f8ccf3bd9e791d9cd354e018ae7da757b3cfe6b529f9af5fe6bc8ed79af5f37cef356cea3cd6dfcc1bdef7735573f3bfd,0x3b1efb1f51efb1d7df51ef7bec77a147f2af7d8eebdd21ba42ed8f7485db1ecef7ba423138c0c4f3d4d13cf3ce304768da0ba89c279a091ea9d56736cff6718,0x36d23f5b1c10763ea3af5ebd7ea3a437486e90837ba43b1d215fa8f748751d21ba43773bdd21bdee90ec7486e90ea3a43a8e90dd21ba437ba4265a2f70763ec7,0xfd9c6279e7bce13a89c2f75bcf7f1ceb3cf3cfff24e7189f199e74d753cf2e9f73ba67f39d53754f3ba54001d8e0ec75ebf51d7afd470763ea3af0751c6df6d,0xdd56f7bcd7329cdfabd7fd9dcc6f9d54275170bdd6f7bf9b9addcef535ab6a7bb75fbb0de82e687146b83b7b7442a73b800c4e303138c4f3cf79d5679b39b67,0x5ca3138c0c4eb61679c6279e6ce6d9fece313aacf51b79c1751382aadd6723f448680ce79e7ff92738c4f8cce68d1469e48e79cc79d3bd4e00bd7af5ee7617af,0x635137eaf5ebd7fdf3555f355bcd5bcd5fabf56eb748556f36e90cdfba8e90fd486e90def74868b45d4766acdbafdbaaffab7bdd659d2e2abdd6f7575d521,0xce3030b3acf38c039ce13b9aacf3ce6d9e6ce313fd559f73ba755bcf3d4e75b3a338c4e120000df24ee4aa79e6aacd5ff557afd5f37eaf5ff6350aa486a691ea,0x4dd1a1d1a60555555ab535faad50a6507382a69bea69bdaa137b5426f04de09bee9bd537ef6b534deb537b5426f6a84de09bcc9bd537aa6f43f4e761379b6718,0x402f24f799dd152ad49dd2b357eafdfaae7f7eadd555555566acd5fabf5675f1ab976aaaabe55be3d7e9e12282a912dd5415401543a36a6b7a356d4c1540c060,0x1555555559ab357eafd5bacebb572aaad4d56afd5faa0a650555554c74aa3138c0c4e300b8d9c1679d67559e6ce6d9fece313aaba7dcf79e79e7ff9467189e649,0x4ca37aa92d1a255189c606275b0b3ce313cf36736cff67189d54171b384eedcee73aaadd679e79ffe49ce313c98d2aa2a79c0213d4e992a7fabf7eb9afdfab75,0x48bcb37c7afd3d47548ae6abb5daab894aeabf57efd555559ab357eafd559b37efd5badd576aae55559d456555f2cdf1ebf4f8fd4aae252095caaa96b1584455,0x769b614a7376577db0b77fd72e3390a44f8abac6d77b72dd5cb66be6bf57efd93efdda96d49549254d5529cd55fabf5492d2cfb55d92927a5259bf56eaaaabb5,0x3eff9ad66aacdbbfead85fb77cdfb77ddff49354eb61679b39b67fb77cf778c4fbdaed6c4d29ee6fde37f67a8ddcfc5a156c2aacd59abf57eadd675dadf7b5,0x7fbfdfe5cebee5ff1fa982affdcb527366fd6fffffffe4ff3430e5564a7d07d6c2ffeabf7f37f3ffccdfcdfcc87ff2d7e0ff27fffc77f7fcdf7bf75ff6f2966a,0xced3ad8e333f2c4c993fadfffe4a2bfffffe4e65bff258a7f29929a33a53a83eb617fffffefc9fe7ff999297452abea54297ff2df1dffd65f297ff87f93fffee,0x192515ff94e49e1c24c96504e539c27ff99ab4e6939a4aea6e2873c42710c64a78c93c670939ed9ed9ed99b2f710db199c6769278ce1273db3db3376934b53671,0x148f8523cc933f262320ce49212ea891e67e4f2b4c33cc65693c9e495a78e4995a5ecc9a569c269c6569349a4d249caa95a560fcfe7084f8670c33fc3f909e70,0x77b5fcfe4279c3777656592b04980c0603004f38018c12780a650999ffe6709c156709c2755090c0603018000c060348072e8030cff0fe64c998c91267ff9833,0x15533a5328098d2d85267413ffcfd18cd51fec98d2aa674ceda3935a048d51e8a05cda86d438d1c9953b7b75ee4c2a507ca8eb5138abef66c491d2a0fa39f46,0x2aa526954000c0603018000c06030181105002a3aa3aa3aa3afca25d44d6899512ba26d4a8ea8e4a689bd2a3aa392fab693aab6934ae8fd1d51d51fd589cd76f,0x2bf7eac8b366fdfb276f555555595fafd5fab2a6533aaab27966f8f5fa798eae5daa912b896eab755712f6806eeeee80000180cab8d500b0013ffcfd0dd09009,0x1011b0032c583444688d4424081c0e231192484bea141a0e071111b046a324ad089046c11b2c58862374afd68ca611aa234cae6e606532f9ac9e6a234a1d2fd,0x133aa94a8ce99ce505500550fbf564735003018154156c2c55595fafd5fab2a0a6754a6d2aac9e5378f531e0a6532a912a40a5511a1a2234b23096500df0208d,0x1c512c796399dc5067658e5068a35299d33aa51280cead8533a13ffcfd18ce58ff64c695554733b674a3d038a31402ee1a3868718e5169dbdbaf28e91aaee71b1,0x1555532994ca6532994cb8aaaf9aa91aa82fdfaa0aa06032aaa88d555faca828282ca8282aaa994ca653282994caaaaa46ab2c7963e28963a4748e51e8a2d628,0x18abf595fabf54cb2a4ee94cec5b0b1649c52aac9e5378f531e9968ca6532dd557625c554cbf7ea995669be9956c2aac930a511aaab615557eb2a653299654ca6,0x9b1c54ce72ecc63626c4377777400000c06055b0013ffcfd0dd09009550b0a4fa809ed151a0500030180c06000301813c500180c065fbf56459a6fa611ab1485,0xc98d2ab32aa6b0a652914631bb4dda6dd36e98ce318dbdae38a9a506b9b777774c631bb4dba6559905509ffe7e9b74d2634aa9ac293ca5318c6ed3769b74dba6,0x155fabf557a5195719555478a54a962cdfab4335555533ab27966f8f5fa7e51ac55a55d92ec9715572ed6eaa4b4a8954dbbbbba6318dda6dd302a84fff26dd37d,0x7093905509ffe7ee1c3f671c65cd56c2aafd657eafd5c56549952945ad8d73c565654d8ae132eb638c994cab8aa65a55fabf7eac8b366fdfaaaaaa4aabeaa539,0xcb997efd9596290b157eb2bf57eac8b34df4ca627f4aa67645555952734b2794de3d4c7c42ab934194ca655225faacb982d850c33fc3f995a5609c64a733f719,0xcac80aaec4a3792f9aaf96bf1ebf4ffa8eadd54894dbbbbba0aa124b6be6f94e4c6dd37d3486ed36e98c699934e322997c721bb4c19b74c8c76a318c636cce34,0x7ffffe7f3fffc9cccfe4a658a6bf5c504deb1416f8efffb5aed7f1dfafd6bf87f93fffeefeff7fa66afaaaaaffeafd55fbf7eb22fd567ffffd2814aa67645555,0x3f57b51627b0b616f616589e6bf559993139ffe67e6841a4ccce333326934cfff32634c8bf59931a647a7332b5c9a4d33269349a49faa87fe4c993fffe93fad,0x377868ddf77a3608908962429ce5393cbbe7bbe4f624b0194ca61a377dde8cf24f6046c81c0e231192484ea89a5152a851a88ec585844f350ec294e6aa3616ef,0x108440c33fc3f995a569319224cc648921204fff28e1c28cc9250aa42249f931188c92426b50a3d6b118ace2af654d8ae132858f8e326532ac8a1c81dde8cb111,0x19f828ff2539f828ff269b34d3ffccfff24f14028c98de69a539a69ffe67ff99ab344d27349b54dc5041067a6539da66769314e73cc1a4d26936d2379a7f24e1,0x132fdfa42910a4ab3566afd5fa42c8b34df4ca62af4aa5668895554ca556948bca6f1ea63dcd5726832c222a994caa44b2b7e7ee73f9fce38c828cd34a734c0a3,0x4d34a6539bf6efbbfece634e23556c2aacd59abf57ea996752ad45528ad52958a2085d8d614a66d95c6b0b7799cb8d836ca46458362ae36d76672dd765235f35,0x1314e698dba6fb26e98c636cd398c6dc8a65bc86ed3066dd322e6631a431b66d9a4b9954d77996c29aef9bf6efbbfed820ca42d8318a7394cd39aef9eef34e655,0xcd29ee6fde37f6731a71bd56c2aacd59abf57ea99675dadf7b5d8d614a66d95c6b0b7799cb899ca41b1571b6bb3396eb6146f5f3536eeeeeecd36b0c62b75da6,0x15056750541b1e6bb2df35f35bb2b96f9aaead72e33eca44fe6ae5bb5dad72dd765057cd4caa6bbccb614d77cdfb77ddff483290a634e69cd77cf779a7d9976a6,0x195ae4d2699da4c29cc9a4d26927cd6af9aad5d5aabaab7ce6ad5d5bf67559e6ceb67fabb3ae8c4eb5556cd5ab66fd5d5dfb394d0572a7f355f35555ab357eafd,0x15952bb4b8a0821769c54a73b2b8d616ef339719d9489c55c6daecce5baeca37af9a906590ab95ae64dbb2634cad9241a4cccccc98c6d931a64532cc996b7399,0x15b83ed7c07dac7773bdeefbdaefbdaca665b0b377996c29aef95b77ad920ca42ccccc9aef9bbcd257a8cb614d2b56cfdbbeeffb26348deab615556acafd5faa6,0x2a44112cda591e479421d2b93d225cae7809f89c3895f0b9090995ae43f13c13909e709dad7b90fbd879dee4279c256b90fc701e6f79def7b730daec06d7adfb,0x15af0ebfafebb8391ef7baee9df75b43a5ab5b7587bad7875975afaff75df23ed7bbdd77bdeebdace9a77dd6b2525259e79e4479ebd8a16c50f8091024444b252,0xdfd7f7bde5f7c88fff8ff6d3d369f7bfeffbcf7de5eb43af7301d6fcb7c3affaf27f5b91eeb43e47c8e1ff91eff5b7bad0f7b87fdeffc8f7bdef91d6ad6ac3af,0x37fad0e6ab7e7f37d7f7dcc3ff53153fffff93f93fe33ffc66affe769f5feb55b5ff5e5663fd3cd7e649cdf7c3ffbdf0ffef117bfef796fa6fbcb5f83f89fbfe,0x15afde5fe0e1cdf79787e0efebfbd7f117bdef7bfebfbcbe3111f7f1fb7bdeda7a5c3f7afebfbcb4993fffe58e96ffe4d6fc1f7d659297ff07f93fffff7a7f1d,0xafff2c541afcb043f7fe583861cb4d0cb2d5ab7e58e96fd6ad2c1960c32c583f07e0c390358541eda2c89eb82c1542444b06884801960cb061af9be5fe9be5be,0x6e9dd3950d0a96ad6967a587877ae1de1d63a3bf7b2a36bdbd7abbbd5bdbad6ad6ac3dd359d680ebba7f21645d3fadebd95174ee9aee9dd35ed642e06bdba6b,0x1b82efd306cc170223830ef5a1e1dee603ad2515f2d945be1e1dff87793fad95174d6879512a03fe543dfad23b45aa9687fc6c3bc3969afbd2d74f7f2a0b455d3,0x12df40968a04104172eaeaeaeb8106ecfe81b820dee0bab037bb81bae82e041b971a06e0ec1dec0ef60edbdbb7c6c1d83b739d66eb376f7b72eb975ceb3759b81,0xffeb2fb4bffc3fc9ffff73bff2fd5bffdefc157fff9ff267cc93ef225abfc915517ffb17ddf5a30affdc4b66d40820820aeaeb97575c082e5d05cbde894d170a,0x1f96ffeebfaefff87f93fffeefeffb7c3f3ffff47e4ff324ccdeff894ea7ff79fba2d2bd4fba57f2c4c993f96f969affffff93f4b7ffdfdbec87ff0415bf2df1d,0xbd3fb44afdcbcd7cb7d18ee61ffa99a9fffffc9fc9ff19ffe33d7ff38cfddf5aaeaffdd2b994bd4972bff5a7499ebfff96264c9fffff93996ffcfeffffef7bad,0x1fad5a4c9ffff2ef4b7ffffc9adffcb3d2feb1dffc3fc9ffff996ffcfddbfad2ed5f]) (by decide +kernel)) (f8 n36d8_1 (Y n36h 281 2048 [0x877ad128b5d3d7af5e9e35eedb7af7f172a7bb76dcf5d7bffffdbf72e342b022b0265535ee78ac95a0f5654f456712c827ae7abc64c7de4c15715896a510ad7,0x10de960cb6cf4b167a5c2aceabfa02ce8b2216702c1540b1644b0798442400c34c349768b45ad50b166714f4f1a78d7a78d5a537ab762db4b7ab1dd9e873c6bd,0x1f7b8f07ef7bdedfbcbe9a447f1e3fd207b7bdedfb77f788472f7bff2dd45965963a58b33aa2dff962c1de872c537a596ad5bf2ef4b7e5b296965a58b3d2ced96,0x132f453772d96f7bbefcbe9a7f1c71e3fd207adb11fdedfb77f1195a2f4df2fb89be3f83e073dc07e9be5bbf16d6423fbdee3c1fc1fbfedefc0fb737c23f8bc57,0x1daf7e72f61df3962388e23faebe3e9fc29f1618da9c23c43f644929764d6a9765c1fb2e0fd92f2a9b2319536abb3f7b3f726cc456f7b2bab65a252e0fe08f2bc,0x3f3a61fd6cd9ab77e4ef5ed623f83f1b0ff0c3ffa6f968e88febacc952c471dbfbd7f07f07eff81df81bf9fac2ec79cd7bdadde3a6b3a7e72f6f10b23d8adde,0x2d4ab83a674ce99d3e0c752e7a3214612847ded3bc47ba77996a317576ab4b11fcd869623f8e9ad0e74e68711fdc2ce9af8f2df87f11fc61e9664e9623f839d3,0x15df1d96478dd674ce9f074ce9f0be28955194a31f5c1d33a674ce9f1b4efda77ef8df1b4efda77b57abb5fabf175fc189ab991abdcc456f662aaed7288cd35ea,0x2e7884cad726c6709a4279c24b3d2d6f4e43e1c21e4c697309ccd54e12b5c875a7843e3266d14699c66628ccd4e373c41e9e2b707c57843b978e32ec76bde2e,0x4d4d2c190e0ae87c6410de860c861820ba9a2354ec68cc50267e9cbabae04176f6ebdc104f9d0298bef61e20ade821ef6b5cae5cc27c3386195e15ce218c99ba,0x40300000306e8768007687687687686c03105bd00d82d757415d25746828104cfd02baba5a281ba6082baba09a1a0410574104d152601edfdbc304279c1ec82b,0x49fb6f6de7bb79135048633b6321e3384390e439db60fdb7b69dbdb4eb6d8cf81cc76ad00a980007682e34016f6876803d9059aaa58487073018c803d0099c01,0x10090f00cff78300c03220f320c416f403625ffdff6109f0ce1b7bf87fe09e70f169afff6f13c3849fa7f07bdef781f13f03e0436f14c3db6def6dedbc4f6f61,0x11d0351413802a8183e87680076876876aa86c018aadea85c160b41cc06b496500007a4f006b4305d4007bc012b5c87073018c803d0091d034f4138011ba50573,0x43f066ae83f0618618e861aa999a90f52d019fef3d0c3d92f641e21ac3d86eb86192d7a20c30731dab402a60001dab7b4000309a012b5c87073018c803d009,0x437b3cfb12ec14f8ceb9ec2cea66aa79e43e70cff7839c39c3229e71b38d0e71b343f49e9c68613ce1261e961adec861e71a18790c39ba6186091ea0c30e468,0xcfb55ed67c675ceab39b67fb38c4f3cee9f73dd5679e733b53ae56f6790e7189e70e31386313ede97be9e4a73cf3cfe93d38668ea79c74b55060013807ef1a1a,0x191181f19089219fa89d0582f588c561f15e10ebc7190d61ac35c5cf399ea9d72b7b3c8c4f387189c6062799e679ea689e79e7180009c076e99b439e70679af67,0x413575e05e873436d15da41018795a317a1aeedb061e21e3b07ef5c35cae7084f8670c32b2173319224918c98c9124279c2485aee9c87c3843cc93278116b,0x4300c26fa6faf1bdb36f1b37b5ef976f1abbef14e6bdf4ddbdef6def5e358def977b66cdedf16ba7af5ef974e33bc6aebdf79efa6fa6fbdef781f03b6def1a2a,0x94e707a1ad0342d0c279c0279c032d94b56bd0c639081a060d2504ef67009e700d6ad0c3d9a03180cd0507c85ebd0730c400cdd39e20410b432f300f4300c030,0x6ab47966b697ef03e0fe0fdff03e07cfd61763ce6b2085bbc2335bdf397b7b6591ec56ef6d7bf397b7b65bdf5d78e201b4f3ec0f4277b3801a0277b3801a027,0xa3c71c068eb6de861c8187b0f61c81b6ba5f96f7c2335a1c467343bdf2c466bf2df87f23cb217e0e233fbd0feb66cd5be2db4b5bdf0738cc4661fe187ff4df2d,0x38adc1ed7b0dcbd832c14b7a1dd7c191e374db856e8db86d28db9c23b9c230d0d3847888ec886decc8ef68ef7bdef708dee5e1a2311bcdcdcbc9249b9b376866,0x123ef5642defc3c0dfbd0feb4776b761dd35ed6f430fc6c3fc30feb6e1ad7a1dd66d69770c3dc30ff0c3f87b0eee6b6c2ec2d735ef6b70781ab7a1dcbdbee591f,0xeee98df736d57e2ebf83655722f7deeef48e53d6d55c40d81b035ef0f4821ebddeee9dcafd3dbb6ca5bd5a6de96f56c0d5a1e06b980ef43f0b81abe03adf87f,0x10cdcd07c8760c57601cd6410b707471ade8772f6fb9ac8fe2b707b5ec372f60cb0d2de8775c0d81bc40d81bc104b6883675c40d6381a471bba7bba7be37c6c8,0x3e34f5463ccaec2db0b047180729cd07a1d68e35870f87c8fac85fc3a38fef43f84d9a0196ea5ade861f90a38c3fc30fe134300cb152d6f430fb34061fe187f,0x70e1c38e3e373c71c2e788389bea057e3857e38dcde55f173073f186338f8e719c7c779b9bda37f4e60e73819cfe309ffe49ad3c24f19c4df199bc72478f8cc7,0x6f7bdef7bdef7bdef7bb9def7bdef7bdef7bdef7c6f7bdef7bdef7bdee46e77bf9dec5efb5f6bdee0df6bbaf7bafbbaf10e37bed722f7f3bbafbbeeeebdef773,0xce263ba5ce6706b171f589bca387589c0a31c279c27ff92787093931a77898f329628c74d1463820820af5ebd7af5e0820af04173c7c78820820af5ebd7af5f7,0x24f7b273bdc84f384fff24f8e09cdef8de77bdedcc37360373b4ee419dcb89ee7827b9c773bdeefbdb9e1c3871c4e1539e38e173c47719c63aec70bb1c402671,0x30d945fb7915dd1d4a1d9d4a0104105d285eebdddbdb8145e500aa1efffc7dd79f324915ee90aa517fcfe7809f89c389ff1f90909999927c4f04e4279c27ff9,0xef7bdef773eb40df8e2f7b9f4abdef7b8283e957776fedfbd84f384fff24f7c13def69eeb73b213dd6f7bbed7af057afda3a34082bd78375f7bfab4361b75f0d,0x13b9413ffc935a6d1993c64ecd1a34d19d554e32762b7e3daafa5234792b73bcd41eea31cc7e38e385ff476681078e1ce5123a76b47628104105dc70edec1df1b,0x4b7d1f0a347347dd99c0a76cf7d6dce7e88fd1faa78f4776ab515a83473473a34bb69e451f9a757528b9bdab9fea3f1479aafdbfb79eea31dcc1d3d4ea6ea7,0xf45ef7bdfa2fdbe4d9b7e3307b043477c238a7bada7badcdef7b92fb34734734734760144ca8efd3aca3bd468e68ee34300a04cc51e9a05c68e68ee6d4132a,0x6f7bdc902568cae65537ae0f8fbaf3d3fd27eabe325c8af7e38e385e3454e8f553aea041041771c3980d3aaa041e38dec1df1bdef7bdeee7f681bf1c5dd77028,0x242c1dcee56b90e0ae874f9520c220332020af5e0afe19954a3d74ebe8104105cbd7b98153aba0415ebef706ebefb76dc36fb9ffab83706fb45d7ed128bca2f7,0x95da3d94ec28cfd02bababae5d702ba4da9ddd0208267e810575776edb81057574179d474e8e9503706e0dc10415d0417a35d00d96890131b4da6503520ed7b,0x76edd99d7a7170a3e3568f68e752afd174035d07aeaf6db6a613168f68fd1d01344967541d01daadcd910f556c360aa01962c1a3cdfd19a212049676ceae8a,0x502514ddcb6abbf6f7e3f7b3f726f5b7bddf7b26b4da8373409eca05b751edab4775a3bad1ed1ed1ed1d81d38d0c0e89ad1dfa759477a8d053bbab47b47d9d0a,0x1def7bdedbdef7bdef7bdef7bdeefbdcdf2fb8fa7f0a7f1e3f8e0f8b0f7540e7a708f10f2525231140efdb2df8b83f64794285757a544a0978afe2e0fe08f2bc,0x82083b077c71c71c71c6f7bdef8e38e38e182d137a3e347c2b7bdec1041078e38e38e2f7bbd3abdf77def7bdec1bdef7bf1c71c71c5ef740b57bef7bdeb6f7b,0xe8c56d1971a15902d68c1d1828da01468f68d1bba346e15b47d1a3159e1d68de5d68c1d183a3da347b468d6cd1f7a3ed589f4ad1f463a351a102568f7bdec1,0x1da014028da01403b40285dda3a0ab5155a4035d0f26810531d0083b4028e7414746d0c22ba09cd743c8a3f3409a2a4c3d1ae80768051ce828e8da2f7be8c56,0x2836af7b837bdc1bdeee75eebeee7208abdee832af7bb9d7bdeee739dfcef62fbbed7bdc1bed773af75f773b1bed722f7bb9dbbeeee739ce6df40a00a0414028,0x6eebb9ce73aeebb9cee836ae0dc1bbaebdc82aae82eaeebddc082082bd7b97af7020b9782e7327b48269cc104105cbd7af5eebbaeebbaee739cebbaeee19def7,0x24e4c69def7b73d86d3b957b53b9713dcf04f738ee77bddf7b9bef72e60a741db7b9bb6dfd1ae4e82edb7aeb9cc9f520ea73053a9d05db6fdb7edbf6deebbaee,0x7f24c1784804b83613802a87816f8f05e780497220f320d84c11a00d94fe7f3c04fc4e1c4ff8fc8484cccc9b89e0d213ce13ffc93dec9c98d213ce13ffc93e38,0xdf1bc97d8a4b1bcffe138c0c4c80c4ccfff3384e120121381ea000279c27009e70d8486c26a60b4374060002c00182e17002c0bd7960005f0f5100175000013f,0x24e7ff99fcee667ff9fcad92d3b4cced73b990f24e6677379bcaf5ebd784f384fff24d7af26463890bd7defb76dd2f2f33379be8f4665537aef7c7dd79e9d288,0xcad721e49cccc80c93f9fe1ff93264fff264fff9fcfc9efff74bcfcccfe6eb557e0fffb2958945fdfe7cb5f8ff933fff92e45ffcfe7f3324c9cfff33f9999999,0x7e13ce0138c0c0484cc80c04f3804e07a80009e709c1cc0036b3b099a0583e80c0006c2eaa1f9fccc93273ffccfe4b4cccccc939ffe60ec99ffe648349691d99,0x21241fa90279ff3f936ce313ce4c62718189e6799e79c6373ee79ece774bc9c00270bd54554441a9e7d94d829f73cceab3fa736f8f9c60f9e792e453ccfe7f3f,0x1ffee5a78875ffed73617fdfe61ed4ff5b0bfffd6bf87f93ffffdbf0557f33f9fcffe13ce0138c0c0004e212058060279c21100279c22350002a8060581101800,0x604dfe6e6231193264c99c4f12778c93c09f931188c924920484cccca324e75b7bde3b9dc9333fffe4249ffe4c9ce4fecb2bff9fe3f9fffe4f7ffbbe3bffa10a,0x84f384fff24dce272e319d213ce13ffc935a7849c98d2eb3b37398632406e769c653b3b4b8d8ce133a5ce971b73b33a6e6da48cd79fcfe7809f89c389ff1f986,0x57dee633dbafb9057d96ef24a2f28bdee5a34315a3232a9bd77be3eebcf7117c64b915f62d193aa2fa3fcfe7084f8670c33fc3f973090c667194ecc9b19c269,0x1bdef7bdefc71c717bdef7def7bdb9ef7bb1bdef6def6afab7bdbb7bdf1bdeddbdec8def7bdeddbdeefbded7af5ebf86655e8842d443d21ef0bd7f04215a7a42f,0x76edef7c6f7bc77bd91bdef7bdbb7bddf7bdb71a7a85e9ef1c71c71c71c71c71c104fe88429443d21ef1c71c71c6f7bda13adecb956f7bdef8def7bd91bdef77,0x1041e38e38e38e38e38e3861d450290dd21aa041041e38e38e38def7bd83bdef7be37bdef7bdeef7bdc1bdef7bf1c71c5ef7bdf7bdef6e7bdeec6f7b76f7b077b,0x19dceb7cee5dbdcf1bdcba77244ee77bddf7b9bef726d936cccb19b67822658e4db3333332410b1ddaf72b5c93722648349b65d332b5c87963999256b0649041,0x1d86f7bbef617dec0db26d9e3836f06de389e38e24db26d99999e389e389d9b4dbb9d6fdef73bdef7246f7b9b9b4db79bde78e38e26f79def7b7336ee6c1b772e,0x21c71c071c16e0b700000580b071c071c0058def61b2c5b7bdef6046f7b00bdc2e58b5f8e38e02f70def7bbedc1b0b01b0d8b6c160516d83b7b0e37b0706c080,0x2791e5b422bc22b9116c89c45722711000162c0058382002c3196000043b400058082211b9b055902e401d0a4394e0005500c0b0220c6012048942a4002c5838,0x19154ae57edfdbcc731c279c27ff92663f968272634de6ee31caea4aaee9231cc7cd418e79e79f17d0f9088bb7911292978bc4791e509ce22bec8889494bc5e2,0x7c4791f17d0f852e5b227138888a15c889494bc5e23c8f2b91388b644e22bc22bc22b928d04536f9b7ce39b7c54434b26df36f93d38e71f8f9b7cdbcf55dbb6e,0x25e2f11e479426ad057222f322d8895bc8b6228a1c9e0d5190f45514649110d2c0e2337238a1409a249791d0af23a12c581c0e231192496764879e79e4a4a5e2,0xfbc79e79f2223a59e87c52228444a5e2f11e4796d08ae3384513415c88bcd489e3352]) (by decide +kernel))) (A (f8 n36d8_2 (Y n36h 281 2048 [0x7eafd505badd5546f555ebc15ec3e9125020af5e0dd7dd90b21947b95ee40aa1efffc7dd79f324915ef04ea51e0cd4a3820820b97af75eeededd79474ff57947,0x155064200482282e8ae8081cc0021d500054c1686e86ea0001c1b07006c0512e801c046005fbf5542687d2552055522f7d7c7829ebb4597955050555555a9aad5,0xf88b6f111e4793168845b422ba9178f284444445725252f1788f23ca159916c8b644e22b37116f64451a441ba87c6960002c1ba8055b807bfff1e1ba83e649,0x427ff9fb870fd9c7194474abe3555facafd5fab8df1c56f2a7469512562b8ac6bab18aacacafdc570fd5bce2b10e38cae2b8afc678a9e79e7c5f43e12929189a,0x30874ae4448a28a316043655f936f488c3e621c4649264972852490d06f81c0e231190c6a491d3724faace105c2a1867f87f2b5a3109c6514d4cfdc670939055,0xfcb7c77ffdacb6bfedf2fad7f0ff27fffc75dffef7ffdfe4a4a5e3cf3c88f3cf8bb1422d8a7a1f2e440911178a11129290245b111045b1103e2259b4b223c8f2,0x6459325146643e7f264c93199e9264cc93324942926d24342d019256b81e23241d8a02a49f550ffc993267fcf27f2df9327fff93f7bdff6c5f2bffab47ff7bad,0x19ffbfec7695b796456df3515b7cc5b7c9dbdf5b7ffc5a6cd2d324fbfff22f8d5b7a326c9b3693693d3d1188c06033768539b01da6de9eda23b45b7a3369b4236,0x3b4e2ab06a76571b15c2672def2e36d76672dd765217cd417efd550301955555446aaafd654142e0ab795505055555532994ca65053299555548555d3526228a,0x12bc715e6c4ebecb7b716f65f559c20b85430cff0fe5cc157199c651654c9b19c26905509ffe7eafbfd931a446aaf8d557eb2bf57eadccb795baddcd71521765,0xa82a8b5cdf2f97fd3d7a9ebfc7af5e7c588d6a073d17a2be1fb55bfafbf1fc6cfdc9725252f1788f23caf08285bdecaf75b0575f32dbc5828afed89c7af2b9ee,0xaec561762dbdb16ded89c7ec48507b8af362226c4edb65bd9c446c5164c9451990f94664927a4c992765cd96516b93690e9543436cbc92b5c0f11936926d20ec,0xb91cd6cb68ea9c4410537cbe428fa7a1429fb78f428d8f8b264cf4428942887bdea557c6fb6dbc7be350a0f99249494b6f6c5e23c8f2da6c508e9d028da88173,0x421a4a081953d15bc15be1e0aa1e2c5bc7ab7ab79e1201585b04a5e2f11e4791108284752891c55d762b0be65b78b0d12c3af6c4e3d5bc95bcf715e79911362,0x327814243c1514588549223da5810204804484428b24bc8b16070388c4649259d8a12a48dca83c8fa97cade07ab7a9eadfe3d5bcb1ec42a142a588f2a04d23ba,0x329d99278ce127213ce13ffc937389cb9d77484f384fff24eebc9cdef8de5d7bb9cc319b018ced38ca76769713c6709374b9d2e76e77774defb4918ee4a15450,0xdcc731cc749d4e6063cea72a731c27ff926b4d0b413c64c7346aa318f38c98ee31dcac6949d18ee9718e63b46663fe7f38427c338619fe1fcb12a090c6671,0x1be325c89d517be146144e3c286274516924d416a4915851850c34313a0671ce305d851850e33a5168c79c663e146dc63bae93eb6e7e5491e9125415a947ba4ca,0x21962c1a3cde45a1109024e8ceceaf5e0af82d0562926d418a04104172f5ee629505681057afbdc1bafbeddb74a3de51ef7b95ee465537ae0f8fbaf3d215241a,0x1e42550e2a871541547212a862b4c34315a28f4926a0b5248ae43c84aa0aa2e872b6edbacebacef21b3a5508e2ae936af2ced9d891282ceba3889675c0e0550,0xa9e0f8f5e09f1624ea81cf45e8af879292918aa06feb95fc4bcfb91e50a1292978bc4791e50a39c5755779d7f1ee71f791dfa77bdf7bd947a33bc841e420f21,0x15ebf8ddf77ddf77df1be377dddcef7bdef7bdefc5efc5ef7bdf7bdeeee77f3bd8bbafb5ef706fb5ddc5eebeeee31bed722f7bbafbdef6ebef7b9be5f2ffa7af,0x37272634dc27bce13ffc93bdc9de4d734def7bb9dc369bc833b4b89de579374e37975f73bbba6f7b820820af5fc2f5fc020f0bc1e1cca4d251a73041041e17af,0x578005c027ff9441784c93380005e5c2e952820000054c1686e82f000706c1c12e1315a823824c1f9fcaf09d7ce00cfd7fe424266664cbe579a4279c27ff9277,0x3264992492493276922d73264ed249932228a28c9e04fc988c462cc6073d1187c9792f792f27813f26231193685b492f2f161a073d1187ed2114bcbc80bd7960,0xc93cbc97924085215e0df24f3592f3c93cf49e1e452793c927f24ffe12004e8a324920409024924924739279acb84810204092040924c9928a3324cfe64924c9,0x36172ff97f553fd6c2ffff5afe1fe4feaa3bf5135fedfc9fc93ff848013a28c9262102040902049249240ea922c0810204092040924ff92439d1911467451924,0x1f1f7b9f722b9292978bc4791fb6c4572b8df165ef2e1833d2e8af87edb6d25e5f6da4cffff90927ffa24e727f9327fff93bffe15a27e5c39d7ff580b5f9e6b9,0x661a04fc988c464c993264c9db6813ce13ffca2bee8de42264993264c993276db69b6d2632b72a4cdf2f97fd3d7a9e0f8f5e09e4a4a5e2f12f3d791f755bfaf7,0x1b877b868dee8cf24ee72797bc0e071188ed36845e497bde5dce79cf625e7da5e7066d3ba5e75f1d3edb4da11917978e9b9f71d3edb4fcfe7084f8670c33fc3f,0x1993c09f931188ed211c90ead448b4e7319225e7698c8df36974c670c74edb474dcee3a769b4239786d9e70d78c4ebe74410d15e0a32793c9e4f17cebe4f79e7,0x18448e978e739cf3bd897bed2e183360dd2e8af8e4769b844bc74ddf71ce73a7e7f38427c338619fe1fcb9c998ccc646f93319c324279c27ff9470e14646f931,0x43066c1ba5d15f1c8ed1d08978e9bdee3afbdc0430435ebd15ebd1043457828cf1c4b350381c5e8af88ddd7706eb868b9c8de474bdfc72fb40e6c1cba2be2336,0xf9cd779ee6efcdd36fe73410c10d7af457af4410d15e0a33c712dd40e0717a2be23bbeee1df61a3c6d1dc97979781c0e23119b42249bdee5dce79dec4bdf697,0x1bdef736dee6df3f39b37ce6f9cd9be737ce6cd9b79b79b79a6d9b7bde6df59cfce6f9cdb1e73769bb4df39be73769aef3f39abfcdd3518d63e66dda69191e66d,0x7cef62f7bed7ddc1bed773af75f773b1bed722f7bb9dbbeeee739ce9b366cd5ebe6af9abfce6f9aff39a6d9b34db34da6d9abd79b57af36de6cdbcdbf9f9f9cd,0x57b8105cbc17318a295497692e5020820b97af5ebdd775dd775dce739d775dcfceaf7bc2eabdee0def706f7bb9d7bafbb9c896af7ba60abdeee75ef7bb9ce77,0xb80680d73ab02e01abae633452e930d25ea05d59d581700d01a03406baeebbaeebb9ce73aeebb9fed5e16d5c1b83775d7b917d5d2fd5dd7bb81041057af72f,0xcbc8336974bcaf8e9db69b4d622f2f1d373b8e9db69264c9451992651992493264c93365c21716b9089019264ed245ae64c9da4844924c95add581756040680d,0x31c1b4da112f1d361b8e0db686d936caf5e8af36a20ca2bc1993264c98be57c9b9b4db79bde51bdd199261b65e5c3064c4623b4da117925ef797739e73625e76,0x648b160408102492040901541782af5004345796462c081022f05f00154032c58346f7442409e6b622c0e071188cda1124bcbf9cf35b12ebb4b80336074b82f,0x1dbce28213e0849c7ec44420b18e2ddf64e7170cd6c128e978877c50427c1091e5e38b468a38ae4e739c514240050900151464913152c08102409b48448b2456f,0x1252f1788f23f62858c23e5475a96951246adb629be5f410fd3e0854f4ef8f8211d3e2c4c95039e90428c10c3eeaaef3afe3dce3ef23bccac2ecaebb1277c9d2,0x123f1e464678df16265a3434b418df3d08d123879954de2e7499abc791919f8c98f9958520aebb1165af0de5b79c446791938fd8b6841631c5b1bf64e1bcac2d8,0xc20b18e2d837d96b384773f8a22414b28a8a10d28e908f7f08e4238edfce291a0f41a4e3d15512eea8b528929d4717e9fe983711c9c0b9ce23797c4663c8d4f,0x82b5e881db629be5f20dfa7a0d53c47f1e83574f8b133d40e7a20d4506c3eeaaef3afe3dce3ef23bccac2d82735d88e988e62ebdb2dafe7120d3d06938fd888,0x27c59db039e8468bd87f6aaf6f9ebdf1e719919f8c98f99585b04e6bb13df105b79c4467bd271fb16d082c638b6f764e7a4a4a555bcf4bc4791fb142c611f3a,0x64c99317caf9213ce13ffca2e7232e91d2e72f3625e769794ecda5d2f2be3a5ce8e9b9dc74c9e04fc988c47692f24bc76e6d2f2f26f97c47f4f2353def8f235d,0x15f0fdaadfd7df8fe367ee4bf995d6c15d762bf962516de715cf5e4e3dc5b420af1c5bdec9d725252f1788f23f6285785bdecafbd97e7f2bc275f382f9faffcc9,0x70e109e709ffe49ad3209918e246245efb76dd792e65537b17be3f1c27def7bde4999bcdc561589edd63723c4af37cbe5ff4f5ea7aff1ebd79f1663039e8bd1,0xc09e7fcfe4db38c4f393189c6062799e679e7187c353ee79dd3ba792ef9ea79dc5360a774f33aacfe9cdbe3e7183e79e40009c2fb19ec664f6aa7bf8e729f0e1,0x324e5f6d118e3bdcc9e04fc988c46492492637c64ccfe7f3ff84f3804e3030001388481601809e7009087dd4000aa01816044060002409e702023dca07af5e30,0x676971b19c2674ef72e36e7667484f384fff24eebc9cdcc6bcdf7bbed373119af3f9fce109f0ce1867f87f30d0211f844c4623264c993264b9d0242666651,0x66244444d045c8b90acb62856227540ad723158aff9fce109f0ce1867f87f2e61218cce329bea64d8ce13484f384fff24f8d93dc9b669730c648074ed38cac5a,0x28831804812010401d7ab3b103d0206a5bd41018d8d8d8c82b344272a1d7a40eb98c87109c69e90c645ee633d7ac6c77713882bc8655379ebdf1ec6c67eef7bc,0x6c6f7bdef7bdef7bdef7bdef7bf3f3bdfcef7f3e38e38bdef776f7bdeefbdef7bbec000b16002c0e2002c319600004ed400058080747110855936000aa018160,0x3bbc71bb731af7decdb35f7bdef653f3b1e7c71c71c71c71c71c7037d8b09debccd350dfe7c71c71c71bdd8def6edef65feb7bdedbdef8def6edef646f7bc77b,0x1e374dc76eef1c6e98c631bb4dda6e377836eecd60db338db3180aedd9b6edd9b8ddd99dbbb338db3626358def66eddefb7777bdddecc6c77bdecd7b9bb6f7ed,0xcddf8e988fbf6fcedfb7ee37bf3b7bf101efd887b9b377e11f7bdef7edef7be37b0c3def7bf4df4d1df7bd7f7b8f71e0fc1bbdbf6fd7f7b7bf5f66eded3706dd,0x21bddef7bd87bdef7bd861e3bdef61dc3ed0c30c30f80f80c30c3b87b0f61dc30f61ee6fa6fb8e26f1378e3dc71c7839a1a79af061f83e38e03e37eb1377e73,0xced3678def8918ba6fbddfb43ed0f8ede38e3b780f8e380c3ed0fb430c30c3e38e03e361d8edd86e7dbb0e06bdd87b0ddb0f61f1bd86edec3707b0f10fb77bed,0x1c3f963541218cce329f2a649e33849cb9863360319da71958d53b4b89e33849ba77b909e709ffe49f1b27b9c77b9dcbb1dedd213ce13ffc93baf2738def8e37,0xef7bdb7bdf1bdeddbdeddbdef1defc7bdef7b2fd5bdef7be37bdef7bdef1def7bbdef7daf7db8e38e36db623bdefbdef7b76efbdef7bfcfe7084f8670c33f,0x61458a16a073d1187911126e4dee4dde40d18516dd4290af259c2926e375adbc7b71c71c71c71c71c71c31bac7c78ed8a80adb8e38e38e37bb1bdedcf7bd983a,0x28a28a2b11927810c657e450d5322311dc29b]) (by decide +kernel)) (A (f8 n36d8_3 (Y n36h 281 2048 [0xcff0fe6633e393264cc670c97398cd898ced31958f536974c670c74ef70279c27ff9478da3b99b93b974dc74c9e04fc988c4769b4c48e474db69678d9cbc9b97,0x9119e464e3f65b420b19755779d7f1ee71f791dbbb8b64e73f9a2f1af8ca1152ec49df274b6f3888cf23271fb16d08cb18e7138bf4ef664e77e7f38427c33861,0xef7b0f7b0d1ded1dee4c77bdee5e5e070388c465e2dca91d37372f26f72fb9be5f11fd3c8d4f4ef8f231d3e2cc6073d08d12387f99585b04e6bb1277c9d2dbce,0x3c11e578b768a6ee43a5e2bfb65bdeefb6ed41a89a0f8e11e384780d1e3846633181c0e708f111dcb1bdc73dee186a30b5b0f735b6d87b9c23b8e4771d37319b,0x131d27571f4fe14f8b14554e11e21fb229aeca2a52ecb83f65c1fb27b364a1aa4df2f8fe3dc70787278e9ec47f6d5767ef67ee4def7bf6f7e2bacaba252e0f,0xbd3951544f3519a8272634ee48e3d1c6a38b5b52d458ca85adbb6e3dd4d19c2434b86a57544d426a328f28d577d4afa5c14a5737f575c74b7e8ae6398e639eea,0x48b6456644444222385b2d9159938ae4a4a5e2f11e479115e1422224095a32b9651e51e51e51c551b4b328f28e4f199a5215e3f28f28cf5509e70931f5f31b5f,0x48a1f09497644e22d910244464a96440f888f23ca14d96c8812715d4874888bc479422222b91e79e79292978bc4791f17d0f85094948c8d7889ef888f23f644e,0x659d91645da81a28a321e8a3364927a2321b61b70885cdac945d490c9d2e2decc88c0f249b91d018d4446d50a15e481a324969524920ec25252f1e79e4479e7c,0x3373119bce669dba9b8a2287278354643d1545192451b4b0388cdc2224dc2519524b0b20deb2194a0e47a1c88c461124f1c9b91d3a332bc8b92a145903464924,0x19c43199c64a7326c6709a759cf10c648c4369da71929ced2e363384ce9c71909e7092e95ff94e49e1c24e4c69dcb8db33a5fa504e539c27ff99ab4e693931a76,0x4319da773adf3b4b89e33849ba5ce909e709ffe49b9c4e5cec5d3b973b78ba4279c27ff926b4f0939c719da6f891e379759d9bbf3f9c213e19c30cff0fe5cf10,0x21e2eb5ffede26bee4e430e77e76dbd9def4fe0f7bdef5fc4fdb07eda76f5fc47b6f7afebfe7f38427c338619fe1fcb1ca090c66719d6f99278ce1272e618cd8,0x32e9b8e993c09f931188ed20326d3680cbc80c07feffb084f8670dbdfc3ff31da090c67db4ed3e0f19c21cb986deb01b7b6f6dedbdb79c4f6f6126ef5f6909e7,0x38b98481338caaced25e3c6713f14b7ebf3f95d09d7670067ebbf993260320c98bb2bb25ce79cd880ced2f20cda5d0195d8e9db6813ce13ffca2baba8cc93b,0xe2615ae6926719534e257231f9a5c14e7870e173093819cf027ff926b4f0938aa7a966384d8acfc66a6993d8ab5af1f8e13efe3c55508d18ea5a8c7c4e1d2b3a,0xe338b9a95a4675e352d496ab18c7528bab3ab9efa49f46dddddd7308620d027ff936e9899068a42c3769a69b74df4c693c6edf1e6dd3fc6632aa14a318c7c4c6,0x134cc9a7133b66911ad18c96eb134bc339e1c384279c24d7d7cd757de9ca94a2787093c715414e78e384d26973c7f518ab8ac78c70f0e31f1c71009999dcecc7,0x83ffec52b2e8be0fe7cb5f8ff933d550d57fe63fc76ff92667f2f4d54ae5f36eeeee818c126cebe6fbd3931b74c4e18834376ee98c690337699136e98e2518c6,0xfe7e4d6fc77ffdae76bf8efe477ff5acea5ffe1fe4ffffcccfe5e9fddbfad52f538fff9c7f8cb5fbab4af9f0a9c7f9fe1ffad264fff264ff1550d2cfcfe7e4e4,0x666a64e7ff99fccaa3aa9cccccccc937b539da66715ce3321e49c94e667ff99fcce3571535336cfff3f99ed937d4ad6a7f3fc3ff5a4c9ffe4c9ffff5454b7ff9,0x10dd05503180279c00c600b3aaea800c6093c053284f1c0fcfe664c4e7ff99fc920d26666664d214e6656b90f24e4a7333ffcc8eab9a9927ff9934064fe7f3f9,0x1440cc0cd19e49e73834a56a7737390381c4623e3914fd492fe3979e1faa3bb4b86a247a99fcfe7f3f903180279c3777401cc262b26030180c072e80240c3b411,0x198c9877aa248a0e40c0cd18067110330d10330334489622a4ab04492793c0339c0ce4e378df38666aa759146d9d1ed44fda8189ec589df1d490fe832ed4a5e83,0x524d7e49c210881867f87f2e78c2263244c64898c913193954462138cbd994719c24e71c642409ffe51c3851c648844c6671c651dd484493f262311c6110898c,0x133758ad0a54758e10b1f10b1f0e287688213b53d2ef4a8a9ee1d8dd8dc389c2a54158a3ca47b442a4a213153d2c74a869ee1d8dd8dc38f8d4f5628868efd28da,0xb9d213ce13ffc937389cb9d8ba772e76f17484f384fff24d69e1278ce2a96b19da6f891e379759d9b9e9043dd8d63236348c3b1af70ec6ec6e139947228e4d3d,0x1bba7cc27886709ffe49dd793c66f71bf1bced37b918de6f7bdff3f9c213e19c30cff0fe4319b0123b3323b24f19c24e5cc37360319da7194eced2e278ce126e9,0x1fcfe7084f8670c33fc3f91bc319b018cf9ce3237cf9caf278ce126be5cc369b018ced38c8df3b4b89e33849ba7cfce4279c27ff926bee4ef237e37be33b9763b,0x94fcec79c4377af886c2f887cd7c42bbe637e3631f3c46ff35f10e310e15f7b1786f5e65e2afe775f75f71bef8f9f9f9c4362fe7707cd7dd7df1b8df7bdef7,0x19c30cff0fe6633624c993319c325ce79cd898ced319593536974c670c74edb409e709ffe51c3851992772e9b8e993c09f931188ed211c9b4da11cbc8786a24aa,0x1baf278cdd53d633b4dee478de6fbdde4ff92439d19114674519b14b052c2c92784493cd64ed44f24f3d2787913e4a922054f24f2481088a143f753f3f9c213e1,0x2b759ff3f9c213e19c30cff0fe4319b01333324f19c24e5cc1d360319da71959553b4b89e33849ba77b909e709ffe49f1b27b9c77b9dcbb1dedd213ce13ffc93,0xcf6aaaaed9da6f891e3799c678a947d4e39e770553fe7ea9aa79189e7263138c0c4fb59daceab38c113cf3aacf36736cff67189d5400270dcfb9f7b9ef3cf755,0x1c4267197a7324f19c24e5cf10da75ac6218ced38cbd39da5c4f19c24dd38e3213ce13ffc93c3849e33daaaebb6772ec778ba5fb504eaa6a709ffe49ad3c24f1,0x7f53a9cf53fff15cd85ffeb617eb5fc991ffbd9feb617fffad7f0ff27f5aea7ffd4ffdbf1d5795fa9fff53a9ceaaa0afff3f9c213e19c30cff0fe710c6556558,0x122468a36d1ece44da75f18e7222f9f6da1a79cc1bdb868afba3b9dd371d3de7225e26ba9e4f0d0381c4623b4da112f369b4225e43f9575c552f33fffe426a7f,0x19cc1b874345ce4773ba6e3a79dd23a793c340e071188f8e6d08979e39089259c71a79ccc669d8e7331868b1aea2e72c188989b68f67226d3ba31ce4474e44b06,0xcdc77ff27e4d869e9e88c4769b4225e4da4bc979734f3998cd3b1ce6630d1631d45ce5836e626da3d9c89b4ee8c73911d3cb062218764f07678c73912773a1a7,0x188c4516d4da112f249259c77fdff31991639a663f7d8ffef3963e4473fed1ef889b79d18fe4477c89f919abf1efc89e8c7f227f6da1a6cd37bfff22bee8efee,0x4c8b1ee998c3fb1fd173963e4473fed206bd23fb9b11f7463f911df227e467afc7a47c8847e31fc89f73a19d6660fff0d17391dfdd371dffba477e0df0d3f03,0xfc88e7fda3df9136fba31fc88efb9cfc73fc7bf227e31fc89f737381366807ff868b1b1a3bfba6e3bff93f26c09f81c46228baa6d089792490f1d4e43f0fe663,0x5122391221a469a347a191038c689111dee1856d9837bb0d1e368ef6e9b8e237b9b844bc340e071188ed1d089793692f26e5fe1fc18c11639a0c61fd8fe8ed31,0x16302206f702ceec032c583478da3b074dc706c26e04bc081c0e2311465536844bc9792f26e5cc1f6998cc8b1ee998c3458d75173960c447336d1e8644d837463,0x5d70d17391dddd371cebba473a5e1a070388c46f369b979792f24bdef1c01f6831822c7ba0c61a2c659174c4088e61b47a044d81d18c088e073811cc23d02204,0xa6ca09e702070388c455be6d08979719c84490f2d4497460fb4cbcc8afdd32f0d15ebd1bcb06bc7336d1e8779b06e8bd1bc7230d0d0381c5e8af88b9d0ceb983,0x4037bda0c608b1ee831868b1964769890044237320368f4089b03a318111c0e70808a769cc808f4088118c0881e7e703c7e300cb160d163634760e9b8e00224,0x32c1888e66da3d0c89b06e8c68911c8910d23551a3d0c881c6344888b9d0ceb98375c345ce477774dc73aee91ce978681c0e2311da6e112f26d25e4b3bd9c73d,0x30fda6c441631cd55cfc5e695a578f23233f684a9c5b27270ac64c7cc949cd4bc5e23c8fdb62d8a16308ff51e6a5c7449328c1f6998cc8b1ee998c3458d75173,0x1457dd1d83a6e3802408b16070388c4769b4225e4da4bc97979be5f11fd3c8d4f23f1e46467f9979ad82735d88d657965d16de71119e464e3e2cc6073d08d123,0x5762844094f43e14b91037221d2222f111114204815418c158d418c3458cb23e73152239aed1e8113607463022381ce2c7308f4088118c0881b6d0154032c583,0xecb5ec1d7af0ef632d4bcc5ebd5ebf6dbdef5fd7ddf6ed8ebd715cafffff6fdd02d68efa3b9292978f3cf223cf3c9497622d88882204888d6d2c881f111e47c,0x25b111044464456148a21522f1788f23c828444652453f4b3d0f852e442b5c8b6332222522222847fe88caa6bbd5ebd79f73d7af5a537ab476e5b5df6b21dbbd,0xaab84a59be57abefa7a9ff57efd214b6abb5256d4aaaaaab3566afd5fa42c58a9e971559b37efd5ba99556fb5571292aaaaceba3525f117bde3c88f3cf3cff32,0x10e4926e6fde532f97df4f53feafdfbe6a5616a42c95bd2af9af96c2f9556ba9afd50e42c58aaa97b5ea86ab366fdfabdbdaabda85e954749497de5555faa00a5,0xef7bbef8323c6e9b70a66dc8e946dce11dce11307da64780f8e1181bb7a1c3434e11e223b1d903819b7b323bda3bdec3dec3def708dee5e1a2311bcdcdcbc81c,0x13615bdef7adb6f7bdf1bdeddb73c55d563fa8c55cd63c71c71c70edef7bde3bdef7b73def7bdef7bdef7bdef7bc777bdef7bdefc71c717def7bddf77bdefb,0x63d0220463022039d01d6601962c1a2e723b074dc7003a47041be040e071188a34a9b4225e4924b38e73fd4487a73e38e38e38e38e38e38deddbdedcf7bd9b1a,0x19114518b16ee42c14536501921b5a5c583e91187c922324dc8e9f925e4903850a007da0c608b1ee831868b196477310223986d1e8113607463022381ce04730,0x7b6f51ba9cb0beddae2bbaa9f6d4d56a75336f4bed594ea7da1f6b4768723b676c5575dbda1877a8edededed76fb7ffff6fc765e76861af6a830ae54340d1451,0x1b0bb2735d91b8a7bbf6cb5b6dfb65c1fb271f161a073d3847887ec8865537b7bf1fbd9fbdef726c9494bc5e23c8fddc8a142d96c30cc630660fb51bd423db7a8,0x10ebbf5d27f5b366addcd72f6b74d9a5ee96bf39a1d7dc3fca68bffcd6cdf39ab769b7582bf39b36eb5f9cd0f79a1ff79bf9b79b73797dc18fe14fe3c7f1c1fb2,0xcd36d3758debf3995ae43acd1343c98d334f454dc50e6bf35b617b2d5f9adb0b5be7e6b5d5a1d76687f30ee5aeadc1fcc3ad7561d6fe6ff6fe2b217e7ffad7f,0x5738e2b51998394e698a72e5a8cd6e929cad466b97a697a69da71590bc66715af19328ce54666934d9a6dcb97b5ba64be52d65390f8a14661e4c697eb469a53,0x107ff3534b583f0ebbf5d27f5a3bb5bbdb97b5b81ded7b5821f8d87f8eefeb6e0ad07605cb056eac0dee08375ac1bdc3dc10ffb83fbef77735d89217b4aec4d8,0x1d8791ddcad369b56ed375ac4a5de66eb5de43dd7879bbd9bef77735f9adb0b056b77a5ad582b77b5aead0ebae603821dcb5d5b83821d6bab0eb7e5bfb7f1590b,0x2bb13616e72de2972bd6f9ded60ef5a1c1de6d0e0ef972c1deb74eb7cac1deb95b25a76972c85e3338ad78c87077c83bc9cad369b56ee5cbdadd3b95ed721f8,0x1dbcb235f96c873b7aeb217b7bd8ad7b78391c91872b66cd5bbf397b5bbde2fb4b5ede0ef8d230f21873e9be5bb7aeb217b7b6f2d66d2fde07c1fc1fa7c0f8173,0x15ac198bb2bb2569b4dab772e5ed6e995ae43afb8799261b62dda6cb057792eb5de62303ed20324bcbb9af6f585ede5edef1afdb6cb235a1c8e687dbce591adde,0x15711192a2592cf3cf223cf223cf5c22908a1f0afb2d902571d221d2222591139afce6c2c195cae6f75aead0eba6d0e0cb96bab74832b5d5cc993b4d9642c1931,0x12525252]) (by decide +kernel)) (f8 n36d8_4 (Y n36h 281 2048 [0x317efac0d190f45519114519245434b24916c461690b21ba92ce94292481c25252525d888d6d12c9679e7911e7911e7aca6c5081287cb910e82440ec444444b2,0x4b6e2c740b02a82cb2cb7fe58b160ef439629f2144b22f4b2d5ab7ea8a96fe0405ab4b3d2ced960c30cb06f4b6cf4b42d3909f1ae4314b0d42da4221032458ab,0xafcbf1d3d88ebe169fc29fc1fb2d938fe3cbe167c59f226cb658c8b5fa71fe21eb5556ef7bf2d7e3f7b3ff27c94977721d2595fc4791e50a16f657dfffb058ec,0x136d4f72e5ed6e97a72b59d4b90f38f0843cf6f6cbf7aa99b56451b6a7b4dd6b2e977992c94b5bd390f5e630843a29a9ed92d5db338cf4d290a9c7b2b0bb2735,0x24791e50a10240b9af69b0b739735cadce71c57843530f8426d0f8432e5e10add2f4e57842b97b5329cad0a29bded9da71590bc66715af190f84338424e6a66d,0x561c46079249b9bf32b0a4139aafcbf10f56c663d8d4f633dc44138f63f2d8d67c59fdb6916bf463f910f32a9b6438b64e23cb5f8f63633ff27c94976d88965e,0x140347ae9725124dadaec1b6b7332d6acd0376f57c183f1ba6e03ed7b5b83f01d7c2c3cfcfec7645aff38ff13e6decdbdec35ac30fbd87fc9f9786bcdaf6bbc8b,0x58cf71104e3d8cc7d853d8fc7b1b19e41108842c5495608347b3913d18e7221e87a88d90e2d95990e20caa6f3d7be3d8d8cf9e49c856f225252f1788f23ca142,0x28ee6e391e0cbc29b80d1e38476448b0d2793ce27e24fbdeccaa60f7b0d1ded19e49ef37372f22c581c0e23119249b9b22c29baa21efb6220b588dbcf4deb0be,0x26630eb635872089167e2d7f8c7f227f64397b5b8832a9835ac30ec6c61ff27d1fd4d9642ef22c58b5871181e4921eca9c877614ddd6de87b9b9adbd8332a9b8,0x7622c10a6ab67a46cbc8d8c8c85f7b178775b17aabed75f75f722e9aabcfcec5f6b83b2fbafbedb117ba02abae5abdc8b0a43d5ad566630ee590b7076332d85,0x7d3fa70fc1ddf3dde1cf6156c58f7ac78a653f7dbbeeffb3861cfe7ef35f58baf9f9fbdef7bdf7df7c1fa7f203a0573578129ed63623bbd791d85e47b2f235d,0x1bbeeffbf0c3faaaaa3ea55b0aabf50d7eafd50d7ea7b69790edef35f6b58b0b60a736c7b6f7ac6debbfead85fb77fdf58f7dbbfdf6ef5df4f615554d4ef67f58,0x177e9fe988e23bb65c5575ac585b0f7f63fb2ad8d83bbfead85fb77fd5b0bf5e87fbbfe1d8fe2aaab2ac63fb0f67fbdfbdffc3bbfef43ff6aaf696552c1ffe1fd,0x111c75c83475cc7a8a852d6a5a743a2388e3ae41a83506a0d759bacdc3ae1d739ce759bacdcfc289154a3a84943a65a84711c471d720d41ae4454bc296ad256a,0x12323727767118eb98fd63e3c76c53bb388f123c2e7375e3f1ca8ad93a9dd9c4646edb623c6cdd66ed9c3ae739cec5d66efd3759b8471d11c7506a0d720d41ae,0x4a35128d87def094948cbd7896ed788f23f627115991d996c4bd6a162b6ea68d5456f0ada3f1fb468cf4315a37112d8a70ada390564094ea8d1a7764eec4646e,0x66f97c51bf4f28d53ca37c79469469e456a95725128e978877c451a794691ec82a2c95f4b82a1aba0e5a54f4]) (by decide +kernel)))))
  have e8 : 272 = n36d8.length := by decide +kernel
  have f9 := S n36cfg (nx := n36x8) q8 e8 rfl
  have q9 : L n36T 9 n36d9 := (f9 n36d9 (U 1024 51 [0xa1200a0291d029210280a0781f03c140409404212040140401a0341c0401f0341a041f47cc1f07c1a043337ec1f07c1f040150281f041d2028150401d07c0a,0x100341f04c101200f03d200411c120100341f07c1f07c0d0280f0291f0411b028100280d0280d028480291e040100401f03c1f028100280e0400d0280d02847,0x15024220540f05070054090d0700500906809054093bc09054097c815054097f0150540905415026cc05415025c5054150247a0400f0401f1f00d07c0f0341f,0x12203c0f49c700d0341c0093bcef3bcef02523054150540f054091c0091c009024090240905409054094900f03d261c0340d070024ef3bc0911c474a12502415,0x141e919046131e8140441a0cc25044250cc1a044234f4110553a4681174d3b05411b2937068117193807c111e87003c703bc7c024ef03c090d070024ef1c009,0x11515420443309411094330453103c0f4e47a4b1411e833094250cc118c93f045334d00f50c0f4d87a4ad401e833094250cc1111d3e045324c13c4d4245100f,0xd2500a3880d3800a790942500a7f4942500a0540a2500a7500a0540a050140287a03c0f1e8251f00f0940f0cc251e833094250ce3e4b92f5100f4f4111e92d,0xa0d00a53c14028140380a0340a0340a0d00a0d26002a62028140500e2500e0500a0340a0340a5400a5480a0280a0280abd0942500ac34942500a050940381a,0x1fe054150241405009701bf0541505409899c705415054090500e0500e388e2034e23880d0500e034e204c0e8ed2b54d51038140500e034e2388e23880d02834,0x15024150266646e6999c7053c14050141c009384f5025568ad5955c095541505415026f3054150270e05415024140547006809054093d4093800978c1505409,0x940466405070050141c0f53d4093d4f5024141c0093d4700263c4b15a5607055014050141c0093d4f53d4f50241502415024140507005470050090240902409,0x2b0cce141433588110ad690ac110d16059434bc82b46411c3c2b57c11051680ac1a0cd05045050cce004414050110542b534117542b05411b382b068117202b,0x330502b0cd05050330ad2d0456a0ac11050140ad680ac14044334141141433045610d1670d02b55014050140ac330d1050cc110ac2b04563471665902b05014,0x17b00c1502ae6a141f00f10a1e8300c140389400e140381400c1a1901c00c171901a00dd65d41a00e005dd7300c165ec0305415028140ac140ad054143341505,0x1705c17190030540305403554155f0030380305c6405c031900305403056844740aa3688028920380a038920286405c0a05c0d191748b40a5f578028370dc0a,0x1840500306864084030846406803054150442062c03afc0a068037280a5cc039c00ea240e05c171901705c6405c0e1901704c64901305e976039605e40e19017,0x1500c1500c1500cf100c6400c648cc150558b00c150458102988028f102985028640280d19011029830280a00c0302adf6091a00f1161d8000c143c54d00e15,0x15024b202415025c902815026020281502415054090581502a713c58a3c4210846408421190213c464084211924104589044f10458604464084110843319003,0xa02409024090240a0240a026a402aa60287002834028090280d0259402996028370dc0a0540a05409b640a05409c480a054090500a054090d00a0500906809,0xc0601a044150681a031d706815030190681a0d0700d0702c8b2024b22c8090d070024b21c0099093265d951c0340d070024b22c8b22c809028090280902809,0x3304634678116604711d9a0315067c0c0cc1a068330300c0301a0681a045945d19c666cb0681a033130681a030140301a03216030140301a0cc1a0301a0cc1c,0x150540905c1502a73030470301a068330681a0cc1a030330681a032439101111d9d0440c58811689a10303306811068330469111c4766c0c559a0030330681a,0xe0280e028090280d02599029ac0281502415028156b80aae81505409c5015054090500e054090d00e0500906809054090d809054096a815054098101505409,0xe0d836024360d8090d00e0243604c09915356b5ab038340d00e024360d8360d80902809028090281502434028090241502436024090280902809aa40aaf00a,0x110680a6e5b86c80a0280a02ab4acc1f02b166d1b0028140389402a17038140281a0341c028180341a0281a068110540a5cc0a76c0a0540a0681a0283403834,0x18034180380d0601303a46045b60440e045b30380d06011060330340a4940a6c40a55c0a0380a0340a0340a8d80a046aa029b50280e0280e0280d0280d0281a,0x939c0905409084150441505409aad1e732c11c0340d070024e739c090462f72c11024150540905409a3c15a381589c1576815054099d00e6dc0e0601803418,0x11734111c0110d070024e7044e70cc0905409054091c0091c00902409024090541105409738150569c054150271e05415024141c015024341c0140241a02415,0x2ac4840ace2ee028781e00a77c78028640580a0580d1919c8c40a8a1de028150540a0540a5ec03055ae028341c0341c0e739c0939ce7024341c00939c7002649,0x32100ee9ba01400d5e5755c56e1c00c14051dc1e01c00c161901600c1a1901a00e3a8e61100dd9760030540305403054031e0031900319003054030557b05c03,0x118c2ff79c11068115c570815e66c01165576775ab9d478bc0780581619016058640587819016058649313c785dd1e1657807819016058160586407c034a929,0x110683308c1108c33068110953d0441249ef90488e561eb2383308c230cc118dde904580044155ca0d7a015046ad049207bef70488e545ea2383308c230cd9d,0x1b26597d5e228779ac0488ebf41208c120cc233981208c8e0cc2308c33934124f4117c7007c1ee238117b4110cc23044230cc1109a4d048142395f0461d7b014,0x1902c2a0681a02e984a20ab702b566080ac2a064190a98e6341502e1102c157418302c0b72c4812209b142b54a070ac2a064190a81a0681a0681a0680b6e5b8,0x190642a064190a8190ac2a064190a81f02d4751a2002f05c181402d6b0ae1e02c140ac1c02c190a81902c1a0aa5302d3e02eff79c0b5a42bcd00b0ac0b0642a,0x1500c1500c2b00c6400c6462c2100d8b00c1502dce054151200ac680a0ac0a83c0a1900a034646940a06803844036f40a6780a02c0a0280300c0a9d82b82c2b,0x20080648a8035254888403c1f08050035b96d5b02b87c03050148302b0680308064080030686402d3f02de902c2b02c2b190200a82002c640541502c0305403,0xe05014038130d0df04d850d20f0d2af03b17038140500e0500e2500e0501403813038130399f03a0703834039df03a770ae100ac200806408020190200ac64,0xdf37c133840e3801337c130680e0500e04cdf04c0e94140869ea9680e0694e87a197940e038140500e04cdf37cdf37c13a5434c7c3463c0e05434872180540e,0x7000c70ac00ac600a0d00a25003870030d00a1c00a0500a1900a034646800a8200a0297c00c030d00a07e5e5280ecbb29bd40e0500e0500e25014038df37c13,0xf200c34190141c0643c870192515061b7ac341c14d00e1f00c341c070050141c0643c8f23c8f2190031c0031c014050030500305470050141c0031900319003,0x1a76989402e1e02dc27042b050140ac2a385000a9a26840bcd00b6cc345e5e00d25d00c341c32f00c341c0141c0141c015050703c8f2190f23c8640d06438003,0x2a02d4550b3502ded0501402c1402d680ac140502b02d000a90002c2aa6834c8034645900540b87c0b054340ac140502b0a8344002a6180b02c3412048c6ec7,0x2c60ad538682b0a8240902a11c0b02db665d7a785ad8a40b5314b8880bc270a0502b0502b5a0140ad004002a401000a9000a8e002d0002c1a0a8140ac2a40014,0x1f1c01f07b80b5a82bcd40b0ac0b0902a0900b0a99264c1502e2102c157469903c0fb742b56a1b0ac2a090240a98902c0b735a86a41a02e2002dc37104803c0f,0x5102503d6f0ac1402e2202c140ae7a1e80f8940f0ac240a81a02c2402c1a0a8241f00f0900f0a8240ac2a090240aa540980b9500b5100f]) (by decide +kernel))
  have e9 : 21 = n36d9.length := by decide +kernel
  have f10 := S n36cfg (nx := n36x9) q9 e9 rfl
  have q10 : L n36T 10 n36d10 := (f10 n36d10 (U 512 56 [0xd850361b0d852611b96c9c291e96050361b0d86c361b9ac6a7d3a0a47656140d86c361b904be53259bc667b390a47254140d86c361b914ba512490c7e4d23,0x26614a0850361b0d86c361b]) (by decide +kernel))
  exact lowSearch n36B q10 (by decide +kernel)

def raw : Nat := 15987178283113962768
def wit : Circuit := ⟨[⟨.or,[1,0]⟩,⟨.or,[3,2]⟩,⟨.or,[7,5]⟩,⟨.not,[6]⟩,⟨.or,[4,3]⟩,⟨.and,[10,1]⟩,⟨.or,[11,9]⟩,⟨.not,[10]⟩,⟨.or,[8,0]⟩,⟨.and,[14,12]⟩,⟨.and,[7,5]⟩,⟨.and,[16,13]⟩,⟨.or,[17,15]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n36T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 37) (p3 := 45)
    (by decide +kernel) (by decide +kernel) n36B n36L h hlt
end PEqualNP.Outside.V_meta_127284__k13

theorem PEqualNP.Outside.V_meta_127284__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178283113962768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987178283113962768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127284__k13.upper, PEqualNP.Outside.V_meta_127284__k13.lower⟩
