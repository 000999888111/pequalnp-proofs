import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127647__k13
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

def Wd : Index Nat := (.branch 303 (.branch 151 (.branch 75 (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xdc00dc,0x50505050,0xaf8caf8c,0xdcdcdcdc]) (.leaf [0xf0f0f0f0,0xff00ff00,0xffccffcc,0xffff0000,0xdc000000dc])) (.branch 4 (.leaf [0xf0c00000f0c,0x505000005050,0xaaaa0000aaaa,0xaf8c0000af8c]) (.leaf [0xcccc0000cccc,0xdcdc0000dcdc,0xeeee0000eeee,0xf0f00000f0f0,0xff000000ff00]))) (.branch 9 (.branch 4 (.leaf [0xff0c0000ff0c,0xff440000ff44,0xffaa0000ffaa,0xffcc0000ffcc]) (.leaf [0xfff00000fff0,0xffff00000000,0xffff0000f0f0,0xffff0000ff00,0xa0a0a000a0a0a])) (.branch 5 (.leaf [0xaaaaa000aaaaa,0xaffaa000affaa,0xc000c000c000c,0xe000e000e000e,0xeeeee000eeeee]) (.leaf [0xf0000000f0000,0xfff00000fff00,0xffff0000ffff0,0x23002000230020,0x300030f0f0f0f0])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0x33000000330000,0x33003000330030,0x330030ffff00f0,0x33507000335070]) (.leaf [0x33ff000033ff00,0x33ff300033ff30,0x4488cc004488cc,0x44cccc0044cccc,0x50005000500050])) (.branch 5 (.leaf [0x55000000550000,0x55005000550050,0x55005500500050,0x55ff000055ff00,0x5f5f00005f5f00]) (.leaf [0x73007000730070,0x8c008c008c008c,0xa0a0a000a0a0a0,0xa0aaaa00a0aaaa,0xaa000000aa0000]))) (.branch 9 (.branch 4 (.leaf [0xaa00aa00aa00aa,0xaaaaaa00aaaaaa,0xaaff0000aaff00,0xaaffaa00aaffaa]) (.leaf [0xae00ae00ae00ae,0xaf00a000af00a0,0xaf00af00000000,0xc4cccc00c4cccc,0xcc00c000cc00c0])) (.branch 5 (.leaf [0xcc00cc00cc00cc,0xcccccc00cccccc,0xdc00d000dc00d0,0xdc00dc00000000,0xdc00dc00dc00dc]) (.leaf [0xdc00dcdcdcdcdc,0xdd000000dd0000,0xe000ee00e000ee,0xee000000ee0000,0xee00ee00ee00ee]))))) (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0xeeeeee00eeeeee,0xf000f000f000f0,0xf000f0f0f0f0f0,0xf000ff00f000f0]) (.leaf [0xf5000000f50000,0xf5ff0000f5ff00,0xfa00fa00fa00fa,0xfc00fc00fc00fc,0xff000000ff0000])) (.branch 5 (.leaf [0xff004400ff0044,0xff005000ff0050,0xff00aa00ff00aa,0xff00cc00ff00cc,0xff00f000ff00f0]) (.leaf [0xff00f0ffff00f0,0xff00ff00000000,0xff00ff00500050,0xff00ff00f000f0,0xff00ff50505050]))) (.branch 9 (.branch 4 (.leaf [0xff00fff0f0f0f0,0xff50f000ff50f0,0xffff0000ffff00,0x202020202020202]) (.leaf [0x2aa02aa02aa02aa,0x300030003000300,0x3fc03fc03fc03fc,0x444044404440444,0x504050405040504])) (.branch 5 (.leaf [0x808080808080808,0xa0a0a000a0a0a00,0xa0a0a0a0a0a0a0a,0xa0aff0a0a0aff0a,0xaaa0aaa0aaa0aaa]) (.leaf [0xc0c0c0c0c0c0c0c,0xc0cff0c0c0cff0c,0xccc0ccc0ccc0ccc,0xcdc0cdc0cdc0cdc,0xe0a0e0a0e0a0e0a])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xe0e00000e0e0000,0xe0e0e0e0e0e0e0e,0xf000f000f000f00,0xf000f00ff00ff00]) (.leaf [0xf0a00000f0a0000,0xf0a0a0a0f0a0a0a,0xf0a0f0a0f0a0f0a,0xf0c0f0c0f0c0f0c,0xf0f00000f0f0000])) (.branch 5 (.leaf [0xf0f0f000f0f0f00,0xf0f0f0f00000000,0xf0f0f0f000c000c,0xf0f0f0f0c0c0c0c,0xf0f0f0f0f000f00]) (.leaf [0xf0f0f0fff00ff00,0xf5f00000f5f0000,0xf5f0f5f00500050,0xff00ff00ff00ff0,0xfff00f00fff00f0]))) (.branch 9 (.branch 4 (.leaf [0xfff0fff00000000,0xfff0fff00f000f0,0x1010101010101010,0x1033103010331030]) (.leaf [0x111f0000111f0000,0x2222222222222222,0x2222aa222222aa22,0x2222ff222222ff22,0x2323002023230020])) (.branch 5 (.leaf [0x2323002033330030,0x23230020ffff00f0,0x2323202023232020,0x2323232223232322,0x2333203023332030]) (.leaf [0x2a2a2a2a2a2a2a2a,0x3030303030303030,0x3232323232323232,0x3300330033003300,0x3303330033033300])))))) (.branch 76 (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0x330f3300330f3300,0x3322332233223322,0x3323302033233020,0x3330000033300000]) (.leaf [0x3330333033303330,0x3331330033313300,0x3333000033330000,0x3333003033330030,0x3333203033332030])) (.branch 5 (.leaf [0x3333222233332222,0x3333303033333030,0x3333330033333300,0x3333333033333330,0x3333333300000000]) (.leaf [0x3c3c3c3c3c3c3c3c,0x3f0f33003f0f3300,0x40cc40cc40cc40cc,0x4440444044404440,0x4444444444444444]))) (.branch 9 (.branch 4 (.leaf [0x4444888844448888,0x4500450045004500,0x4540454045404540,0x4544454445444544]) (.leaf [0x5000500050005000,0x50005000ff00ff00,0x50005f0f00000000,0x5040504050405040,0x5050000050500000])) (.branch 5 (.leaf [0x5050005050500050,0x5050500050505000,0x5050505000000000,0x5050505000500050,0x5050505050005000]) (.leaf [0x5050505050505050,0x5050505055505550,0x50505050ff50ff50,0x5050555050505550,0x5050ff505050ff50])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0x5050ff5f00000000,0x5073003050730030,0x5073007050730070,0x5073507050735070]) (.leaf [0x5073507300000000,0x508c508c508c508c,0x50af50af50005000,0x50cc50cc50cc50cc,0x50dc50d050dc50d0])) (.branch 5 (.leaf [0x50dc50dc50dc50dc,0x50f050f050f050f0,0x50ff000050ff0000,0x50ff00f050ff00f0,0x50ff50f050ff50f0]) (.leaf [0x50ff50ff00000000,0x50ff50ff50005000,0x50ff50ff50505050,0x5454545454545454,0x54fc54fc54fc54fc]))) (.branch 9 (.branch 4 (.leaf [0x5500500055005000,0x5500550050005000,0x5500550055005500,0x5500ff005500ff00]) (.leaf [0x5505550055055500,0x5540554055405540,0x5544554455445544,0x5550000055500000,0x5550555055505550])) (.branch 5 (.leaf [0x5554555455545554,0x5555000055550000,0x5555444455554444,0x5555505055555050,0x5555550055555500]) (.leaf [0x5555555055555550,0x5555555550505050,0x5555aaaa5555aaaa,0x5555ff005555ff00,0x555f0000555f0000]))))) (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0x555f5500555f5500,0x55aa55aa55aa55aa,0x55ff000055ff0000,0x5d0c5d0c5d0c5d0c]) (.leaf [0x5f005f005f005f00,0x5f0f55005f0f5500,0x5f0f5f0f50005000,0x5f5f00005f5f0000,0x5f5f5f5f50505050])) (.branch 5 (.leaf [0x7722772277227722,0x8080808080808080,0x8844884488448844,0x8888888888888888,0x8888ff888888ff88]) (.leaf [0x88aa88aa88aa88aa,0x88cc88cc88cc88cc,0x8a8a8a8a8a8a8a8a,0x8c8c8c8c8c8c8c8c,0x8ccc80c08ccc80c0]))) (.branch 9 (.branch 4 (.leaf [0x8ccc8ccc8ccc8ccc,0x8cdc8cdc8cdc8cdc,0xa0a0a000a0a0a000,0xa0a0a0a0a0a0a0a0]) (.leaf [0xa0a0a0aaa0a0a0aa,0xa0a0a0f0a0a0a0f0,0xa0a0aaa0a0a0aaa0,0xa0a0aaaaa0a0aaaa,0xa0b0a0b0a0b0a0b0])) (.branch 5 (.leaf [0xa0f0a0f0a0f0a0f0,0xa8a8a8a8a8a8a8a8,0xaa00aa00aa00aa00,0xaa00ff00aa00ff00,0xaa0aff00aa0aff00]) (.leaf [0xaa22aa22aa22aa22,0xaa80aa80aa80aa80,0xaa88aa88aa88aa88,0xaaa0a0a0aaa0a0a0,0xaaa0aa00aaa0aa00])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xaaa0aaa0aaa0aaa0,0xaaa0aaaaaaa0aaaa,0xaaa0fff0aaa0fff0,0xaaaa0000aaaa0000]) (.leaf [0xaaaa00aaaaaa00aa,0xaaaaa0a0aaaaa0a0,0xaaaaaa00aaaaaa00,0xaaaaaaa0aaaaaaa0,0xaaaaaaaaaaaaaaaa])) (.branch 5 (.leaf [0xaaaaafaeaaaaafae,0xaaaaff00aaaaff00,0xaaaaffaaaaaaffaa,0xaaaeaaaeaaaeaaae,0xaaeeaaeeaaeeaaee]) (.leaf [0xaafaaafaaafaaafa,0xaaff0000aaff0000,0xaaffaaf0aaffaaf0,0xaaffaafaaaffaafa,0xae00ae00ae00ae00]))) (.branch 9 (.branch 4 (.leaf [0xaeaeaeaeaeaeaeae,0xaf00af00af00af00,0xaf00ff00af00ff00,0xaf0faf0faf00af00]) (.leaf [0xaf33af30af33af30,0xaf50af50af50af50,0xaf8caf80af8caf80,0xaf8caf8c00000000,0xaf8caf8caf8caf8c])) (.branch 5 (.leaf [0xafa0afa0afa0afa0,0xafaaafaaafaaafaa,0xafaeafaeafaeafae,0xafaf00a0afaf00a0,0xafaf00a0ffff00f0]) (.leaf [0xafafa0a0afafa0a0,0xafafaf00afafaf00,0xafafafaaafafafaa,0xafafafaf00000000,0xafafafafaf00af00]))))))) (.branch 152 (.branch 76 (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0xafafafafafaaafaa,0xafccafc0afccafc0,0xafccafccafccafcc,0xafdcafdcafdcafdc]) (.leaf [0xaff0aff0aff0aff0,0xafffa0f0afffa0f0,0xafffaff0afffaff0,0xafffafff00000000,0xafffafff00500050])) (.branch 5 (.leaf [0xafffafffa0f0a0f0,0xafffafffaf00af00,0xafffafffaf50af50,0xb0b0b0b0b0b0b0b0,0xbabababababababa]) (.leaf [0xbbaabbaabbaabbaa,0xbcbcbcbcbcbcbcbc,0xc0c0c0c0c0c0c0c0,0xc0c0ccc0c0c0ccc0,0xc888c888c888c888]))) (.branch 9 (.branch 4 (.leaf [0xcc00cc00cc00cc00,0xcc00ff00cc00ff00,0xcc448800cc448800,0xcc44cc00cc44cc00]) (.leaf [0xcc8cc080cc8cc080,0xccc0ccc0ccc0ccc0,0xccc4cc00ccc4cc00,0xcccc00c0cccc00c0,0xcccc00cccccc00cc])) (.branch 5 (.leaf [0xcccc80c0cccc80c0,0xccccc0c0ccccc0c0,0xcccccc00cccccc00,0xcccccccccccccccc,0xccccccccdcdcdcdc]) (.leaf [0xccccdcdcccccdcdc,0xccccffccccccffcc,0xccdcccdcccdcccdc,0xcceecccccceecccc,0xcceecceecceeccee])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xccfcccfcccfcccfc,0xccff0000ccff0000,0xccffcceeccffccee,0xccffccfcccffccfc]) (.leaf [0xcfc0cfc0cfc0cfc0,0xcfcccfcccfcccfcc,0xd0d0d0d0d0d0d0d0,0xdc00dc00dc00dc00,0xdc0cdc0cdc0cdc0c])) (.branch 5 (.leaf [0xdccc80c0dccc80c0,0xdcccd0c0dcccd0c0,0xdcccdcccdcccdccc,0xdcdc00d0dcdc00d0,0xdcdc00dcdcdc00dc]) (.leaf [0xdcdc50d0dcdc50d0,0xdcdc80d0dcdc80d0,0xdcdcd0d0dcdcd0d0,0xdcdcdcdc00000000,0xdcdcdcdc00dc00dc]))) (.branch 9 (.branch 4 (.leaf [0xdcdcdcdccccccccc,0xdcdcdcdcdc00dc00,0xdcdcdcdcdcdcdcdc,0xdcdcdcdcdddcdddc]) (.leaf [0xdcdcdddcdcdcdddc,0xdcfcdcfc00f000f0,0xdd00dd00dd00dd00,0xddccddccddccddcc,0xddd0ddd0ddd0ddd0])) (.branch 5 (.leaf [0xdddcdddcdddcdddc,0xdddd0000dddd0000,0xdddddd00dddddd00,0xe0e0eeeee0e0eeee,0xeaeaeaeaeaeaeaea]) (.leaf [0xecececececececec,0xecfcecfcecfcecfc,0xee00ee00ee00ee00,0xee0eee00ee0eee00,0xeeaaeeaaeeaaeeaa]))))) (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0xeee00000eee00000,0xeee0eee0eee0eee0,0xeeee0000eeee0000,0xeeee00eeeeee00ee]) (.leaf [0xeeeeaaeeeeeeaaee,0xeeeecccceeeecccc,0xeeeecceeeeeeccee,0xeeeeee00eeeeee00,0xeeeeeeeeeeeeeeee])) (.branch 5 (.leaf [0xefccafc0efccafc0,0xefccefc0efccefc0,0xefccefccefccefcc,0xf000f000f000f000,0xf000f000f0f0f0f0]) (.leaf [0xf000f000ff00ff00,0xf0a0a0a0f0a0a0a0,0xf0a0f0a0f0a0f0a0,0xf0a0ffaaf0a0ffaa,0xf0c0f0c0f0c0f0c0]))) (.branch 9 (.branch 4 (.leaf [0xf0f00000f0f00000,0xf0f00000f0f0f0f0,0xf0f000f0f0f000f0,0xf0f0f000f0f0f000]) (.leaf [0xf0f0f0f000000000,0xf0f0f0f000f000f0,0xf0f0f0f0f000f000,0xf0f0f0f0f0f0f0f0,0xf0f0f0f0fff0fff0])) (.branch 5 (.leaf [0xf0f0fff0f0f0fff0,0xf0f0fffff0f0f0f0,0xf0fcf0fcf0fcf0fc,0xf0fff0ff00000000,0xf0fff0fff0f0f0f0]) (.leaf [0xf2f2f2f2f2f2f2f2,0xf3f0f3f0f3f0f3f0,0xf500f500f500f500,0xf5f0f5f0f5f0f5f0,0xf5f4f5f4f5f4f5f4])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xf5f50000f5f50000,0xf5f5f500f5f5f500,0xf5f5f5f0f5f5f5f0,0xf8f8f8f8f8f8f8f8]) (.leaf [0xfaaafaaafaaafaaa,0xfafafafafafafafa,0xfc00fc00fc00fc00,0xfc0cfc0cfc0cfc0c,0xfcccfcccfcccfccc])) (.branch 5 (.leaf [0xfcf0fcf0fcf0fcf0,0xfcfcfcfcfcfcfcfc,0xfeaafeaafeaafeaa,0xfeaefeaefeaefeae,0xfef0fef0fef0fef0]) (.leaf [0xfefafefafefafefa,0xfefefefefefefefe,0xff000000ff000000,0xff000000ff00ff00,0xff000f00ff000f00]))) (.branch 9 (.branch 4 (.leaf [0xff005000ff005000,0xff005500ff005500,0xff00aa00ff00aa00,0xff00af00ff00af00]) (.leaf [0xff00cc00ff00cc00,0xff00f000ff00f000,0xff00ff0000000000,0xff00ff000f000f00,0xff00ff0050005000])) (.branch 5 (.leaf [0xff00ff00af00af00,0xff00ff00f000f000,0xff00ff00ff00ff00,0xff00ff00ff50ff50,0xff00ff00fff0fff0]) (.leaf [0xff00ff0f00000000,0xff00ff0f0000ff00,0xff00ff50ff00ff50,0xff00ff5f00005050,0xff00ffaaff00ffaa])))))) (.branch 76 (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0xff00fff0ff00fff0,0xff00ffffff00ff00,0xff0a0000ff0a0000,0xff0a0a0aff0a0a0a]) (.leaf [0xff0aff0aff0aff0a,0xff0cff0cff0cff0c,0xff0fff00ff0fff00,0xff0fff0f00000000,0xff0fff0ff000f000])) (.branch 5 (.leaf [0xff0fff0fff00ff00,0xff110000ff110000,0xff220000ff220000,0xff222222ff222222,0xff22ff22ff22ff22]) (.leaf [0xff23f020ff23f020,0xff23ff20ff23ff20,0xff23ff2300000000,0xff33ff00ff33ff00,0xff33ff30ff33ff30]))) (.branch 9 (.branch 4 (.leaf [0xff44ff44ff44ff44,0xff50ff5050505050,0xff50ff50ff50ff50,0xff550000ff550000]) (.leaf [0xff55aa00ff55aa00,0xff55ff00ff55ff00,0xff5f0000ff5f0000,0xff88ff88ff88ff88,0xff8cff80ff8cff80])) (.branch 5 (.leaf [0xff8cff8cff8cff8c,0xffa0aaaaffa0aaaa,0xffa0ff00ffa0ff00,0xffa0ffa0ffa0ffa0,0xffa0ffaaffa0ffaa]) (.leaf [0xffa0fff0ffa0fff0,0xffaa0000ffaa0000,0xffaa00aaffaa00aa,0xffaa5500ffaa5500,0xffaaaaaaffaaaaaa])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xffaaff00ffaaff00,0xffaaffaaffaaffaa,0xffaeffaeffaeffae,0xffaff0a0ffaff0a0]) (.leaf [0xffafffa0ffafffa0,0xffafffaaffafffaa,0xffafffaf50005000,0xffafffaff0a0f0a0,0xffafffafff00ff00])) (.branch 5 (.leaf [0xffc0ffc0ffc0ffc0,0xffcc0000ffcc0000,0xffcc00c0ffcc00c0,0xffcc0f0cffcc0f0c,0xffccaa8affccaa8a]) (.leaf [0xffccaf8cffccaf8c,0xffccccccffcccccc,0xffccf0c0ffccf0c0,0xffccfcccffccfccc,0xffccffc0ffccffc0]))) (.branch 9 (.branch 4 (.leaf [0xffccffcc00000000,0xffccffcc0f0c0f0c,0xffccffcc50405040,0xffccffccaf8caf8c]) (.leaf [0xffccffcccccccccc,0xffccffccf0c0f0c0,0xffccffccffccffcc,0xffccffcf00000000,0xffceccccffcecccc])) (.branch 5 (.leaf [0xffcfffccffcfffcc,0xffdc50d0ffdc50d0,0xffdcf0d0ffdcf0d0,0xffdcffd0ffdcffd0,0xffdcffdc50505050]) (.leaf [0xffdcffdcff00ff00,0xffdcffdcffdcffdc,0xffdcffdf00dc00d0,0xffddff00ffddff00,0xffe0ffeeffe0ffee]))))) (.branch 38 (.branch 19 (.branch 9 (.branch 4 (.leaf [0xffeaffeaffeaffea,0xffeefaeaffeefaea,0xffeeff00ffeeff00,0xfff00000fff00000]) (.leaf [0xfff0aaa0fff0aaa0,0xfff0ccc0fff0ccc0,0xfff0f0f0fff0f0f0,0xfff0fff0f0f0f0f0,0xfff0fff0ff00ff00])) (.branch 5 (.leaf [0xfff0fff0fff0fff0,0xfff5ff00fff5ff00,0xfff5fff0fff5fff0,0xfffaaaaafffaaaaa,0xfffafffafffafffa]) (.leaf [0xfffcccccfffccccc,0xfffcfffcf0f0f0f0,0xfffcfffcfffcfffc,0xffff000000000000,0xffff0000ffff0000]))) (.branch 9 (.branch 4 (.leaf [0xffff0000fffff0f0,0xffff0000ffffff00,0xffff0030ffff0030,0xffff0050ffff0050]) (.leaf [0xffff00aaffff00aa,0xffff00ccffff00cc,0xffff00dcffff0000,0xffff00dcffff00dc,0xffff00f0ffff00f0])) (.branch 5 (.leaf [0xffff00ff00000000,0xffff0f00ffff0f00,0xffff0f0cffff0f0c,0xffff0f0f00000000,0xffff2222ffff2222]) (.leaf [0xffff3300ffff3300,0xffff4444ffff4444,0xffff5050ffff5050,0xffff5500ffff5500,0xffffa0f0ffffa0f0])))) (.branch 19 (.branch 9 (.branch 4 (.leaf [0xffffaa00ffffaa00,0xffffaaaaffffaaaa,0xffffaf00ffffaf00,0xffffaf8cffff0000]) (.leaf [0xffffaf8cffffaf8c,0xffffccccffffcccc,0xffffdcdcffff0000,0xfffff000fffff000,0xfffff0c0fffff0c0])) (.branch 5 (.leaf [0xfffff0f0ffff0000,0xfffff0f0fffff0f0,0xffffff00ffff0000,0xffffff00ffffff00,0xffffff44ffffff44]) (.leaf [0xffffffaaffffffaa,0xffffffccffff0000,0xfffffff0fffffff0,0xffffffff00000000,0xffffffff00005050]))) (.branch 9 (.branch 4 (.leaf [0xffffffff0000f0f0,0xffffffff0000ff00,0xffffffff00330030,0xffffffff00500050]) (.leaf [0xffffffff00dc00dc,0xffffffff00f000f0,0xffffffff00ff00f0,0xffffffff0f000f00,0xffffffff50005000])) (.branch 5 (.leaf [0xffffffff50505050,0xffffffffaf00af00,0xffffffffaf8caf8c,0xffffffffafffa0f0,0xffffffffcccccccc]) (.leaf [0xfffffffff000f000,0xfffffffff0f0f0f0,0xffffffffff00ff00,0xffffffffff50ff50,0xffffffffffff0000]))))))))
def n0T := 0x1a1a1a1a1a1a1a1a
def n0R : List Nat := [0,1,2]
def n0E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n0B : Bp n0T n0R n0E := by decide +kernel
def n0Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0Z_ok : GoodSlices n0R n0T n0Z :=
  zNil
def n0C := (BC [])
def n0X := cutIndex n0Z n0C
def n0t : Tabs := (n0C.flatten.map (mkCut true n0Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 3 5 n0X := mkDagCfgOf n0B n0tp (cutIndex_flat _ _) (by decide +kernel)
def n0w : Code := (J (J (V 273) (J (J (V 387) (V 608)) (V 607))) (J (V 405) (J (J (V 623) (J (V 147) (V 169))) (J (J (V 315) (V 319)) (J (V 334) (V 373))))))
def n0d1 := F Wd 607 ((U 1024 51 [0x1955d65f4ed11]).take 5)
def n0x1 := (B n0d1)
def n0d2 := F Wd 607 (Y n0w 623 1024 [0xa54dcc9bc8b])
def n0x2 := (B n0d2)
def n0d3 := F Wd 607 ((U 512 56 [0x6569d11]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4 := by
  have f1 := S n0cfg (nx := B []) (nl := 0) (Z n0T 0) rfl rfl
  have q1 : L n0T 1 n0d1 := (f1 n0d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n0d1.length := by decide +kernel
  have f2 := S n0cfg (nx := n0x1) q1 e1 rfl
  have q2 : L n0T 2 n0d2 := (f2 n0d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 4 = n0d2.length := by decide +kernel
  have f3 := S n0cfg (nx := n0x2) q2 e2 rfl
  have q3 : L n0T 3 n0d3 := (f3 n0d3 (U 4 256 [0x27]) (by decide +kernel))
  exact lowSearch n0B q3 (by decide +kernel)
def n1T := 0x606060606060606
def n1R : List Nat := [0,1,2]
def n1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n1B : Bp n1T n1R n1E := by decide +kernel
def n1Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1Z_ok : GoodSlices n1R n1T n1Z :=
  zNil
def n1C := (BC [])
def n1X := cutIndex n1Z n1C
def n1t : Tabs := (n1C.flatten.map (mkCut true n1Z),[],[[],[0]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 2 6 n1X := mkDagCfgOf n1B n1tp (cutIndex_flat _ _) (by decide +kernel)
def n1d1 := F Wd 607 ((U 1024 51 [0x1ab69a5f1b069]).take 5)
def n1x1 := (B n1d1)
def n1d2 := F Wd 607 ((U 1024 51 [0x1ab6551197d9553869]).take 7)
def n1x2 := (B n1d2)
def n1d3 := F Wd 607 ((U 512 56 [0x6569d11]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 4 := by
  have f1 := S n1cfg (nx := B []) (nl := 0) (Z n1T 0) rfl rfl
  have q1 : L n1T 1 n1d1 := (f1 n1d1 (U 2 512 []) (by decide +kernel))
  have e1 : 2 = n1d1.length := by decide +kernel
  have f2 := S n1cfg (nx := n1x1) q1 e1 rfl
  have q2 : L n1T 2 n1d2 := (f2 n1d2 (U 2 512 [0x2]) (by decide +kernel))
  have e2 : 2 = n1d2.length := by decide +kernel
  have f3 := S n1cfg (nx := n1x2) q2 e2 rfl
  have q3 : L n1T 3 n1d3 := (f3 n1d3 (U 4 256 [0x93]) (by decide +kernel))
  exact lowSearch n1B q3 (by decide +kernel)
def n2T := 0x246024602460246
def n2R : List Nat := [0,1,2,3]
def n2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n2B : Bp n2T n2R n2E := by decide +kernel
def n2z0 : List SliceD := [(0xf0f,4,[0,3,1],false)]
def n2Z : List SliceD := n2z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2Z_ok : GoodSlices n2R n2T n2Z :=
  (show GoodSlices n2R n2T n2z0 from zCons (mkMap (m := 0x4062) n0B n0L (by decide +kernel)) (zNil))
def n2C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n2X := cutIndex n2Z n2C
def n2t : Tabs := (n2C.flatten.map (mkCut true n2Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 5 4 12 n2X := mkDagCfgOf n2B n2tp (cutIndex_flat _ _) (by decide +kernel)
def n2d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 5 := by
  have f4 := S n2cfg (nx := B []) (nl := 0) (Z n2T 3) rfl rfl
  have q4 : L n2T 4 n2d4 := (f4 n2d4 (U 8 170 [0x8c0440]) (by decide +kernel))
  exact lowSearch n2B q4 (by decide +kernel)
def n3T := 0x25a025a025a025a
def n3R : List Nat := [0,1,2,3]
def n3E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n3B : Bp n3T n3R n3E := by decide +kernel
def n3z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0x9999,4,[0,2,3],false),(0xaa55,4,[2,1,0],false),(0xcc33,4,[0,2,1],false)]
def n3Z : List SliceD := n3z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3Z_ok : GoodSlices n3R n3T n3Z :=
  (show GoodSlices n3R n3T n3z0 from zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6246) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n1B n1L (by decide +kernel)) (zNil))))))
def n3C := (BC (C 11 33554432 20 [0x40011ca0008d00000028002284001102000425000414000003000000000000400000]))
def n3X := cutIndex n3Z n3C
def n3t : Tabs := (n3C.flatten.map (mkCut true n3Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 11 5 11 n3X := mkDagCfgOf n3B n3tp (cutIndex_flat _ _) (by decide +kernel)
def n3w : Code := (J (J (V 447) (J (J (J (J (V 107) (V 115)) (J (V 231) (V 249))) (J (J (V 257) (V 391)) (J (V 422) (V 494)))) (V 607))) (J (J (V 273) (J (J (J (V 540) (V 609)) (J (V 610) (V 611))) (J (J (V 623) (V 105)) (J (V 184) (J (V 76) (V 81)))))) (J (V 334) (V 405))))
def n3d3 := F Wd 607 (Y n3w 623 1024 [0xf652c76161bb6eecfd])
def n3x3 := (B n3d3)
def n3d4 := F Wd 607 (Y n3w 623 1024 [0x22ebd0a8d794f5338ec958ece58ecbb8ecc58ecdb8ecbd])
def n3x4 := (B n3d4)
def n3d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 6 := by
  have f3 := S n3cfg (nx := B []) (nl := 0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3 := (f3 n3d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n3d3.length := by decide +kernel
  have f4 := S n3cfg (nx := n3x3) q3 e3 rfl
  have q4 : L n3T 4 n3d4 := (f4 n3d4 (U 16 128 [0x870354b203610d201e210c3001c01a980]) (by decide +kernel))
  have e4 : 10 = n3d4.length := by decide +kernel
  have f5 := S n3cfg (nx := n3x4) q4 e4 rfl
  have q5 : L n3T 5 n3d5 := (f5 n3d5 (U 32 102 [0x1aba44000002000400000429c1cc93c0000020]) (by decide +kernel))
  exact lowSearch n3B q5 (by decide +kernel)
def n4T := 0x1aa01aa01aa01aa
def n4R : List Nat := [0,1,2,3]
def n4E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n4B : Bp n4T n4R n4E := by decide +kernel
def n4z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n4Z : List SliceD := n4z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4Z_ok : GoodSlices n4R n4T n4Z :=
  (show GoodSlices n4R n4T n4z0 from zCons (mkMap (m := 0x6402) n0B n0L (by decide +kernel)) (zNil))
def n4C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n4X := cutIndex n4Z n4C
def n4t : Tabs := (n4C.flatten.map (mkCut true n4Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 5 5 11 n4X := mkDagCfgOf n4B n4tp (cutIndex_flat _ _) (by decide +kernel)
def n4d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 5 := by
  have f4 := S n4cfg (nx := B []) (nl := 0) (Z n4T 3) rfl rfl
  have q4 : L n4T 4 n4d4 := (f4 n4d4 (U 8 170 [0x4600000440]) (by decide +kernel))
  exact lowSearch n4B q4 (by decide +kernel)
def n5T := 0x1818181818181818
def n5R : List Nat := [0,1,2]
def n5E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n5B : Bp n5T n5R n5E := by decide +kernel
def n5Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : GoodSlices n5R n5T n5Z :=
  zNil
def n5C := (BC [])
def n5X := cutIndex n5Z n5C
def n5t : Tabs := (n5C.flatten.map (mkCut true n5Z),[],[[],[0]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 0 2 6 n5X := mkDagCfgOf n5B n5tp (cutIndex_flat _ _) (by decide +kernel)
def n5w : Code := (J (J (V 405) (J (J (J (V 422) (V 609)) (J (V 623) (V 105))) (J (J (V 239) (V 387)) (J (V 608) (J (V 137) (V 146)))))) (J (J (J (J (J (V 147) (V 148)) (J (V 184) (V 249))) (J (J (V 256) (V 315)) (J (V 374) (V 412)))) (V 273)) (J (V 607) (V 334))))
def n5d2 := F Wd 607 (Y n5w 623 1024 [0x232ee7bbd359c9658ccb0b3fcfa3a])
def n5x2 := (B n5d2)
def n5d3 := F Wd 607 (Y n5w 623 1024 [0x11122deb3dc59e999e82cf5e67ba])
def n5x3 := (B n5d3)
def n5d4 := F Wd 607 ((U 512 56 [0x6569d11]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 5 := by
  have f2 := S n5cfg (nx := B []) (nl := 0) (Z n5T 1) rfl rfl
  have q2 : L n5T 2 n5d2 := (f2 n5d2 (U 2 512 []) (by decide +kernel))
  have e2 : 8 = n5d2.length := by decide +kernel
  have f3 := S n5cfg (nx := n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3 := (f3 n5d3 (U 16 128 [0x2c39738d60]) (by decide +kernel))
  have e3 : 7 = n5d3.length := by decide +kernel
  have f4 := S n5cfg (nx := n5x3) q3 e3 rfl
  have q4 : L n5T 4 n5d4 := (f4 n5d4 (U 16 128 [0x27db90648153]) (by decide +kernel))
  exact lowSearch n5B q4 (by decide +kernel)
def n6T := 0x7e007e007e007e0
def n6R : List Nat := [0,1,2,3]
def n6E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,0,8)]
theorem n6B : Bp n6T n6R n6E := by decide +kernel
def n6z0 : List SliceD := [(0x5555,4,[3,1,2],false),(0xaaaa,4,[2,1,3],false),(0x3333,4,[3,0,2],false),(0xcccc,4,[2,0,3],false)]
def n6Z : List SliceD := n6z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6Z_ok : GoodSlices n6R n6T n6Z :=
  (show GoodSlices n6R n6T n6z0 from zCons (mkMap (m := 0x2650) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6241) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2605) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6214) n0B n0L (by decide +kernel)) (zNil)))))
def n6C := (BC (C 4 16777216 21 [0xc00000400000800000000000]))
def n6X := cutIndex n6Z n6C
def n6t : Tabs := (n6C.flatten.map (mkCut true n6Z),[],[[],[0]],[5,6,7,8,9,10],[0,1,2,3,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 4 6 10 n6X := mkDagCfgOf n6B n6tp (cutIndex_flat _ _) (by decide +kernel)
def n6w : Code := (J (J (J (V 273) (V 607)) (J (V 334) (J (J (J (V 623) (V 107)) (V 611)) (V 540)))) (J (J (J (J (J (V 155) (V 609)) (J (J (V 110) (V 216)) (J (V 327) (V 421)))) (J (V 115) (V 608))) (V 405)) (J (J (J (V 610) (V 391)) (J (J (V 76) (V 130)) (J (V 265) (V 425)))) (V 447))))
def n6d3 := F Wd 607 (Y n6w 623 1024 [0x7f7c6cf58b73d6f3ed10671d42b885699fbb9f48cd10af2824b])
def n6x3 := (B n6d3)
def n6d4 := F Wd 607 (Y n6w 623 1024 [0xfeecf3dec3dc7d6f6684ef5373bd00cee3f47668267b3534eb7a3f3433ed6c824b])
def n6x4 := (B n6d4)
def n6d5 := F Wd 607 (Y n6w 623 1024 [0x7bd87d9a13d4133d40b])
def n6x5 := (B n6d5)
def n6d6 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 7 := by
  have f3 := S n6cfg (nx := B []) (nl := 0) (Z n6T 2) rfl rfl
  have q3 : L n6T 3 n6d3 := (f3 n6d3 (U 2 512 []) (by decide +kernel))
  have e3 : 11 = n6d3.length := by decide +kernel
  have f4 := S n6cfg (nx := n6x3) q3 e3 rfl
  have q4 : L n6T 4 n6d4 := (f4 n6d4 (U 16 128 [0x17e3120a91302cd2bc14044067240440a985]) (by decide +kernel))
  have e4 : 17 = n6d4.length := by decide +kernel
  have f5 := S n6cfg (nx := n6x4) q4 e4 rfl
  have q5 : L n6T 5 n6d5 := (f5 n6d5 (U 64 85 [0x24834c3494910ce0c10c180109f0800803c02c749130b2070c16c10d40c10802800a508010614d2d02d33410c30400820041852474c94070430c1002080]) (by decide +kernel))
  have e5 : 4 = n6d5.length := by decide +kernel
  have f6 := S n6cfg (nx := n6x5) q5 e5 rfl
  have q6 : L n6T 6 n6d6 := (f6 n6d6 (U 8 170 [0xb3e659659410410410]) (by decide +kernel))
  exact lowSearch n6B q6 (by decide +kernel)
def n7T := 0x18a018a018a018a
def n7R : List Nat := [0,1,2,3]
def n7E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
theorem n7B : Bp n7T n7R n7E := by decide +kernel
def n7z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,4,[0,1,3],false),(0x9999,4,[0,2,3],false),(0xa5a5,5,[0,1,3],false)]
def n7Z : List SliceD := n7z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7Z_ok : GoodSlices n7R n7T n7Z :=
  (show GoodSlices n7R n7T n7z0 from zCons (mkMap (m := 0x4602) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n5B n5L (by decide +kernel)) (zNil)))))
def n7C := (BC (C 5 16777216 21 [0xd00043c00000800000400000000000]))
def n7X := cutIndex n7Z n7C
def n7t : Tabs := (n7C.flatten.map (mkCut true n7Z),[],[[]],[1,3,7,8],[0,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 5 4 12 n7X := mkDagCfgOf n7B n7tp (cutIndex_flat _ _) (by decide +kernel)
def n7w : Code := (J (J (V 405) (J (V 607) (J (V 56) (V 210)))) (J (J (J (J (V 152) (V 257)) (J (V 494) (V 623))) (V 273)) (J (V 334) (V 447))))
def n7d3 := F Wd 607 ((U 1024 51 [0x1bf655112625f6554e34838]).take 9)
def n7x3 := (B n7d3)
def n7d4 := F Wd 607 (Y n7w 623 1024 [0xa78eae3b15c77971d6])
def n7x4 := (B n7d4)
def n7d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 6 := by
  have f3 := S n7cfg (nx := B []) (nl := 0) (Z n7T 2) rfl rfl
  have q3 : L n7T 3 n7d3 := (f3 n7d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n7d3.length := by decide +kernel
  have f4 := S n7cfg (nx := n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4 := (f4 n7d4 (U 8 170 [0x21c0b0ad]) (by decide +kernel))
  have e4 : 4 = n7d4.length := by decide +kernel
  have f5 := S n7cfg (nx := n7x4) q4 e4 rfl
  have q5 : L n7T 5 n7d5 := (f5 n7d5 (U 16 128 [0x11110000000000658711110000]) (by decide +kernel))
  exact lowSearch n7B q5 (by decide +kernel)
def n8T := 0x2e2e2e2e2e2e2e2e
def n8R : List Nat := [0,1,2]
def n8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n8B : Bp n8T n8R n8E := by decide +kernel
def n8Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8Z_ok : GoodSlices n8R n8T n8Z :=
  zNil
def n8C := (BC [])
def n8X := cutIndex n8Z n8C
def n8t : Tabs := (n8C.flatten.map (mkCut true n8Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 0 4 4 n8X := mkDagCfgOf n8B n8tp (cutIndex_flat _ _) (by decide +kernel)
def n8d2 := F Wd 607 ((U 512 56 [0x6569d11]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 3 := by
  have f2 := S n8cfg (nx := B []) (nl := 0) (Z n8T 1) rfl rfl
  have q2 : L n8T 2 n8d2 := (f2 n8d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n8B q2 (by decide +kernel)
def n9T := 0x2e002e002e002e
def n9R : List Nat := [0,1,2,3]
def n9E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n9B : Bp n9T n9R n9E := by decide +kernel
def n9Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : GoodSlices n9R n9T n9Z :=
  zNil
def n9C := (BC [])
def n9X := cutIndex n9Z n9C
def n9t : Tabs := (n9C.flatten.map (mkCut true n9Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 0 4 12 n9X := mkDagCfgOf n9B n9tp (cutIndex_flat _ _) (by decide +kernel)
def n9d3 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 4 := by
  have f3 := S n9cfg (nx := B []) (nl := 0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3 := (f3 n9d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n9B q3 (by decide +kernel)
def n10T := 0x7f007f007f007f0
def n10R : List Nat := [0,1,2,3]
def n10E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,0,8)]
theorem n10B : Bp n10T n10R n10E := by decide +kernel
def n10z0 : List SliceD := [(0xaaaa,4,[2,1,3],false)]
def n10Z : List SliceD := n10z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10Z_ok : GoodSlices n10R n10T n10Z :=
  (show GoodSlices n10R n10T n10z0 from zCons (mkMap (m := 0x6241) n0B n0L (by decide +kernel)) (zNil))
def n10C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n10X := cutIndex n10Z n10C
def n10t : Tabs := (n10C.flatten.map (mkCut true n10Z),[],[],[4,5,6,7,8,9,10],[0,1,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 5 7 9 n10X := mkDagCfgOf n10B n10tp (cutIndex_flat _ _) (by decide +kernel)
def n10d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 5 := by
  have f4 := S n10cfg (nx := B []) (nl := 0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4 := (f4 n10d4 (U 8 170 [0x4688000000]) (by decide +kernel))
  exact lowSearch n10B q4 (by decide +kernel)
def n11T := 0x188018801880188
def n11R : List Nat := [0,1,2,3]
def n11E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n11B : Bp n11T n11R n11E := by decide +kernel
def n11z0 : List SliceD := [(0xf0f,5,[0,1,3],false),(0x9999,4,[0,2,3],false)]
def n11Z : List SliceD := n11z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11Z_ok : GoodSlices n11R n11T n11Z :=
  (show GoodSlices n11R n11T n11z0 from zCons (mkMap (m := 0x6042) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zNil)))
def n11C := (BC (C 12 8388608 22 [0x20008e400118800229000442000864001088002090004080000040008480010000000]))
def n11X := cutIndex n11Z n11C
def n11t : Tabs := (n11C.flatten.map (mkCut true n11Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 12 3 13 n11X := mkDagCfgOf n11B n11tp (cutIndex_flat _ _) (by decide +kernel)
def n11d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 6 := by
  have f5 := S n11cfg (nx := B []) (nl := 0) (Z n11T 4) rfl rfl
  have q5 : L n11T 5 n11d5 := (f5 n11d5 (U 16 128 [0xba9800000076540000003321]) (by decide +kernel))
  exact lowSearch n11B q5 (by decide +kernel)
def n12T := 0x1bdd00001bdd00
def n12R : List Nat := [0,1,2,3,4]
def n12E : List (Nat × Nat × Nat) := [(0,8,9),(1,9,11),(2,17,21),(3,0,8),(4,0,16)]
theorem n12B : Bp n12T n12R n12E := by decide +kernel
def n12z0 : List SliceD := [(0x5050505,4,[3,1,4],false),(0xaaaaaaaa,5,[3,4,1,2],false),(0x33333333,6,[4,2,3,0],false),(0xcccccccc,5,[3,0,2,4],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xf0f0f0f0,6,[3,1,0,4],false),(0xff00ff,4,[1,0,2,4],false),(0xffff0000,4,[1,0,2,3],false)]
def n12z1 : List SliceD := [(0x88888888,4,[3,2,4],false),(0xa5a5a5a5,6,[3,1,0,4],false),(0xa0a0a0a,4,[4,1,3],false),(0x50505050,4,[3,1,4],false),(0x3030303,4,[4,0,3],false),(0xc0c0c0c,4,[3,0,4],false),(0x30303030,4,[3,4,0],false),(0xcc33cc33,5,[0,2,1,4],false)]
def n12z2 : List SliceD := [(0xcccc3333,6,[0,3,2,1],false),(0xf0f00f0f,6,[3,1,0,2],false),(0xff0000,3,[1,0,2],false)]
def n12Z : List SliceD := (n12z0 ++ (n12z1 ++ n12z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12Z_ok : GoodSlices n12R n12T n12Z :=
  (zAppend (show GoodSlices n12R n12T n12z0 from zCons (mkMap (m := 0x62040) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x42871) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x26408) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x82615) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x86043) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x82146) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x90634) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x18634) n9B n9L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n12R n12T n12z1 from zCons (mkMap (m := 0x62411) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x82646) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x26051) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x62140) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x26004) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x62015) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x42106) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x86462) n10B n10L (by decide +kernel)) (zNil))))))))) (show GoodSlices n12R n12T n12z2 from zCons (mkMap (m := 0x84683) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x82846) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x10634) n8B n8L (by decide +kernel)) (zNil))))))
def n12C := (IC 64 (IC 32 (IC 16 (BC (C 16 134217728 18 [0x50000003400118400000110006b22000d444001a4880034000000020000012000000a00000380000018000007000000c000000400000])) (BC (C 16 134217728 18 [0x2a000c1100000028003306081640a000c9000000068003585000610c10cc6340010428003189000601a000c824001ad6000000d00023]))) (IC 16 (BC (C 16 67108864 19 [0x3821904e08146e400118500042e400114500047e4001085000401400117900041f0000015000635818d89206b6a5400189500061])) (BC (C 16 67108864 19 [0x5821d85608b6158221856062635821581608a6058225831000448400113100023840008e000000382311a206144382391a206a23])))) (IC 32 (IC 16 (BC (C 16 67108864 19 [0x582350d608543a40008c900069840011d608168540010d500042840008550004124001a0d000673400084a0826828205a1500040])) (BC (C 16 134217728 18 [0x8a000d10400180b04134150006882000ce58215a120000016085421200084281090c48002189000411200080040011c0800109608e43]))) (IC 16 (BC (C 16 67108864 19 [0x481a1ace08e4334001a340000038205a0d00043c00000090006254001ae900044240018ca08a63282258d50006a5821da5500069])) (IC 16 (BC (C 16 33554432 20 [0x9043b4c8211a5411e83208369504620c8201a640d2d1206a6b90343548219a2410ad0a08e4090413428235024102d120696b])) (BC (C 2 33554432 20 [0x140868520696a]))))))
def n12X := cutIndex n12Z n12C
def n12t : Tabs := (n12C.flatten.map (mkCut true n12Z),[],[[]],[8,10,11,12,14,15,16,17,19,20],[0,1,2,3,4,5,6,7,9,13,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 130 10 22 n12X := mkDagCfgOf n12B n12tp (cutIndex_flat _ _) (by decide +kernel)
def n12w : Code := (J (J (J (V 334) (J (J (J (J (V 387) (V 494)) (J (J (V 221) (V 268)) (J (V 479) (J (V 37) (V 160))))) (V 611)) (V 608))) (J (J (J (J (J (J (J (V 276) (V 381)) (J (V 407) (V 418))) (V 333)) (J (V 508) (J (J (V 458) (V 477)) (V 66)))) (V 610)) (V 607)) (J (J (J (J (V 271) (V 492)) (J (J (V 162) (V 249)) (J (V 461) (V 489)))) (J (J (V 105) (J (J (V 493) (V 17)) (V 157))) (J (J (V 218) (V 534)) (J (J (V 32) (V 46)) (J (V 56) (V 340)))))) (V 405)))) (J (J (J (J (V 609) (J (V 433) (J (J (J (V 367) (V 384)) (J (V 537) (V 570))) (J (V 121) (V 137))))) (V 623)) (V 447)) (J (J (V 273) (J (J (J (V 83) (J (J (V 96) (V 417)) (J (V 472) (V 503)))) (V 581)) (J (J (V 612) (J (V 518) (J (V 57) (V 253)))) (J (J (J (V 265) (V 457)) (J (V 459) (V 541))) (V 540))))) (V 549))))
def n12h : Code := (J (J (J (V 8) (V 1)) (J (J (J (J (J (V 22) (V 25)) (J (J (J (V 61) (V 84)) (V 21)) (J (V 27) (J (J (J (J (V 127) (V 128)) (V 40)) (V 26)) (V 18))))) (J (V 17) (J (V 5) (J (J (V 59) (V 63)) (J (J (V 74) (V 80)) (J (J (V 42) (V 46)) (J (V 49) (V 113)))))))) (J (V 52) (J (J (J (J (J (J (V 116) (V 123)) (J (V 124) (J (V 129) (V 41)))) (V 57)) (V 12)) (J (V 35) (J (V 62) (V 39)))) (V 24)))) (J (V 3) (J (J (V 29) (J (J (J (V 44) (J (V 64) (V 82))) (V 9)) (J (V 105) (V 108)))) (J (J (J (J (V 71) (V 75)) (V 10)) (J (V 11) (J (J (V 98) (V 23)) (J (V 28) (V 53))))) (J (V 14) (J (V 31) (V 32)))))))) (J (J (V 130) (V 6)) (J (J (V 0) (J (J (J (J (V 34) (J (J (V 55) (V 60)) (J (V 81) (V 87)))) (J (J (J (J (V 48) (V 50)) (J (V 88) (V 97))) (J (J (V 120) (J (V 43) (V 54))) (J (J (V 56) (V 67)) (J (V 68) (V 69))))) (J (J (J (J (V 76) (V 89)) (J (V 101) (V 104))) (J (J (V 106) (V 107)) (J (V 109) (V 110)))) (J (J (J (V 111) (V 112)) (J (V 115) (V 121))) (J (J (V 122) (J (V 47) (V 51))) (J (J (V 65) (V 66)) (J (V 77) (V 79)))))))) (J (J (V 33) (J (J (J (J (J (V 91) (V 93)) (J (V 94) (V 99))) (J (J (V 100) (V 102)) (J (V 114) (V 117)))) (V 20)) (J (V 78) (V 86)))) (J (V 7) (J (J (V 90) (J (J (J (V 118) (V 119)) (J (V 125) (V 126))) (V 95))) (V 70))))) (J (J (J (J (V 103) (J (V 16) (V 19))) (V 36)) (J (J (J (V 38) (V 45)) (J (V 72) (V 83))) (J (J (V 85) (V 96)) (V 13)))) (J (V 15) (J (J (V 30) (V 73)) (J (V 92) (J (V 37) (V 58)))))))) (J (V 4) (V 2)))))
def n12d3 := F Wd 607 ((U 1024 51 [0x895e55350f97e257a261895e6534dd97e257950f28a5f5391114c5097dec6fcea981ec6fc8010a5f7f1e06fe60781bf1083997d4e444290825f539110c811]).take 50)
def n12x3 := (B n12d3)
def n12d4_0 := F Wd 607 (Y n12w 623 1024 [0x1f789b60d4d779e41e506714e03a60832c4bce60665d31977da5ca9cc9774a58308342a420c76107db0833f2420c6a9084121e2585e031627ce03bb041b90ed56,0x4c587535cc54674569b3a2a5b3da60fa5b89b75e77406d35d150fbc4db0d66b818b0c66bd0854ddabbd73782b9ae062c299a062c219af4183f35e830726ba2a1,0x35ec20d9e86261a26bd283a6cf4a0cb12ebeee53ba0f381917380e9820cb12c5d7a0b09735e831226bc6ac54e73153cf1ad3678d4769cf1a96e2af3ba61fcd70,0x165a20dc6bba7343eb0521f573919ec20d9ec224cf431316])
def n12d4_1 := F Wd 607 (Y n12w 623 1024 [0x2724d7a0ce39aa88338a6bd68e6167b08fb9cf41f539ec2a624af78e092aa6bdc11e7a67d4e7a1a9b3d0c7c49357ddd32726beee5e77478d7a0c889a74668371,0xfdda21f57b90fabcc8cf7050b3eeea91275ee0806afcd2ec940eebeee84226bc6a33a2a683cd7a0d039afcd2ec9476ebd0023f26bd841a9abd8418f89af78ee9,0x7bbd379449ae88c41f044ceee7f70ac86bf7cb0d7de790f84a65de499573ba1])
def n12d4 := (n12d4_0 ++ n12d4_1)
def n12x4 := (I 64 (B n12d4_0) (B n12d4_1))
def n12d5_0 := F Wd 607 (Y n12w 623 1024 [0x96ce064bcf7441516cdc4ea704a72a3225c00461e0686c8781d207819b0781eb0781f8841b8879ba6c196179c0c5bdb3818b0de73818bbb670316e4c062ced56,0x13b57a0c4a907a6bd4436c1a9af798190fbd310fbdf60ff6b72fee24baeecbda583cf418ef3d07dbcf419f939419b0683d671cf418d539e8401aed3a20c3e8f1,0x1af78188f35e35ecf1af1e7a8996e2af78187735d15eceb74e8a9e35e19d15e3cf786b67a882d9ef07de3e26dd7bc31cf7bc8f6afcd78c2c9af41ddb3d06e4,0x3ef0312e6bfba0f3d06e2254d7bc0c499])
def n12d5_1 := F Wd 607 (Y n12w 623 1024 [0x7defb07de54e43d9a56d4ebbb2f6972e56a764a765d3ba934e59be63762bd2bcb9483cf41a1539e831de7a0fb79e8401afd2a20c3e8f12d9c0c962ebd062c4f9,0x35e35440ed35f9a831d66bd81031c66bc6a886bf65ea2106745510d7e95d4406bf611e57e80d95fa0932bf4c9b2bf65ea23c4b557e80c344d7a5e064baf7a621,0x49a9aecd4192d35ef0322e6baee87da58f1af407d06499ecbd064c3d4d78d4674543e8c43f974fcd4ec94ecbb2f6040f3d049951066d9e99367a7e4ca883d671,0x3eda83])
def n12d5_2 := F Wd 607 (Y n12w 623 1024 [0x1ad1c8cf7a167bd08f3de01892bdb53b35079e81de7a3b66d5eda8335e6bb35066a4d7a0ca69afee9e7bc1f7807de30c4d5fdd3cf7a93c95eda9d9a83cf7806d6,0x6f42cf7a1186af7863495e8342e6bc4a32bf65ea20c775ea20d079af128cafd97a883edd57e833ea6bd06744d7bc0e49af419c535ef033866bde0704d7f7435f,0xf2b53b253b2e9dd494783eb1921f6d4ecd4207de60a43ef2fd21feec083eaf921f57490fbcb9c86bbcb9487d412a3233b25e51673d4100167bc11393aeb77867,0x6be5d3bd534af9a95d8a9dd39a774a69dd19b2])
def n12d5_3 := F Wd 607 (Y n12w 623 1024 [0x1452fef972f6d125d631a5fdf34bbcf32f0f4d3fb6497f6cb9782669d6e9df29a788cd2afaee5e7743d9a5d774e62a886bf7041afd97a8d2c3e159a78466f03,0xcbac635cef5ccbbbd37b395a9ec57820afee5d628ae57ecbd47a639fdd18e57ecbd47bed95ff6b61affb881fbb9786265e1799574f10cd3c3f36d2f6cb72eb1,0x7fb])
def n12d5 := ((n12d5_0 ++ n12d5_1) ++ (n12d5_2 ++ n12d5_3))
def n12x5 := (I 128 (I 64 (B n12d5_0) (B n12d5_1)) (I 64 (B n12d5_2) (B n12d5_3)))
def n12d6_0 := F Wd 607 (Y n12w 623 1024 [0x56cdf8969d1e97bc125ef2a3203ef0011e7bc0d0d9cf781d267bc0cdb3de07ad9ef03f1cf41b8e7a0cb67374df03179ef037b55abde0607cd7897867bc0d80b9,0xd7b2f51e19ea3c0db75b1f783ef04195fb4f51e079ef034a73de062ded5ef03161bcd7bc0c5ddabde062dc95e831676af78182b35ef030526bfbb2f5052acdf,0xd7a10657ecbd441e7a3c4b57bc0c579af7818ad35fdd957e9d6cdf896951e97bc101e7bc0e933de066d9ef03d6cf781f8e7a0dc73d06585d7bc0c4a9af51e3e2,0x3ea32f4203cf419b67a0cd29cf41eb67a0c95971])
def n12d6_1 := F Wd 607 (Y n12w 623 1024 [0x2101936af7819a735fdd079ef0a434a6ab37ef06bf7819357bc7e4afeecabf69ea3c0f5abfba0c959aafda7a8f03f1aafd063d4d566e3e937b1f4eb74f128371,0x1cf7823127559bf78657ef030d5b1f783ef04195fb4f51e07495e831dd7bc0d029af12f04066bd07dbaf7819cb3559bf78657ef0324afeecabf69ea3c0f3de,0x69d974eea4d3b8d365eb7132f5b6997adaccabf4acdf5b37d11bf10df8d51e0ff7655fb4f51e081f7a041f797890fbcb9487de5ba43ef2ad232bf7a167bc1439,0x1fcd4ec94f62])
def n12d6_2 := F Wd 607 (Y n12w 623 1024 [0x1a1e8aa3d9ef4c73de18e7bdf6cacdc7d26f63fdcbdb4bfb5b97f7125d9a5d7743fdd3ac6a21f69618e64dc6f26e3493719c9b8aa7d2beb74fcba57e25395af03,0x7c6a1f1aa3c2ba2])
def n12d6 := (n12d6_0 ++ (n12d6_1 ++ n12d6_2))
def n12x6 := (I 64 (B n12d6_0) (I 64 (B n12d6_1) (B n12d6_2)))
def n12d7 := F Wd 607 (Y n12w 623 1024 [0x63e937b1f4eb74f12cbd4783ef04075ef03a4af781a0335ef0336af7819a535ef03d6af78192b35ef03f1af41b8d7a0cb57bc0c5d7bc0ded5ef03ab57bc0c0b9,0xff74359b])
def n12x7 := (B n12d7)
def n12d8 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 9 := by
  have f3 := S n12cfg (nx := B []) (nl := 0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3 := (f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 11 = n12d3.length := by decide +kernel
  have f4 := S n12cfg (nx := n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4 := (A (f4 n12d4_0 (U 256 64 [0x178687363685848322228222222222882283]) (by decide +kernel)) (f4 n12d4_1 (U 256 64 [0x1c1c263017321c1c3804043804048c2d178b8a89323017]) (by decide +kernel)))
  have e4 : 107 = n12d4.length := by decide +kernel
  have f5 := S n12cfg (nx := n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5 := (A (A (f5 n12d5_0 (U 256 64 [0x2256912322569022238501b2892306063c0206028c23b6238db58586222384233c87b0922322568f2322568ea78322239e829b820683068b23062306069a3c06,0x81d081d880b0b08d55f0b0b8704860e04040f2300230085040e040f929306060606060601010601238a06063c010601238806063c0106012322232286232223,0x60601010606010051515110060606060606060052521052044d2a27839d040c82161515969739a691081190085a8f084e0b8d1f8c208a940b08185f18890b95,0x101181516c20219ae0404080301010606aaad01010469a9aba2a904ac0e04080101060606010197a03a08390fa4a53b6ca2a43aa60006060101969fa2a30469,0xaf0408]) (by decide +kernel)) (f5 n12d5_1 (U 256 64 [0x14a0101010102022601010101010150012d018b9d080c088a18080c08891d080c0886040e0f043c003c00850e040f04b0b10606060606060606010184b3b404,0x40e0ec0040fb9ba3ede0202b6b801060606060606060101b5b70601060606060606905a088f4e088e1108067006060604066f04060606b38d24048cb4042401,0x3aaa34390f044b1d1b1bd7191b1b3aa934390f00bf0e040f04af00040e040f04a4343bebb6b50ebcbde004bbbd00de3d34bc3d0f3e34bb04ca3f0e04be0e0f04,0x6065806061d1d060419061b1dd750190402040ad604c102191b1d0206023e06061d1d2d5017090206023f06064b3f0206020206061902026106061d1dc1046e,0x4b20fc4042f2e04042e042e151533040fc53104043131041b1b0206020206063e7ccd3e040a020602020606c93f06391d1d0606063b06064b3b060606]) (by decide +kernel))) (A (f5 n12d5_2 (U 256 64 [0x5c1d1dd6041d601d5c5c4006060606041906060606080806063f063f47020602020606b9c7bbc83f6c0606610606061818060602020606020006065252135e6e,0x2d08085c080c0a04045f0403040202020606081134cb06063e0618183e0f34cf3d020202020606cecfbccc69043e0f083d085c041708d80a5c1818dc04186018,0x4470818d0081804d908dad008091dd71d491d041d484b041d081d08e7044b081d0908e5c904cd080a5fe706060606060606061d1d060601011108d23494d02d,0x1d1d1d1d1902be022d030866042c28040bd5045f0202020606bad3bdd40469060606060600060651515113675c1518181818dd18491804184847041808d1080a,0x2701c2080401014a083400c1032603081d1b49461d1d99e208aee108040802bf0204080304e201e916c3e21518181111180418181818161d1baee61d11111d04,0xe8030408040301340050080101c001]) (by decide +kernel)) (f5 n12d5_3 (U 256 64 [0x41508240fb3e404043030a8ea1717a1080f08c40f0606210606060606210435081504aceba60f04cae00fde2137041b08e324040437081b0408e902022c0202,0x60621060606060606626be8040198091c08040939da04094a0416dd010c0995e7084926260404080815154704dc1815181604dc06060449494904082404e435,0x606181801014e082c1a2c08084e1203082c6b04e81c4a0a260404b4e30f24c6df32320f08db081c1cc50f060606060606060608080416060606060606181806,0x3971010601010606110806069c3406060811060634ec041106110406060601063b013b470606010601013bd95a08031a2708085a5b2708270606010658011601,0x6061818010639010606]) (by decide +kernel))))
  have e5 : 237 = n12d5.length := by decide +kernel
  have f6 := S n12cfg (nx := n12x5) q5 e5 rfl
  have q6 : L n12T 6 n12d6 := (A (f6 n12d6_0 (Y n12h 130 512 [0x3186a244c479890318652e6a1895af1b6a622f722e4ffdadfe7ff699ffcfb0f67bff77ff6f6f3ff33ffb4eda676db6c2764b6da5ffdbe7699ffdffff74b8b93f,0xa2485c96ffffb6cdf81702d2c62d49d5a50c886293311042e7db248da3605ad2d0585a1cad2d0585f568b2923d5d4115aa16175066f575086a1494b29712a68b,0x53c7fcaed5012bffbeff0bc79df3c57e8728928829a29929829b2a225656a32bc57fc9a2fc992ef9f38330ee5656ecad385d147d6bfc2fc2d187ffab469ff471,0x61c6706913dd2c2f224095af3b9511223c95af1b6a821290d1c4ad78db5390fbff9494694f15e2b01bff8c14614e96e7ff9122ca60877606d1fe6228fdff4e9f,0x19d44a9f927fc8569f3f243d95c792c31292a302fe7fc9fffe9a31c47f24912854a6e26e791264ad794868047ae40bf9ff2492264cbafe1c9224895af26c87991,0x1a9354d9b6b1b36ca3362cddfffb5bd4aff9f61ecf7feeffed1bc79fdfffb55e7e67ff3ec3d9effddffdfdbce1fda96364857229495a84c521b0f65724780a0,0x64b24922bca372d860011a30218dec5acc366e6b8b6c13fa10a5216b30b48cdcd716d726842ac2eed6696899a9b0832ab3dd6b38b40bf68236db6db5566bd561,0x15cb37eaeb64b6db55c6a376dacd16d30004804ad90cfc48da37e2346ed2419bb87061d1b08da377b0af1183ff13e3ffd3d22b1917bf1281d00bf576b76236c,0x15d98ba22eb69add9625fdda04012fee2ccda06a01a5b983fbfec0b440201fdff600004965925b2410253fb9162601a5c18b630e2d4aa4ae58496056862d4c591,0xcdb50cd4dbf314ff318bbe7ce0cc3bb9b6119b779b5f976ed807c4cccde23333339d9ff5f1330eeaa2e03b9e26666686672596496c91ba373c7916262c0af0c,0x68469ad1335361b16c14d186b40bb75b1fbac8b2c42cb36b3cb8673157a6b228fdfb66ed6b1b36c83376ffd855e9d451376bbd4394494416316296216396999b,0xd052ffffffffffd8c672cfefdb6b38a50d6f7eddbadacd293337354fc7ac5a52e49249246291cb94e5b52466e698e5c53abe2ec611c6b48cdcd716d92fb16c3,0x17777777f17777cf9f3e7cf9f3e77cfbfedb6b552953feffd77b40b1ab53a3fedb6999cffbff5ded02d6afdc3a76b54d9b4b1b2c9bb36c932577b44ddb682af7a,0x2e3336c5256992f9d745d4e52f9cc2c88374130dd2e63442fcfd482fcefceee8e5f9eb9f9885305bc5ba5f3e7cf9df3e77cf9f3e7cf9f3e7cf9f3e3337e977,0xbe7cf9f3be37c6eddddddddddbb9b9be7cf9f26895b18cdb18a68b90b8ca9be5f3be7711737013061c24378b9cbba31fe7fe7fe7a29fefea599efe6294c9721,0x1af5e366ab753a5d87e17c2b613bc2b09e46ff838e84d96ef032f0a3cf09de15b615af0affdb61514eb5ed8f3d7af0b35eb1ca6cb9cb9899999999be77cf9f3e,0x5de6865e4e738e739de11c739ce9e2ef32dcb7e779d6c78e7d9d4e799ae7423bfd88361b881871383671c739ced6706ceb69d6dffb6bbdaf630ad3ad56ed38e,0x6ffdb7fdd86d7aef73615779b52a1f069d6bf5b4935fabd76bafd63a5f8eff789abf27578509ce8472491c71c71d08e62]) (by decide +kernel)) (A (f6 n12d6_1 (Y n12h 130 512 [0x1f3bffceb632fedbfb6ed38e85fef5309edb6c2b08e847084ed96ef0a13bd38bc28f39dfef4275ee11c73db6d3a9d1e398bd736277ace39ce7f5d30c7c9deb38e,0x2efc3efb3fe97a47bffeffb6387fbffefffd771f85fefeef03e77fa5e17bffbffad8f1feffbff7efc2fff8569dfe1e1377bfbdb1e7ffbff7ebb4fc2ff7f7f54b,0x6a065a3ae813b733aa044db7616e776599549c18cf2d95e5b0148e1e705658dcf240504ea386730de32e3fed2d3e1dd81b74c9b98d3d33ffefffd7d1f7c9ff7f,0x16ff6acd599999999f27bbfe44a8417bff5da725ffbbcbabbcba0c725d33ff8293aae26674cccccdbfdab3566663333782172cba0a8204f6b87813b82704e0a02,0x1792c84149d4b6da768007fdb6db2538ddb6117ffefffd7d1fb97ff77f77fdaaf57fc24fc1cb7c8713fc8affd771b97ff7775eeee851b9557faaa9554ab95c94a,0x1e8175686c2b32cc4a4cf7f3bc80de65a81c9c9862573f5b6ffdb6d74ba7699dacd3b2d91290ab100b3e48048ef23c6821cb6556e70d4b7aea752596465ab7247,0x3feeddd76ee2c5b555feaaa555369b4a3ff3a674cccccccccdf65daa267fe245c050d09efe0dc4486e8af57aeba8790df5687ba7df52421beba77eba9d544c7,0x4e07007011f2707381ceed601c0002a640701ddde4b6db7cba00925f95ded02d6af4fc7ffdfffafc3edaff77eeffed57abfe287d5d63e2450d454dffaf02da,0x21e70f3c3cf43a03a02467a0fd0e9de3240007403580e03bbbd96c9150ccecf920123bc8f1a1c3969cb4ce496344e4924b4b6415018f18e98f3c79e3cf1e7871,0xfe37ff173e3ced0004804bfed33aaf1bc6eab3c6ccc5a8bb87061f1b18de36fb0aaacc460ff4f48acc43eeab50393a301c7eaed6eca59254264464243ce1e7,0xff8f1ff6c24fc20ffc9cfc1a3f8916e13cbbff52117f814048456047fe0d583528340884407f8a050044220000121073263123fee127967fd3dfff7fffed829,0x115ab7d655528ed1fff7ffebfbffb77b77fdadf228a1f899ff939f931711d75d96c91acf920123bc8d1a29501c92db6497e577b40b5ab9d333fa7fff7ffea5e22,0x17792346696c90cce4338719665a524a5b96c0499a2f4d08c0ee198fcd8000dfdecb644a70d59f240247792d92348c70e5b0480478f0e4e29c525b6c92fcaef68,0x20ba49dfaeba4baebaeba05d383ff999fe9e6730e721e3049c7eae7606e62f12eddcc499c5f1a1981ddd25c076d71333556d717b33319999f9999db259f24024,0x36496c925b25b238cee59b6dceecb72a7eeac19adc5b152e4bf570f5865a8187eae77552bb2a8b531d07f93cd4bd1756cc4f4efd75302fd4601ea38204e09fa,0x5e5b246919a348a82038714a534fb3e496c9040f1e47696c90e433870ce7d9f24b6482078f095723c768d2d824820870091b67efdffffb7fedffb5c8772ec6d1,0x2ccf23dce1c77540dacccdf6566a60c294ca5e9ff9e16799b9664838702d849216cd8e3347ecdc002ffcffffb68a1ebdb6bf6d7157603a2813ecf925b24103c,0x9da66a313c344ce499bccbb70ec3d48b877512ca67ed9e565d4ab4cccfeca674cd460330cf89c38925795e41c00e9380933b3d141802fcb401692fdcf76819c1,0x266cd33f2208f42eddd45c38761dd50a94cead2eca673b4e5f333]) (by decide +kernel)) (f6 n12d6_2 (Y n12h 130 512 [0x16754a0b3338d04bf71e3d4f73871dd572d6b4becccd69830a5328ffc7cfcfac7f4f580a832cc1cf36919d10120e9387001e41248f267ed9edb3cc0145000b51,0xffda7e7fe3c2bd4a537fd9f2fbfbff9efcf697aa5ffda7e7ffededff6f9ffbfbfff8b403e47cbfecf97dfdffcf7e7b4bff97ff6b7fb9cf1e006ff7fa0976eb09,0xb100c4fd21db13c967c91fdffcf7e7bffb5bdbfdfdfcf97e7fe3c7ff8b4092cf923fbff9efcf7ff6b7fb9f9fff9f9ffda67259f247f7ff3df9effed6f6fff6f6,0x178f6830147e90989416e33a96c9649607e92478f6732b063f480c4a256d32aa634ca88d14d10bbbbb76eebe5dbb22dc8b722dc8b722dc8b76201880620c41880,0x1af4e36206d4a184254d212a9530d74a685ddbb76ee945db50a8cd2cd20bbbfbcfef3fbcfef3fbcfef3d10a214405101440510144fe21dd13db258fd2c5e7e924,0x104f68279202809c3dd02e8027f5d58f56d50f4efd74d7ebe9486c07d745d5ec175d38b62ddbd75233ebea49d4e83dd09eb5ae79ac6db4935dde066d78017a797,0x36dbb6cb2dbb063415af5ef56debaead7776a9b6b86d15d5aebac10daf012f5b2f5eb26c44da943484ab442552ab1ae94d4bbd6482b6ae413827529b0972cb,0x11701701701701706ac5c00b985cd23d7b5aeff5b5c37fadb2cfeb0a3415af5ed84c58dead4a8fe911b6036bd7b6bc6bdb658f682b682b7ab43879c15af5edae9,0x23b43b40ebed01da6ed35963d8a4bb5db171db1764292e35ad19a333319db252715e4cce1999999999b60a98d8cd88a4d586ac06ac049ab0cccccc2e6666666,0xf7775a09ca2ad53333452a294723929525963eb724b649dd3bace61ca45c18b42a8a8e53cab6c9539b31b2948eb07580758091d63b4ccccccccccccdda1da1da,0x9da765870e3e0c6ad76ecccccce3b776e31a8ab54666714a8a8d4695259605a9925aeb3fca48ee3bb6991a9178632ad5151ad6b2c68d1ee4e56f77733334]) (by decide +kernel))))
  have e6 : 155 = n12d6.length := by decide +kernel
  have f7 := S n12cfg (nx := n12x6) q6 e6 rfl
  have q7 : L n12T 7 n12d7 := (f7 n12d7 (Y n12h 130 512 [0x4f71cdb68c912f023c9c348112ffd48deff028091bd55fe997532d541bc6f0411333f028083274c1bc60183067ef9347bf0d1ed6007f64e0de3dfb86f60fe00,0x1441439a963e9331144affd797a2f2f26095c461ff36e1b6953178acad791a7fd1c6214a50c5e4492b2b5e5e36d165244db9e4b1fae4998d617979e3274b92b,0x29f2852a22a1295ec5ec0bd8095ec2bc4af12bc4af10bddec180a4261404cccc0317b300c051930ff2008310019980c9c5edef6d600edb80c22c5807000431,0x6cd4d59a9a5a99baad36f1778b599b35373734ae36abcd4f9591b34aa337373535c5ab0ac0f175cb136796868ac9d3666deb589a9a7ac9c2d5f8b14d3a4e84f1,0x2e9300bb5b264c993c3cb2777776e964ec993aa8a24ae8ae4a9d4ea753983060c1ae085d93785964ec993b264f0e2c9dddddad932431441439ab435626aaccdd,0x5bb6cddb66666666518300c051835c170ee6031999b33b4b3341cb333b0b333f4b33066676663337665594516316095e9762975e1761975f94988525f1498452,0xb35962f0bdbdcdd3b9b9945e335bdb67ed9999a33332ad5452a294eea52999999d66b4841ad1da3586668c9d99a33306386cd1585165925905270e0380938666,0x139db73339172c6670ccd5a51859859657a5db9fb9b9fb9b99a5dbae26666666666edb3333294a5294a5294eea53333299d99d25999fc59983333b33333063636,0x98336f93338013336b06666c9ccccdcccd8cccccecb17c55bb5d88ec34cab7156aa29502b6ad833b5a44d404cccce1999999999ba0d390934e038d60cce32733,0x133309718060c370d1214688671ac00f19384b8470d183c002b8a34b5cb58afc86c06dd80dbb0d821b0a5294a52940361b08226666666666d5266666666a333,0x10fb7d83301c84cda44c18061f660180e3260ccda840102200019387dbbedac01db7018460b00e001658925d68100492e8ab7d2e7a5aa04b92e0d5276807006f1,0x4cd524ccddc4ccd939999b58336edb333333376d99998d8ccccdc64cd464ccccd765cccccccccccccd8cd5e51c5c45c2527d87d80fb0127d85556aaad555aaab,0xbeb71a3192cf52f2b9f9fab9ac6d7098a12f430e29ca9885298e18d9379912b9725f9fababb5b641781d6d605245e25e05805c3bb0eec3c8b8334213337793,0x54a50f5fac1a0c99999999999b78999999999a8cccd626a4cc7c17b9b34b13579266304bf5b5d5d2baba1a5fa3c6bae15cca185df84659b75b9adbd8c69db541,0x2ccccccccccddb6666665294a3666360ca5294a53ba94cccca6334c933380935914a18197a1306c23eb1eb76191b99999b5983f5bb1103eb0a5294c66666e6a,0x8899b6eb389b19f9ff6cdcd5feaaa5516ddb60cccccfdc84cea90999d3333333333664d166682165994a98297b167661976e7ee6e7666660cfdcdd112edcddb,0x59d9bdbdad83314bfff7375ee6e8a17acccccdfdb66bdb666acccc6cde7e195feaaa55529dd4a53333318f5b1a7e7efa36ffd646e67e7ed660d886dbff762bb,0x6b40b44b33cbfb7f6dd45e44cc3ff22b22829b3dfdfd3cda2db26d923cfdcc5ce4394b5cffb88d511819b3cba3fdfd3d3d226497899133fadcd6f6f7d9b7feb2,0x164d6c99a5e285ddddd945e225db052899499327770164d329440a4e93c8ba58af7ad0cd55a1a963ef82f735931cbff1efdfdae784f318ff7fcf4f59e9e8a9fe,0x2c9d93c48b25a94c18a9869]) (by decide +kernel))
  have e7 : 21 = n12d7.length := by decide +kernel
  have f8 := S n12cfg (nx := n12x7) q7 e7 rfl
  have q8 : L n12T 8 n12d8 := (f8 n12d8 (U 256 64 [0x858395908705070507070507079605078a0d940d890d920d070505078c82938e8b84918d0786050507070d888f0d]) (by decide +kernel))
  exact lowSearch n12B q8 (by decide +kernel)
def n13T := 0x1e1e1e1e1e1e1e1e
def n13R : List Nat := [0,1,2]
def n13E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n13B : Bp n13T n13R n13E := by decide +kernel
def n13Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13Z_ok : GoodSlices n13R n13T n13Z :=
  zNil
def n13C := (BC [])
def n13X := cutIndex n13Z n13C
def n13t : Tabs := (n13C.flatten.map (mkCut true n13Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13tp : TabsP true n13R n13T n13t :=
  mkTabsP (cutsGood n13Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13cfg : Cf n13R n13T n13E n13t 0 4 4 n13X := mkDagCfgOf n13B n13tp (cutIndex_flat _ _) (by decide +kernel)
def n13w : Code := (J (J (V 387) (J (V 273) (V 334))) (J (J (V 607) (J (V 137) (V 623))) (V 405)))
def n13d1 := F Wd 607 ((U 512 56 [0x32b83]).take 2)
def n13x1 := (B n13d1)
def n13d2 := F Wd 607 (Y n13w 623 1024 [0x70e23e5])
def n13x2 := (B n13d2)
def n13d3 := F Wd 607 ((U 512 56 [0x6569d11]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13L : Lo n13R n13T 4 := by
  have f1 := S n13cfg (nx := B []) (nl := 0) (Z n13T 0) rfl rfl
  have q1 : L n13T 1 n13d1 := (f1 n13d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n13d1.length := by decide +kernel
  have f2 := S n13cfg (nx := n13x1) q1 e1 rfl
  have q2 : L n13T 2 n13d2 := (f2 n13d2 (U 2 512 [0x0]) (by decide +kernel))
  have e2 : 3 = n13d2.length := by decide +kernel
  have f3 := S n13cfg (nx := n13x2) q2 e2 rfl
  have q3 : L n13T 3 n13d3 := (f3 n13d3 (U 8 170 [0x30a1]) (by decide +kernel))
  exact lowSearch n13B q3 (by decide +kernel)
def n14T := 0x2fe02fe02fe02fe
def n14R : List Nat := [0,1,2,3]
def n14E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n14B : Bp n14T n14R n14E := by decide +kernel
def n14z0 : List SliceD := [(0x3333,3,[0,2,3],false)]
def n14Z : List SliceD := n14z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14Z_ok : GoodSlices n14R n14T n14Z :=
  (show GoodSlices n14R n14T n14z0 from zCons (mkMap (m := 0x6402) n8B n8L (by decide +kernel)) (zNil))
def n14C := (BC (C 1 2 512 [0x0]))
def n14X := cutIndex n14Z n14C
def n14t : Tabs := (n14C.flatten.map (mkCut true n14Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 8 8 n14X := mkDagCfgOf n14B n14tp (cutIndex_flat _ _) (by decide +kernel)
def n14d3 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 4 := by
  have f3 := S n14cfg (nx := B []) (nl := 0) (Z n14T 2) rfl rfl
  have q3 : L n14T 3 n14d3 := (f3 n14d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n14B q3 (by decide +kernel)
def n15T := 0x2fe000002fe
def n15R : List Nat := [0,1,2,3,4]
def n15E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10),(4,1,17)]
theorem n15B : Bp n15T n15R n15E := by decide +kernel
def n15z0 : List SliceD := [(0x33333333,4,[0,2,3,4],false)]
def n15Z : List SliceD := n15z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15Z_ok : GoodSlices n15R n15T n15Z :=
  (show GoodSlices n15R n15T n15z0 from zCons (mkMap (m := 0x86402) n9B n9L (by decide +kernel)) (zNil))
def n15C := (BC (C 1 2 512 [0x0]))
def n15X := cutIndex n15Z n15C
def n15t : Tabs := (n15C.flatten.map (mkCut true n15Z),[],[],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15tp : TabsP true n15R n15T n15t :=
  mkTabsP (cutsGood n15Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15cfg : Cf n15R n15T n15E n15t 1 8 24 n15X := mkDagCfgOf n15B n15tp (cutIndex_flat _ _) (by decide +kernel)
def n15d4 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15L : Lo n15R n15T 5 := by
  have f4 := S n15cfg (nx := B []) (nl := 0) (Z n15T 3) rfl rfl
  have q4 : L n15T 4 n15d4 := (f4 n15d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n15B q4 (by decide +kernel)
def n16T := 0x1616161616161616
def n16R : List Nat := [0,1,2]
def n16E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n16B : Bp n16T n16R n16E := by decide +kernel
def n16Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16Z_ok : GoodSlices n16R n16T n16Z :=
  zNil
def n16C := (BC [])
def n16X := cutIndex n16Z n16C
def n16t : Tabs := (n16C.flatten.map (mkCut true n16Z),[],[[],[1],[0],[0,1],[1,0,1],[1,0]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16tp : TabsP true n16R n16T n16t :=
  mkTabsP (cutsGood n16Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16cfg : Cf n16R n16T n16E n16t 0 3 5 n16X := mkDagCfgOf n16B n16tp (cutIndex_flat _ _) (by decide +kernel)
def n16w : Code := (J (J (J (J (J (V 420) (J (V 103) (V 165))) (J (J (V 256) (V 374)) (J (V 610) (J (V 97) (V 114))))) (J (J (J (J (V 137) (V 184)) (J (V 237) (V 243))) (J (J (V 249) (V 284)) (J (V 318) (V 347)))) (V 609))) (J (V 273) (V 607))) (J (J (J (J (V 422) (J (J (V 432) (V 623)) (V 105))) (V 608)) (V 334)) (J (J (J (J (V 146) (V 239)) (V 427)) (J (J (V 319) (V 373)) (V 387))) (V 405))))
def n16d1 := F Wd 607 ((U 1024 51 [0x6ad7597d3e4465f29492]).take 8)
def n16x1 := (B n16d1)
def n16d2 := F Wd 607 (Y n16w 623 1024 [0x19877a75e0d133ae419eac1a46067dc7a7970b586f666587bd13d2e3bed0])
def n16x2 := (B n16d2)
def n16d3 := F Wd 607 (Y n16w 623 1024 [0x330e0308fcfbcf5d9f6a2dea237ab26fb9fbc031ea8f7a926f67d2e7d41ef578df7642c7aa7d2935449f4263bd486f538])
def n16x3 := (B n16d3)
def n16d4 := F Wd 607 (Y n16w 623 1024 [0x7eeadea8f7ab1])
def n16x4 := (B n16d4)
def n16d5 := F Wd 607 ((U 512 56 [0x6569d11]).take 3)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16L : Lo n16R n16T 6 := by
  have f1 := S n16cfg (nx := B []) (nl := 0) (Z n16T 0) rfl rfl
  have q1 : L n16T 1 n16d1 := (f1 n16d1 (U 2 512 []) (by decide +kernel))
  have e1 : 3 = n16d1.length := by decide +kernel
  have f2 := S n16cfg (nx := n16x1) q1 e1 rfl
  have q2 : L n16T 2 n16d2 := (f2 n16d2 (U 16 128 [0xe82e8e00287ed]) (by decide +kernel))
  have e2 : 17 = n16d2.length := by decide +kernel
  have f3 := S n16cfg (nx := n16x2) q2 e2 rfl
  have q3 : L n16T 3 n16d3 := (f3 n16d3 (U 128 73 [0x62c1441a93a704f881a28d8c3b16447014e8899724fdb1321a9311206484c101bf002cc82322d401241000c]) (by decide +kernel))
  have e3 : 25 = n16d3.length := by decide +kernel
  have f4 := S n16cfg (nx := n16x3) q3 e3 rfl
  have q4 : L n16T 4 n16d4 := (f4 n16d4 (U 128 73 [0xc820b7672c4f9e0f8e8d0a27c8411f3ce90823f7eddc04bf81c3284f3c773830c101075c1ae008a05304]) (by decide +kernel))
  have e4 : 3 = n16d4.length := by decide +kernel
  have f5 := S n16cfg (nx := n16x4) q4 e4 rfl
  have q5 : L n16T 5 n16d5 := (f5 n16d5 (U 16 128 [0xf6bac0549321]) (by decide +kernel))
  exact lowSearch n16B q5 (by decide +kernel)
def n17T := 0x35a035a035a035a
def n17R : List Nat := [0,1,2,3]
def n17E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
theorem n17B : Bp n17T n17R n17E := by decide +kernel
def n17z0 : List SliceD := [(0x5555,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xf0f,3,[0,3,1],false),(0x9999,6,[0,2,3],false)]
def n17Z : List SliceD := n17z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17Z_ok : GoodSlices n17R n17T n17Z :=
  (show GoodSlices n17R n17T n17z0 from zCons (mkMap (m := 0x6240) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6412) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n16B n16L (by decide +kernel)) (zNil))))))
def n17C := (BC (C 7 33554432 20 [0x440011e20008a4000008800208000001000000c00000]))
def n17X := cutIndex n17Z n17C
def n17t : Tabs := (n17C.flatten.map (mkCut true n17Z),[],[],[1,3,4,6,8,9],[0,2,5,7,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 7 6 10 n17X := mkDagCfgOf n17B n17tp (cutIndex_flat _ _) (by decide +kernel)
def n17d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 6 := by
  have f5 := S n17cfg (nx := B []) (nl := 0) (Z n17T 4) rfl rfl
  have q5 : L n17T 5 n17d5 := (f5 n17d5 (U 8 170 [0x30a092611092124d2090249]) (by decide +kernel))
  exact lowSearch n17B q5 (by decide +kernel)
def n18T := 0x1ee01ee01ee01ee
def n18R : List Nat := [0,1,2,3]
def n18E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n18B : Bp n18T n18R n18E := by decide +kernel
def n18z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n18Z : List SliceD := n18z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18Z_ok : GoodSlices n18R n18T n18Z :=
  (show GoodSlices n18R n18T n18z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zNil))
def n18C := (BC (C 5 2097152 24 [0x1000478002240008e0004200000]))
def n18X := cutIndex n18Z n18C
def n18t : Tabs := (n18C.flatten.map (mkCut true n18Z),[],[],[1,2,3,5,6,7,8],[0,4,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 5 7 9 n18X := mkDagCfgOf n18B n18tp (cutIndex_flat _ _) (by decide +kernel)
def n18d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 5 := by
  have f4 := S n18cfg (nx := B []) (nl := 0) (Z n18T 3) rfl rfl
  have q4 : L n18T 4 n18d4 := (f4 n18d4 (U 8 170 [0x11a200000]) (by decide +kernel))
  exact lowSearch n18B q4 (by decide +kernel)
def n19T := 0x2ce02ce02ce02ce
def n19R : List Nat := [0,1,2,3]
def n19E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n19B : Bp n19T n19R n19E := by decide +kernel
def n19z0 : List SliceD := [(0xaaaa,3,[2,1,3],false)]
def n19Z : List SliceD := n19z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19Z_ok : GoodSlices n19R n19T n19Z :=
  (show GoodSlices n19R n19T n19z0 from zCons (mkMap (m := 0x6341) n8B n8L (by decide +kernel)) (zNil))
def n19C := (BC (C 1 2 512 [0x0]))
def n19X := cutIndex n19Z n19C
def n19t : Tabs := (n19C.flatten.map (mkCut true n19Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 1 6 10 n19X := mkDagCfgOf n19B n19tp (cutIndex_flat _ _) (by decide +kernel)
def n19d3 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 4 := by
  have f3 := S n19cfg (nx := B []) (nl := 0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3 := (f3 n19d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n19B q3 (by decide +kernel)
def n20T := 0x1ac01ac01ac01ac
def n20R : List Nat := [0,1,2,3]
def n20E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem n20B : Bp n20T n20R n20E := by decide +kernel
def n20z0 : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,5,[0,2,3],false),(0xf0f,4,[1,0,3],false),(0xff,3,[1,2,0],false),(0x9999,4,[0,2,3],false)]
def n20Z : List SliceD := n20z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : GoodSlices n20R n20T n20Z :=
  (show GoodSlices n20R n20T n20z0 from zCons (mkMap (m := 0x4620) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x427) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zNil))))))
def n20C := (IC 16 (BC (C 16 33554432 20 [0x1022a094000892000425000433033a0940010420008b000000480023c400084a000424000004000003000000000000100041])) (BC (C 5 8388608 22 [0x100046c0c68b40011680023a04145])))
def n20X := cutIndex n20Z n20C
def n20t : Tabs := (n20C.flatten.map (mkCut true n20Z),[],[[]],[2,3,5,7,8],[0,1,4,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 21 5 11 n20X := mkDagCfgOf n20B n20tp (cutIndex_flat _ _) (by decide +kernel)
def n20w : Code := (J (J (J (J (J (J (J (V 115) (V 119)) (J (V 217) (V 294))) (J (J (V 428) (V 432)) (J (V 547) (V 623)))) (V 540)) (V 607)) (J (V 405) (J (V 608) (V 334)))) (J (J (V 427) (J (J (V 422) (J (V 82) (V 423))) (J (J (V 611) (V 216)) (J (V 494) (V 610))))) (J (J (J (J (J (V 81) (V 99)) (J (V 206) (V 210))) (J (J (V 265) (V 415)) (J (V 544) (V 609)))) (V 273)) (V 447))))
def n20d2 := F Wd 607 ((U 1024 51 [0x1ab69cd897dab36052]).take 7)
def n20x2 := (B n20d2)
def n20d3 := F Wd 607 (Y n20w 623 1024 [0xbbc967205467cb41d5b9a77239273948247bcb7376ce4a8e41b6570d59cd83])
def n20x3 := (B n20d3)
def n20d4 := F Wd 607 (Y n20w 623 1024 [0xbbcaba472dc95981aeff7d03cf9d53472f367fdf4d7375d82e475c4e41bd7375d76ce55e39cab473aeb8139570e72ad59d7583])
def n20x4 := (B n20d4)
def n20d5 := F Wd 607 (Y n20w 623 1024 [0x3ca6835dfef2aeb9d75e39d7580])
def n20x5 := (B n20d5)
def n20d6 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 7 := by
  have f2 := S n20cfg (nx := B []) (nl := 0) (Z n20T 1) rfl rfl
  have q2 : L n20T 2 n20d2 := (f2 n20d2 (U 16 128 [0xf]) (by decide +kernel))
  have e2 : 2 = n20d2.length := by decide +kernel
  have f3 := S n20cfg (nx := n20x2) q2 e2 rfl
  have q3 : L n20T 3 n20d3 := (f3 n20d3 (U 32 102 [0x3d9e73d6cf3c1f5]) (by decide +kernel))
  have e3 : 14 = n20d3.length := by decide +kernel
  have f4 := S n20cfg (nx := n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4 := (f4 n20d4 (U 64 85 [0x28830c41177da6d981d3cf5601800226000c045c00382238d7c31008422601de1c27476c11c76874c91d92491c37981802d64965c40d5]) (by decide +kernel))
  have e4 : 21 = n20d4.length := by decide +kernel
  have f5 := S n20cfg (nx := n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5 := (f5 n20d5 (U 64 85 [0x180e10ca20a10a942082042041a412825610838810452051030e70c50690c10c104131a0810821c10820c28021023020420830820c35020820c21024420427c2,0x5d69a30c30e80c31030da0250190240030c09c30030c20820c20d21121030e80d271d6c18417812490e2041]) (by decide +kernel))
  have e5 : 6 = n20d5.length := by decide +kernel
  have f6 := S n20cfg (nx := n20x5) q5 e5 rfl
  have q6 : L n20T 6 n20d6 := (f6 n20d6 (U 32 102 [0x2a3c8c842106426883b0701186e120481]) (by decide +kernel))
  exact lowSearch n20B q6 (by decide +kernel)
def n21T := 0x3dc03dc03dc03dc
def n21R : List Nat := [0,1,2,3]
def n21E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n21B : Bp n21T n21R n21E := by decide +kernel
def n21z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[3,0,2],false),(0xa5a5,4,[1,0,3],false)]
def n21Z : List SliceD := n21z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21Z_ok : GoodSlices n21R n21T n21Z :=
  (show GoodSlices n21R n21T n21z0 from zCons (mkMap (m := 0x6420) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6421) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2604) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6424) n0B n0L (by decide +kernel)) (zNil)))))
def n21C := (BC (C 7 16777216 21 [0x500047c00000606144500044000000800000400000]))
def n21X := cutIndex n21Z n21C
def n21t : Tabs := (n21C.flatten.map (mkCut true n21Z),[],[[]],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 7 7 9 n21X := mkDagCfgOf n21B n21tp (cutIndex_flat _ _) (by decide +kernel)
def n21w : Code := (J (J (V 405) (V 447)) (J (J (V 334) (J (J (V 76) (V 115)) (J (V 391) (V 425)))) (J (V 273) (J (J (V 540) (V 609)) (J (V 623) (V 607))))))
def n21d3 := F Wd 607 ((U 512 56 [0xdfea72b11]).take 4)
def n21x3 := (B n21d3)
def n21d4 := F Wd 607 (Y n21w 623 1024 [0x278bc34bfc175fc165])
def n21x4 := (B n21d4)
def n21d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 6 := by
  have f3 := S n21cfg (nx := B []) (nl := 0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3 := (f3 n21d3 (U 8 170 [0x4]) (by decide +kernel))
  have e3 : 1 = n21d3.length := by decide +kernel
  have f4 := S n21cfg (nx := n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4 := (f4 n21d4 (U 8 170 [0x14f686a02]) (by decide +kernel))
  have e4 : 4 = n21d4.length := by decide +kernel
  have f5 := S n21cfg (nx := n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5 := (f5 n21d5 (U 16 128 [0x87a91111111111020000000020010000]) (by decide +kernel))
  exact lowSearch n21B q5 (by decide +kernel)
def n22T := 0x7eef00007eef0
def n22R : List Nat := [0,1,2,3,4]
def n22E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9),(4,0,16)]
theorem n22B : Bp n22T n22R n22E := by decide +kernel
def n22z0 : List SliceD := [(0x55555555,6,[2,1,4,3],false),(0xaaaaaaaa,5,[2,3,1,4],false),(0x33333333,6,[2,0,4,3],false),(0xcccccccc,5,[2,3,0,4],false),(0xf0f0f0f,7,[0,1,3,4],false),(0xff00ff,5,[0,1,2,4],false),(0xffff,4,[0,3,1,2],true),(0x99999999,7,[0,2,3,4],false)]
def n22z1 : List SliceD := [(0x11111111,4,[2,4,3],false),(0x22222222,4,[2,3,4],false),(0x44444444,4,[2,3,4],false),(0x5050505,4,[4,1,3],false),(0xa0a0a0a,4,[3,1,4],false),(0xaa00aa,4,[2,1,4],false),(0xaaaa5555,7,[1,2,3,0],false),(0x5555,3,[2,3,1],false)]
def n22z2 : List SliceD := [(0x3030303,4,[4,0,3],false),(0xc0c0c0c,4,[3,0,4],false),(0xcc00cc,4,[2,0,4],false),(0xcccc3333,7,[0,2,3,1],false),(0x3333,3,[2,3,0],false),(0xf00ff00f,7,[0,1,2,4],false)]
def n22Z : List SliceD := (n22z0 ++ (n22z1 ++ n22z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22Z_ok : GoodSlices n22R n22T n22Z :=
  (zAppend (show GoodSlices n22R n22T n22z0 from zCons (mkMap (m := 0x68250) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x84261) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x68205) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x84216) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x86042) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x5863) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x86422) n20B n20L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n22R n22T n22z1 from zCons (mkMap (m := 0x46200) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x64201) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x64210) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x26050) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x62041) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x60241) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x86428) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x4270) n8B n8L (by decide +kernel)) (zNil))))))))) (show GoodSlices n22R n22T n22z2 from zCons (mkMap (m := 0x26005) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x62014) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x60214) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x86482) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x4207) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x86642) n6B n6L (by decide +kernel)) (zNil)))))))))
def n22C := (IC 32 (IC 16 (BC (C 16 134217728 18 [0x6800000c000000e00000000000022000d644001a48000002000000580000050000006000001800000a0000001000001e000000500021])) (BC (C 16 134217728 18 [0x420008b50000022000003800000040d6c244001a08800353a0456902000c2b40011d080020a5000211a000425400089c80034c800000]))) (IC 16 (BC (C 16 134217728 18 [0x240d6d454001824800224d00045720008a90000004800308800000980000100000027034a28a0616952000428811506680034a800000])) (IC 16 (BC (C 16 67108864 19 [0xe8115a8a0616b08185ad206968481a5a9206869481a9a4a06961540019d20876948211a7500047d400113a0694508185a4206961])) (BC (C 9 134217728 18 [0x1206b69240d2d624001a49040348100069aa000d2481ada0903535ce0456a])))))
def n22X := cutIndex n22Z n22C
def n22t : Tabs := (n22C.flatten.map (mkCut true n22Z),[],[[],[0]],[4,5,6,7,9,10,11,13,14,15,16,17,18],[0,1,2,3,8,12,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 73 13 19 n22X := mkDagCfgOf n22B n22tp (cutIndex_flat _ _) (by decide +kernel)
def n22w : Code := (J (J (J (V 273) (J (J (V 609) (V 610)) (J (V 611) (J (J (V 545) (V 22)) (J (V 221) (V 564)))))) (J (J (J (J (J (J (V 20) (V 27)) (J (V 33) (V 88))) (J (J (V 150) (V 272)) (J (V 333) (V 433)))) (J (J (J (V 461) (J (V 96) (V 151))) (J (J (V 222) (V 281)) (J (V 387) (V 543)))) (V 162))) (V 581)) (V 540))) (J (J (J (V 447) (J (V 405) (J (V 612) (J (V 83) (J (J (V 570) (V 623)) (V 17)))))) (V 549)) (J (J (V 607) (J (V 534) (J (V 585) (J (V 149) (V 152))))) (J (V 334) (J (J (J (V 271) (V 494)) (J (J (V 34) (V 163)) (V 32))) (V 608))))))
def n22d3 := F Wd 607 ((U 1024 51 [0x21c858dd28a5f870dd28a605391108660444a298511262614449608016]).take 23)
def n22x3 := (B n22d3)
def n22d4 := F Wd 607 (Y n22w 623 1024 [0x125cb1ecee71923b9e8bf70afc23acc2e0bce997532dc211dc32fdc3dfee045f1705fbceb2de08fe6a52dc7eb38ffd32e197ee1efe2e0bff4c9ec1270470ef7dc,0xd39d2c274732fff32dff73d481d65bfeae621e77094abce9972c7eae1ffa65c4b92f3236ee])
def n22x4 := (B n22d4)
def n22d5 := F Wd 607 (Y n22w 623 1024 [0x13aba9962e3f552327275752e9f4b84a8dd6658b8fdce1def3b962f0474caba974fa36cd66558b8fdce1dff0b873face645c6fb877380236eea5cb71fb9c6ff9,0xac7ff2e2532ae591bba972e791bac6d9acb1706ddc2f4475712ae17fd514b10f36ee115e74cb87ea8a47fe99a297991dc3d9b7752e5b87674cd4b8491b7738c2,0x34e6])
def n22x5 := (B n22d5)
def n22d6 := F Wd 607 (Y n22w 623 1024 [0x6ae25d3c8db35752e5893e51a55e24b83aa2971e74cd148c8e8a47b3b9c3b3b8695595452e1c9dc2e379dc2e2e1d14b8023b9c7ea5c39f9])
def n22x6 := (B n22d6)
def n22d7 := F Wd 607 (Y n22w 623 1024 [0x37092993cd659e34a3c492514b49c1d14b8767452e1c9d14b8f9])
def n22x7 := (B n22d7)
def n22d8 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 9 := by
  have f3 := S n22cfg (nx := B []) (nl := 0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3 := (f3 n22d3 (U 2 512 []) (by decide +kernel))
  have e3 : 6 = n22d3.length := by decide +kernel
  have f4 := S n22cfg (nx := n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4 := (f4 n22d4 (U 128 73 [0x26896b39c8da1370d16b39b38015284ca802650980984c04c972a4a2992e69397297cba32a4cf]) (by decide +kernel))
  have e4 : 39 = n22d4.length := by decide +kernel
  have f5 := S n22cfg (nx := n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5 := (f5 n22d5 (U 256 64 [0x4e001900152f2f002f00062f5219004953151326132f2f3b2f4c5d2f3b5c4972704b3b4a4141554d000000001a191313000010400f3f073a3e103d0f3c072f5a,0x30f01415e86855f00100f00003c054c587f073a4b57150015004a567d3a00410041003c49131560541b071523004c3b5078775106063a52194c524f7607064b,0x131313131313131313131313663408652d333434643463574e6261000000000000000013131313131313130000000013150f15931513150f6d132610030f0110,0x5d0a5c42065f2315002e2e0707516b23662d2d6a000f0f2e2d15006a2d335e6923153737581d361d506864653423342366233510584f36673423342334233423,0x101d236f13132626536d1313131325131313252413000f0000232222130f5b59395268927b6e8f6b5495525a6738108e300f001510156200151b001510611500,0x156e]) (by decide +kernel))
  have e5 : 50 = n22d5.length := by decide +kernel
  have f6 := S n22cfg (nx := n22x5) q5 e5 rfl
  have q6 : L n22T 6 n22d6 := (f6 n22d6 (U 256 64 [0x7030505030402020149194b4a10101010101010100f0f0f0f0f0f0f0f0f0f0f0f0a06061a06060613061306060600060006062f040404042f04060606630406,0xa5c15131315150000154d4f4e545250195756531919518783550a541a52060707190906061915131315150000150f0f0e0e4c0f0e0202020204010806070e0e,0xb060610060f0606090b0a070a0661151313151500001506045f03910102060404040448060604476110030f01064d4f4e5b5a495e0b0b598f8b5d1a5a0a5b0a,0x5050505050502020202595166651313131329131329131313130f150f150f150f15131313130f13131313791313261313131313130013001313506006066106,0x373420342037343437341d341d050505050505050505050505050505050f120f120e160e160e120e16670f0e0e12020202020202020202020202050505050505,0x450745074545706f45206a2d082d086e08020f0f37375f105f371037361d361d10106c10366869342034206a20083510103710371d1d1d1d1d371d1d6b101d1d,0x1d071d07060679061d050505030521040505052106051d05020f0201020820011f1f050f06046364040404040443043a100304040f0104042e2e0101012e012e,0x60f0f0015002b6f15060f0f065a5274730b5a1952604a7877721a1a07064a06091a090613298a15107a131565a7001758150fac001597750505040306060606,0x54195b0b5b5474730b620b4b0a0a0a106d1315132ca31566a80f9f0015002b7115987606060b070a09537261066106060606060a0610101315132ca115061010,0xf300f310f310f100f305d557675004c000000000000000009001015101510151015670013000000000000001800000000000000001700000000001000000000,0x606065e070a0a090a5e57560a78776b6c1310251310a23810251038102410249d9e000f32000f70300f32]) (by decide +kernel))
  have e6 : 20 = n22d6.length := by decide +kernel
  have f7 := S n22cfg (nx := n22x6) q6 e6 rfl
  have q7 : L n22T 7 n22d7 := (f7 n22d7 (U 128 73 [0x1932183060d283190c1881020403060c18810204078f1e3c3060c1878f1e3c78f1e3c5060c18306121c3060c18f190c1830610182860a1830610181060418306,0x6162e80b0c10183081819006401900610081081808f023c08f020c08f0218304153e707162c20b161c20806142050620208020820202202490c183060c18c99,0x50a142853a142850a3c40f10183060c3c40f10142850a3c2a70a142d70a142860a144870a142853c742850a142850a202820a082850b243069f38304082c584,0x510142880a142850a202850a14105040810204201021008102040840204081020408102040868504083060c18ea63a983060c1a8863a183050a142a80a18285,0x1006401840204206021808208303080270302021820f023c083023c08f1e3c78e0e3838e1c1c78e0e08108040810804081080408106040810804081080414285,0x204081020c081020408102200810204182060d5830616182060c1821a34103060c183060c104860e18f063418304080c1840c0c3030a11406100d3860a0c304,0x20209501040a5820408e021e18786042010e0e3838e0408102041c10e0c383db1e387062020808a40828204081021a084020c207860e2070804441020408102,0xf020810204180811e3c08e0208102041c0810e3808e1c1c78e0e140820408108020442a023c40f101c40e1008101040410138080821e0410202087010408082,0xa142838a142850a141850ab96450a0d4ea052021085209f4888c410908c188100c40510159f4021e208821e72a88883c88f881878f0c3c50f143c80f8808401,0x4d996ac50941ae590c2448920b082920a4829a21886f20187ab1e5c7971e5f2861f6c7861e407970c1834f173a7ce0c1ab060c28507]) (by decide +kernel))
  have e7 : 9 = n22d7.length := by decide +kernel
  have f8 := S n22cfg (nx := n22x7) q7 e7 rfl
  have q8 : L n22T 8 n22d8 := (f8 n22d8 (U 128 73 [0x2549a134489122448913444894e9ec2896a2ba81224489387278ca83270c12244891a3660c]) (by decide +kernel))
  exact lowSearch n22B q8 (by decide +kernel)
def n23T := 0x1a001a001a001a
def n23R : List Nat := [0,1,2,3]
def n23E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n23B : Bp n23T n23R n23E := by decide +kernel
def n23z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n23Z : List SliceD := n23z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23Z_ok : GoodSlices n23R n23T n23Z :=
  (show GoodSlices n23R n23T n23z0 from zCons (mkMap (m := 0x6402) n1B n1L (by decide +kernel)) (zNil))
def n23C := (BC (C 5 2097152 24 [0x10004680022c0010a0008200000]))
def n23X := cutIndex n23Z n23C
def n23t : Tabs := (n23C.flatten.map (mkCut true n23Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 5 3 13 n23X := mkDagCfgOf n23B n23tp (cutIndex_flat _ _) (by decide +kernel)
def n23d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 5 := by
  have f4 := S n23cfg (nx := B []) (nl := 0) (Z n23T 3) rfl rfl
  have q4 : L n23T 4 n23d4 := (f4 n23d4 (U 8 170 [0x23000440]) (by decide +kernel))
  exact lowSearch n23B q4 (by decide +kernel)
def n24T := 0xef00e000ef00e
def n24R : List Nat := [0,1,2,3,4]
def n24E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9),(4,12,28)]
theorem n24B : Bp n24T n24R n24E := by decide +kernel
def n24z0 : List SliceD := [(0x55555555,5,[2,3,1,4],false)]
def n24Z : List SliceD := n24z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24Z_ok : GoodSlices n24R n24T n24Z :=
  (show GoodSlices n24R n24T n24z0 from zCons (mkMap (m := 0x84370) n2B n2L (by decide +kernel)) (zNil))
def n24C := (BC (C 9 2097152 24 [0x1000668003240018a000c10004780022c0010e0008200000]))
def n24X := cutIndex n24Z n24C
def n24t : Tabs := (n24C.flatten.map (mkCut true n24Z),[],[],[1,2,3,12,13,14,15,17,18,19],[0,4,5,6,7,8,9,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 9 10 22 n24X := mkDagCfgOf n24B n24tp (cutIndex_flat _ _) (by decide +kernel)
def n24d5 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 6 := by
  have f5 := S n24cfg (nx := B []) (nl := 0) (Z n24T 4) rfl rfl
  have q5 : L n24T 5 n24d5 := (f5 n24d5 (U 16 128 [0x87654321000000000]) (by decide +kernel))
  exact lowSearch n24B q5 (by decide +kernel)
def n25T := 0xaee0aee0aee0aee
def n25R : List Nat := [0,1,2,3]
def n25E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n25B : Bp n25T n25R n25E := by decide +kernel
def n25Z : List SliceD := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25Z_ok : GoodSlices n25R n25T n25Z :=
  zNil
def n25C := (BC [])
def n25X := cutIndex n25Z n25C
def n25t : Tabs := (n25C.flatten.map (mkCut true n25Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 0 8 8 n25X := mkDagCfgOf n25B n25tp (cutIndex_flat _ _) (by decide +kernel)
def n25d3 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 4 := by
  have f3 := S n25cfg (nx := B []) (nl := 0) (Z n25T 2) rfl rfl
  have q3 : L n25T 3 n25d3 := (f3 n25d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n25B q3 (by decide +kernel)
def n26T := 0x25e025e025e025e
def n26R : List Nat := [0,1,2,3]
def n26E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n26B : Bp n26T n26R n26E := by decide +kernel
def n26z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xf0f,3,[0,1,3],false),(0xff,4,[2,1,0],true),(0x9999,4,[0,2,3],false),(0xcc33,4,[0,2,1],false)]
def n26Z : List SliceD := n26z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26Z_ok : GoodSlices n26R n26T n26Z :=
  (show GoodSlices n26R n26T n26z0 from zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x247) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6462) n1B n1L (by decide +kernel)) (zNil))))))
def n26C := (BC (C 6 33554432 20 [0x20000009000214000003000000000000400000]))
def n26X := cutIndex n26Z n26C
def n26t : Tabs := (n26C.flatten.map (mkCut true n26Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 6 6 10 n26X := mkDagCfgOf n26B n26tp (cutIndex_flat _ _) (by decide +kernel)
def n26w : Code := (J (J (V 447) (J (V 334) (V 427))) (J (J (J (V 105) (V 607)) (J (J (V 82) (V 422)) (J (V 608) (V 623)))) (J (V 273) (V 405))))
def n26d3 := F Wd 607 ((U 1024 51 [0x1bf6ad111a65f6ad9544452]).take 9)
def n26x3 := (B n26d3)
def n26d4 := F Wd 607 (Y n26w 623 1024 [0x137695e9c9d31])
def n26x4 := (B n26d4)
def n26d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 6 := by
  have f3 := S n26cfg (nx := B []) (nl := 0) (Z n26T 2) rfl rfl
  have q3 : L n26T 3 n26d3 := (f3 n26d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n26d3.length := by decide +kernel
  have f4 := S n26cfg (nx := n26x3) q3 e3 rfl
  have q4 : L n26T 4 n26d4 := (f4 n26d4 (U 8 170 [0x68211c7]) (by decide +kernel))
  have e4 : 3 = n26d4.length := by decide +kernel
  have f5 := S n26cfg (nx := n26x4) q4 e4 rfl
  have q5 : L n26T 5 n26d5 := (f5 n26d5 (U 16 128 [0x30305511011810333306702211]) (by decide +kernel))
  exact lowSearch n26B q5 (by decide +kernel)
def n27T := 0xa33fa000a33fa
def n27R : List Nat := [0,1,2,3,4]
def n27E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
theorem n27B : Bp n27T n27R n27E := by decide +kernel
def n27z0 : List SliceD := [(0x55555555,4,[2,3,1,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,4,[0,2,3,4],false),(0xcccccccc,4,[0,2,4,3],false),(0xf0f0f0f,4,[1,3,4,0],false),(0x330033,3,[0,2,4],false)]
def n27Z : List SliceD := n27z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27Z_ok : GoodSlices n27R n27T n27Z :=
  (show GoodSlices n27R n27T n27z0 from zCons (mkMap (m := 0x84260) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x83651) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x86402) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x68412) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x65039) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x60402) n8B n8L (by decide +kernel)) (zNil)))))))
def n27C := (BC (C 6 33554432 20 [0x20000014000006000002000000000000400000]))
def n27X := cutIndex n27Z n27C
def n27t : Tabs := (n27C.flatten.map (mkCut true n27Z),[],[],[1,3,4,5,6,7,8,9,12,13,17,19],[0,2,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 6 12 20 n27X := mkDagCfgOf n27B n27tp (cutIndex_flat _ _) (by decide +kernel)
def n27d5 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 6 := by
  have f5 := S n27cfg (nx := B []) (nl := 0) (Z n27T 4) rfl rfl
  have q5 : L n27T 5 n27d5 := (f5 n27d5 (U 8 170 [0x2c4da208]) (by decide +kernel))
  exact lowSearch n27B q5 (by decide +kernel)
def n28T := 0x256025602560256
def n28R : List Nat := [0,1,2,3]
def n28E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n28B : Bp n28T n28R n28E := by decide +kernel
def n28z0 : List SliceD := [(0x3333,4,[0,3,2],false)]
def n28Z : List SliceD := n28z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28Z_ok : GoodSlices n28R n28T n28Z :=
  (show GoodSlices n28R n28T n28z0 from zCons (mkMap (m := 0x4602) n0B n0L (by decide +kernel)) (zNil))
def n28C := (BC (C 3 2097152 24 [0x20004700021]))
def n28X := cutIndex n28Z n28C
def n28t : Tabs := (n28C.flatten.map (mkCut true n28Z),[],[],[1,2,4,6,9],[0,3,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 3 5 11 n28X := mkDagCfgOf n28B n28tp (cutIndex_flat _ _) (by decide +kernel)
def n28d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 5 := by
  have f4 := S n28cfg (nx := B []) (nl := 0) (Z n28T 3) rfl rfl
  have q4 : L n28T 4 n28d4 := (f4 n28d4 (U 4 256 [0x2aa4]) (by decide +kernel))
  exact lowSearch n28B q4 (by decide +kernel)
def n29T := 0x13c013c013c013c
def n29R : List Nat := [0,1,2,3]
def n29E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
theorem n29B : Bp n29T n29R n29E := by decide +kernel
def n29z0 : List SliceD := [(0x5555,6,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false)]
def n29Z : List SliceD := n29z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : GoodSlices n29R n29T n29Z :=
  (show GoodSlices n29R n29T n29z0 from zCons (mkMap (m := 0x6420) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x6421) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6024) n0B n0L (by decide +kernel)) (zNil)))))
def n29C := (BC (C 9 16777216 21 [0x100047100045100043100041100021000000c00000800000400000]))
def n29X := cutIndex n29Z n29C
def n29t : Tabs := (n29C.flatten.map (mkCut true n29Z),[],[],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 9 5 11 n29X := mkDagCfgOf n29B n29tp (cutIndex_flat _ _) (by decide +kernel)
def n29d6 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 7 := by
  have f6 := S n29cfg (nx := B []) (nl := 0) (Z n29T 5) rfl rfl
  have q6 : L n29T 6 n29d6 := (f6 n29d6 (U 16 128 [0x827261512141303033033302033301]) (by decide +kernel))
  exact lowSearch n29B q6 (by decide +kernel)
def n30T := 0xf3344000f3344
def n30R : List Nat := [0,1,2,3,4]
def n30E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,16,20),(3,0,8),(4,0,16)]
theorem n30B : Bp n30T n30R n30E := by decide +kernel
def n30z0 : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaaaaaa,5,[3,4,1,2],false),(0x11111111,4,[3,2,4],false),(0xcccccccc,4,[0,4,2,3],false),(0xf0f0f0f,6,[0,4,1,3],false),(0xf0f0f0f0,5,[3,0,1,4],false),(0xff00ff,4,[1,4,0,2],false),(0xf0f,4,[3,0,1],false)]
def n30z1 : List SliceD := [(0x22222222,4,[3,2,4],false),(0xa0a0a0a,4,[4,1,3],false),(0x50505050,4,[1,3,4],false),(0x550055,3,[1,4,2],false),(0xc3c3c3c3,7,[0,3,4,1],false),(0xcc00cc,3,[0,4,2],false),(0xf0f00f0f,5,[3,0,1,2],false),(0xf0f0,4,[3,0,1],false)]
def n30Z : List SliceD := (n30z0 ++ n30z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30Z_ok : GoodSlices n30R n30T n30Z :=
  (zAppend (show GoodSlices n30R n30T n30z0 from zCons (mkMap (m := 0x86420) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x42861) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x62400) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x48613) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x48062) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x82164) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x40826) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x2064) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n30R n30T n30z1 from zCons (mkMap (m := 0x62401) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x26041) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x64120) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x40620) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x64882) n29B n29L (by decide +kernel)) (zCons (mkMap (m := 0x40613) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x82864) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x2164) n0B n0L (by decide +kernel)) (zNil))))))))))
def n30C := (IC 32 (IC 16 (BC (C 16 67108864 19 [0x582288e40000064001080000007000000800000d000001400000a0000005000661400190500047b0000004000006000000c00000])) (BC (C 16 67108864 19 [0x84000860000007400085500021240011d50004424000845000611400114500042540011fd00047a400105d00047940011e900042]))) (IC 16 (BC (C 16 67108864 19 [0x54001a9606169081a5855000690400187208f4544001af80000044001a7d00023740008c500040f000001500065540008fd00021])) (BC (C 4 33554432 20 [0xa8003154001842000d3000000]))))
def n30X := cutIndex n30Z n30C
def n30t : Tabs := (n30C.flatten.map (mkCut true n30Z),[],[[]],[2,6,8,9,12,13,16,17,18,19],[0,1,3,4,5,7,10,11,14,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 52 10 22 n30X := mkDagCfgOf n30B n30tp (cutIndex_flat _ _) (by decide +kernel)
def n30w : Code := (J (J (J (J (J (V 149) (V 494)) (J (J (V 461) (V 540)) (J (V 564) (V 609)))) (V 607)) (J (V 405) (J (J (V 169) (V 574)) (J (V 581) (J (J (V 623) (V 19)) (V 565)))))) (J (J (J (J (J (J (V 21) (V 84)) (J (V 86) (V 474))) (J (J (V 518) (V 583)) (J (V 611) (J (V 13) (V 17))))) (J (J (J (J (V 20) (V 166)) (J (V 219) (V 343))) (J (J (V 498) (V 570)) (J (V 582) (V 612)))) (V 608))) (V 447)) (J (V 549) (J (J (J (V 121) (V 610)) (V 273)) (V 334)))))
def n30d3 := F Wd 607 (Y n30w 623 1024 [0x1f98aa3a6898d020cbe3de])
def n30x3 := (B n30d3)
def n30d4 := F Wd 607 (Y n30w 623 1024 [0x68bad546533b81172efa769757c61d59645f34f9d408f0dfcba600f1d592863abe0cbf71c0c757de])
def n30x4 := (B n30d4)
def n30d5 := F Wd 607 (Y n30w 623 1024 [0x1b38551d10b9a2e63f39dce13bc357c75aacb22f0c3abef2cea49967565d17873abcd1d460470bf9646fdf2ef9b2efdc03c757a18eafb818eaf09])
def n30x5 := (B n30d5)
def n30d6 := F Wd 607 (Y n30w 623 1024 [0x352e770abe59d59745e1dd366c591abef1d5e68eafb823bf71e3abefe31d5771])
def n30x6 := (B n30d6)
def n30d7 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 8 := by
  have f3 := S n30cfg (nx := B []) (nl := 0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3 := (f3 n30d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n30d3.length := by decide +kernel
  have f4 := S n30cfg (nx := n30x3) q3 e3 rfl
  have q4 : L n30T 4 n30d4 := (f4 n30d4 (U 64 85 [0x9608214940f7d51df43f6935d10]) (by decide +kernel))
  have e4 : 14 = n30d4.length := by decide +kernel
  have f5 := S n30cfg (nx := n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5 := (f5 n30d5 (U 128 73 [0x1c7e70e35161839b24e0d862419c9a0c14a957654a862ae038610a92a54a952a64a9418704093251428f3714d40281010103060ce9d060ce9d040c183060c503,0x800689120001224244802e5c909125490928544991224a8d1a60a09120c195245000a1209ebe704468d2ce868d00f06800000b003a183213a7431b0a70e06,0xa123418714246891a244891624489462c48912251895cb6089122448b162c588102c587161e0077eec388501000304f00040024489000091212240172e48489,0x92e244893a7448938741980280e010604f89120c089060d2a03a8208204d9e927c5091224389122450983241c50a144853a140c103387500968f41097238489,0x242091274b89]) (by decide +kernel))
  have e5 : 21 = n30d5.length := by decide +kernel
  have f6 := S n30cfg (nx := n30x5) q5 e5 rfl
  have q6 : L n30T 6 n30d6 := (f6 n30d6 (U 128 73 [0x1022c58102204010224000021c1810208181022c58b162d78b5e2c5af162d1af161051016108041440f042011784202c50a142850a142978a5e2880a0810510,0xb162c58b362c59b6e6dc9b0c1c38b0c1c3070ee830770183860e1c5881020408822040810204081020406101840b020408b16040a302cc589062c081120c581,0x3b002400a1200a8014081028a08109040a1821208102041c1026ea40811400080000019e0205d80060000b0100001002c580002040000000070600002060000b,0x7000c50b1225f002e0002b004c035002c009729c400002c4891400000000008014781000400007000c48900009097825c152454712123893d2a2400a14f800a,0xb162c5b2168d1b2002800a122e10b12083b1060a302062c5b188f1880142400002244880020000160058b1624480000050a0028000120048058005020008000,0x13905c497585c988102040b102d181468c08816204a3328c49912204880224481301c1a3300cc03300c087071c1817a601890e0c081162c581160442310a040b,0x2060471d8e700893c2a409140c10212281811224089382450a1428480002458b130858946b0000162c5ac16b058b122c5a35825f9700015932e2c98b2e4c4ab,0x41c1360408102042c58b1608102040810b442d10b168858b4688582040810a042c58a162c51e147850b4488502680c10206740c402083837470e9c1c74182]) (by decide +kernel))
  have e6 : 12 = n30d6.length := by decide +kernel
  have f7 := S n30cfg (nx := n30x6) q6 e6 rfl
  have q7 : L n30T 7 n30d7 := (f7 n30d7 (U 64 85 [0x2f5ecbd882c8c0b2302fc20b2f42bde8adcae4a2c820a08c1ff08708c1fe087088087e021c2307]) (by decide +kernel))
  exact lowSearch n30B q7 (by decide +kernel)
def n31T := 0x354dc000354dc
def n31R : List Nat := [0,1,2,3,4]
def n31E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
theorem n31B : Bp n31T n31R n31E := by decide +kernel
def n31z0 : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[1,2,4,3],false),(0x33333333,5,[2,4,0,3],false),(0xffff,4,[1,2,3,0],false),(0xa0a0a0a,4,[1,4,3],false),(0xaa00aa,4,[1,2,4],false)]
def n31Z : List SliceD := n31z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31Z_ok : GoodSlices n31R n31T n31Z :=
  (show GoodSlices n31R n31T n31z0 from zCons (mkMap (m := 0x86420) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x68421) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x48206) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x6428) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x46021) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x60421) n0B n0L (by decide +kernel)) (zNil)))))))
def n31C := (BC (C 6 33554432 20 [0x28000010000004000001000000000000c00000]))
def n31X := cutIndex n31Z n31C
def n31t : Tabs := (n31C.flatten.map (mkCut true n31Z),[],[],[2,3,4,6,7,10,12,14,16,17],[0,1,5,8,9,11,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 6 10 22 n31X := mkDagCfgOf n31B n31tp (cutIndex_flat _ _) (by decide +kernel)
def n31d6 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 7 := by
  have f6 := S n31cfg (nx := B []) (nl := 0) (Z n31T 5) rfl rfl
  have q6 : L n31T 6 n31d6 := (f6 n31d6 (U 8 170 [0x1681209240d86db6db6c1288249249249]) (by decide +kernel))
  exact lowSearch n31B q6 (by decide +kernel)
def n32T := 0x3446600034466
def n32R : List Nat := [0,1,2,3,4]
def n32E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n32B : Bp n32T n32R n32E := by decide +kernel
def n32z0 : List SliceD := [(0x55555555,5,[1,2,3,4],false),(0x33333333,4,[0,4,2,3],false),(0xf0f0f0f,5,[1,0,4,3],false),(0xf0f0f0f0,5,[1,3,0,4],false),(0xff00ff,6,[0,2,1,4],false),(0xf0f,4,[1,3,0],false),(0xaa55aa55,5,[1,2,4,0],false),(0x330033,3,[0,4,2],false)]
def n32z1 : List SliceD := [(0xf000f0,4,[0,1,4],false)]
def n32Z : List SliceD := (n32z0 ++ n32z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32Z_ok : GoodSlices n32R n32T n32Z :=
  (zAppend (show GoodSlices n32R n32T n32z0 from zCons (mkMap (m := 0x86420) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x48602) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x68024) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x84126) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x80462) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x4026) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x68428) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x40602) n8B n8L (by decide +kernel)) (zNil))))))))) (show GoodSlices n32R n32T n32z1 from zCons (mkMap (m := 0x60142) n1B n1L (by decide +kernel)) (zNil)))
def n32C := (BC (C 9 67108864 19 [0x20000004000000c00000500000180000000000008000007000000400000]))
def n32X := cutIndex n32Z n32C
def n32t : Tabs := (n32C.flatten.map (mkCut true n32Z),[],[],[1,2,5,6,10,14,16,17],[0,3,4,7,8,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 9 8 24 n32X := mkDagCfgOf n32B n32tp (cutIndex_flat _ _) (by decide +kernel)
def n32d6 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 7 := by
  have f6 := S n32cfg (nx := B []) (nl := 0) (Z n32T 5) rfl rfl
  have q6 : L n32T 6 n32d6 := (f6 n32d6 (U 16 128 [0x81816222221226215050810710220620333533143122220330]) (by decide +kernel))
  exact lowSearch n32B q6 (by decide +kernel)
def n33T := 0x2e0000002e
def n33R : List Nat := [0,1,2,3,4]
def n33E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9),(4,1,17)]
theorem n33B : Bp n33T n33R n33E := by decide +kernel
def n33z0 : List SliceD := [(0xff00ff,4,[0,1,2,4],false)]
def n33Z : List SliceD := n33z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33Z_ok : GoodSlices n33R n33T n33Z :=
  (show GoodSlices n33R n33T n33z0 from zCons (mkMap (m := 0x80642) n9B n9L (by decide +kernel)) (zNil))
def n33C := (BC (C 1 2 512 [0x0]))
def n33X := cutIndex n33Z n33C
def n33t : Tabs := (n33C.flatten.map (mkCut true n33Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33tp : TabsP true n33R n33T n33t :=
  mkTabsP (cutsGood n33Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33cfg : Cf n33R n33T n33E n33t 1 4 28 n33X := mkDagCfgOf n33B n33tp (cutIndex_flat _ _) (by decide +kernel)
def n33d4 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33L : Lo n33R n33T 5 := by
  have f4 := S n33cfg (nx := B []) (nl := 0) (Z n33T 3) rfl rfl
  have q4 : L n33T 4 n33d4 := (f4 n33d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n33B q4 (by decide +kernel)
def n34T := 0x1bc01bc01bc01bc
def n34R : List Nat := [0,1,2,3]
def n34E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n34B : Bp n34T n34R n34E := by decide +kernel
def n34z0 : List SliceD := [(0x5555,6,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false),(0xff,4,[1,0,2],true),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false),(0xaa55,4,[1,2,0],false),(0xc3c3,5,[0,1,3],false)]
def n34Z : List SliceD := n34z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34Z_ok : GoodSlices n34R n34T n34Z :=
  (show GoodSlices n34R n34T n34z0 from zCons (mkMap (m := 0x6420) n16B n16L (by decide +kernel)) (zCons (mkMap (m := 0x6204) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6024) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x634) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x6426) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6442) n5B n5L (by decide +kernel)) (zNil)))))))))
def n34C := (IC 32 (IC 16 (BC (C 16 33554432 20 [0x1010900808087800000606a23480023940011c40d2401000200800228400104200042000000c000003000001000000400000])) (BC (C 16 33554432 20 [0x80000074000892000421000221033a08818d1440d642202142102090881088440428a204521103490b40008ba0008bd00047]))) (IC 16 (BC (C 16 33554432 20 [0x10359108181142000849000441032a0081851280000010004008002388085044044822069226800238810488a00042204523])) (BC (C 4 33554432 20 [0xf031a2b40008040c28e206146]))))
def n34X := cutIndex n34Z n34C
def n34t : Tabs := (n34C.flatten.map (mkCut true n34Z),[],[[],[1]],[2,3,4,5,7,8],[0,1,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 52 6 10 n34X := mkDagCfgOf n34B n34tp (cutIndex_flat _ _) (by decide +kernel)
def n34w : Code := (J (J (J (V 607) (J (J (J (V 319) (V 423)) (J (J (V 82) (V 99)) (J (V 120) (J (V 60) (V 76))))) (J (J (J (J (V 102) (V 168)) (J (V 173) (V 207))) (J (J (V 257) (V 283)) (J (V 327) (V 346)))) (J (J (J (V 421) (V 428)) (J (J (V 56) (V 98)) (J (V 100) (V 101)))) (J (J (J (V 112) (V 155)) (J (V 171) (V 172))) (J (J (V 254) (V 261)) (J (V 262) (V 316)))))))) (J (J (V 608) (V 273)) (V 405))) (J (J (J (J (J (V 214) (J (J (J (V 345) (V 375)) (J (V 409) (V 416))) (V 115))) (V 609)) (J (V 540) (J (V 547) (J (V 213) (J (J (V 429) (V 430)) (V 108)))))) (J (J (J (V 502) (V 623)) (J (J (V 216) (J (V 217) (V 341))) (J (J (V 378) (V 397)) (J (V 460) (V 612))))) (V 427))) (J (V 447) (J (V 334) (J (J (V 610) (V 611)) (J (V 518) (J (J (J (V 531) (V 29)) (V 65)) (V 284))))))))
def n34h : Code := (J (J (J (V 2) (J (J (J (J (V 16) (V 20)) (J (V 42) (J (V 41) (V 7)))) (V 6)) (J (V 10) (J (V 18) (J (V 39) (J (V 17) (V 21))))))) (V 52)) (J (V 0) (J (J (J (J (J (J (V 24) (V 31)) (J (V 34) (V 35))) (J (J (V 43) (J (V 12) (V 26))) (J (J (V 38) (J (V 14) (V 22))) (J (J (V 23) (V 30)) (J (V 32) (V 33)))))) (V 4)) (J (J (J (V 27) (V 45)) (V 3)) (J (J (J (J (J (V 37) (V 44)) (J (V 46) (V 47))) (V 8)) (V 15)) (J (V 28) (J (V 13) (V 29)))))) (J (J (J (J (J (V 40) (V 48)) (J (V 49) (J (J (V 50) (V 51)) (V 36)))) (V 5)) (J (V 19) (J (V 25) (J (V 9) (V 11))))) (V 1)))))
def n34d1 := F Wd 607 ((U 256 64 [0xd5cf]).take 2)
def n34x1 := (B n34d1)
def n34d2 := F Wd 607 ((U 1024 51 [0x6ada7981ab404d597df6444cf97df66ac6297dab35452]).take 18)
def n34x2 := (B n34d2)
def n34d3 := F Wd 607 (Y n34w 623 1024 [0x224ce4f4455097a5b2627b6a4f4849ed5040a7bd27b4e43dc9812df781e958c0f41681e821833d3700bb459d54b7473824f4d084aa8503d2b7e1fdfdd00bb45c,0x2cf3ae1ce6881de5ff87f7fac03f7a42ec941edabf00af6f805da2c])
def n34x3 := (B n34d3)
def n34d4_0 := F Wd 607 (Y n34w 623 1024 [0x43cffc9d73d610f1ab8f03ce549fbde07e43ce08606399fb81e89550274f66f7f3c5e89459eb0967aa85025ec5ed5a279ca93d53c27b5e97e1e7fee81e72b3f,0x110b925ec5979b0997b17b209419bdfbd9ef73aa87ef7b899bd2cf7a7bd0e8bd6ae4f39f0102def3b90f45eec74c0f3ff1781e72b181f7b166f4b3debd13ce0b4,0x2fbc49bdef959edb0973ff0f3ffac0979d159425f3c57a4f5a89629d922f59d96296a18a5d4f664d14b])
def n34d4_1 := F Wd 607 ((U 1024 51 [0x6fdac6ad95981bf6bd955e94e97dbf6959553941]).take 16)
def n34d4 := (n34d4_0 ++ n34d4_1)
def n34x4 := (I 64 (B n34d4_0) (B n34d4_1))
def n34d5 := F Wd 607 (Y n34w 623 1024 [0x2f4f6d4ca7bd9345eec8bdaae4979db09e8941fbde7043feaf3d340f73d610f50dd287de8a5e7a279eb0fc87b9eaa077bdcf4503dd14bcf44f3d7a5f84bcf53f,0x5e3570f3ff097b16d54b166f67d52fde2deeacf67d5f])
def n34x5 := (B n34d5)
def n34d6 := F Wd 607 (Y n34w 623 1024 [0x2fb3dee7279d42949e71283cf5843cf5f21e7abf])
def n34x6 := (B n34d6)
def n34d7 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 8 := by
  have f1 := S n34cfg (nx := B []) (nl := 0) (Z n34T 0) rfl rfl
  have q1 : L n34T 1 n34d1 := (f1 n34d1 (U 2 512 []) (by decide +kernel))
  have e1 : 1 = n34d1.length := by decide +kernel
  have f2 := S n34cfg (nx := n34x1) q1 e1 rfl
  have q2 : L n34T 2 n34d2 := (f2 n34d2 (U 64 85 [0x334d0c]) (by decide +kernel))
  have e2 : 5 = n34d2.length := by decide +kernel
  have f3 := S n34cfg (nx := n34x2) q2 e2 rfl
  have q3 : L n34T 3 n34d3 := (f3 n34d3 (U 64 85 [0x2b8d4adf62b4e372b700bd00]) (by decide +kernel))
  have e3 : 34 = n34d3.length := by decide +kernel
  have f4 := S n34cfg (nx := n34x3) q3 e3 rfl
  have q4 : L n34T 4 n34d4 := (A (f4 n34d4_0 (U 128 73 [0xa242a3c50628544162848a24499c26485040462c5a37e05c0306e01807e280112a8c9e34c2850a7cdc8dc7169d8370e41b778340377a01b006c2f40200d7413,0xb0600001d9280001a35e5089161d19cd2680abac180c80c06806f660183ab890212c7d000347d4760c18a77325927f21d49b12850a7d89ca994b05392428548,0xc689ad2460cf523b4c01f]) (by decide +kernel)) (f4 n34d4_1 (U 128 73 [0x1500a9]) (by decide +kernel)))
  have e4 : 67 = n34d4.length := by decide +kernel
  have f5 := S n34cfg (nx := n34x4) q4 e4 rfl
  have q5 : L n34T 5 n34d5 := (f5 n34d5 (U 256 64 [0x19033b3f40833d02000101000202363a0000181818181700ae000100000000001637003a382d0100130001680202360039017c010019001000342f136768076e,0x22a8000200260000007325001000461c0200130002671507720100110248274902001b003b02411369ac3c817f3e191919191919133f01000001000101000419,0x2007a4c104b1b1b01000001134d00020200041b1b293c0201000213001400ac0101010102020202010101010000000000000000000000000000010144452222,0xf0f0f0f0f0f0f0000000e00000a0a4a775a561212120a120a455c0406061206127b5912120a060a89440a5b580a120a0612554357920a12060a104d4e4a1b01,0x1b1300020211ac02025251311f310431043131001913000100000139ab010101010130301f300430300063641a0102992e413d62610000006c00000d00000f,0x4b8e625d05020113013e024b01000000580502000002010200010001020202020101010101012a1f2a042a2a2a2a0266196a0100ad0001610576020201000001,0x4c018f006d9c065907000001010101010100000000000000006c01005354090309040904090900001b01130148670000000000000000240324040024023f66,0x9f141414151514140202020200000002000000000000020202022b2b2b2b000000003f194d1b901a5e6013031304130413131313013e4da68f5f065a13010013,0xb70000000200000000000000000000491d721d0000007300000000000000009335716f1d1c701d00000000010102000002000240026a91000064003a6d01019e,0x202020203030202854775]) (by decide +kernel))
  have e5 : 33 = n34d5.length := by decide +kernel
  have f6 := S n34cfg (nx := n34x5) q5 e5 rfl
  have q6 : L n34T 6 n34d6 := (f6 n34d6 (Y n34h 52 128 [0x2f1e3c79fffc802008f044c00f000eef797aaf65f55576eddbbf76efd576a15992b3aab39aad39daa86b368055555bca25cb12e5cb96acb5a2fab9e5559ab2d5,0x3f3cf3fcecf3ce8002a85550b7ef55a36a9555000070707075559b36a483abfffeaaab12f50acd95f5566e6e6e6ffffd5566cdaa3fc0ff000f773fbc003de3cf,0xcfbf342bd3a0000142dd9ecf3a54c2a1d4a4e94a4e93a0a505294a51a528875399c542970913fac5f4ad77ab826f3ce953ffffeb12f59e79e79e79cf3cf39e7,0x558141bead42]) (by decide +kernel))
  have e6 : 7 = n34d6.length := by decide +kernel
  have f7 := S n34cfg (nx := n34x6) q6 e6 rfl
  have q7 : L n34T 7 n34d7 := (f7 n34d7 (U 128 73 [0x6cee0bf7ad1d3878d5cb7081020408102040810204]) (by decide +kernel))
  exact lowSearch n34B q7 (by decide +kernel)
def n35T := 0x16001600160016
def n35R : List Nat := [0,1,2,3]
def n35E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n35B : Bp n35T n35R n35E := by decide +kernel
def n35z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false),(0xff,6,[0,1,2],false)]
def n35Z : List SliceD := n35z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35Z_ok : GoodSlices n35R n35T n35Z :=
  (show GoodSlices n35R n35T n35z0 from zCons (mkMap (m := 0x6420) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6402) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x6042) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x642) n16B n16L (by decide +kernel)) (zNil)))))
def n35C := (BC (C 7 16777216 21 [0xd00045d00041d00021800000400000c00000000000]))
def n35X := cutIndex n35Z n35C
def n35t : Tabs := (n35C.flatten.map (mkCut true n35Z),[],[],[1,2,4],[0,3,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 7 3 13 n35X := mkDagCfgOf n35B n35tp (cutIndex_flat _ _) (by decide +kernel)
def n35d6 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 7 := by
  have f6 := S n35cfg (nx := B []) (nl := 0) (Z n35T 5) rfl rfl
  have q6 : L n35T 6 n35d6 := (f6 n35d6 (U 8 170 [0x964b25129ac89048628420]) (by decide +kernel))
  exact lowSearch n35B q6 (by decide +kernel)
def n36T := 0x3457000034570
def n36R : List Nat := [0,1,2,3,4]
def n36E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n36B : Bp n36T n36R n36E := by decide +kernel
def n36z0 : List SliceD := [(0x55555555,8,[1,2,3,4],false),(0xff00ff,6,[2,0,4,1],false),(0xffff,6,[3,1,2,0],false),(0x99999999,7,[2,3,4,0],false),(0x11111111,6,[2,3,4],false)]
def n36Z : List SliceD := n36z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36Z_ok : GoodSlices n36R n36T n36Z :=
  (show GoodSlices n36R n36T n36z0 from zCons (mkMap (m := 0x86420) n34B n34L (by decide +kernel)) (zCons (mkMap (m := 0x60284) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x3748) n26B n26L (by decide +kernel)) (zCons (mkMap (m := 0x64288) n35B n35L (by decide +kernel)) (zCons (mkMap (m := 0x64200) n16B n16L (by decide +kernel)) (zNil))))))
def n36C := (BC (C 10 33554432 20 [0x2000d2100066080032840011820008a4000000000003000002000000800000]))
def n36X := cutIndex n36Z n36C
def n36t : Tabs := (n36C.flatten.map (mkCut true n36Z),[],[],[4,5,6,8,10,14,16,17],[0,1,2,3,7,9,11,12,13,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 10 8 24 n36X := mkDagCfgOf n36B n36tp (cutIndex_flat _ _) (by decide +kernel)
def n36d8 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 9 := by
  have f8 := S n36cfg (nx := B []) (nl := 0) (Z n36T 7) rfl rfl
  have q8 : L n36T 8 n36d8 := (f8 n36d8 (U 16 128 [0x49008704654011011111111011310111111112211]) (by decide +kernel))
  exact lowSearch n36B q8 (by decide +kernel)
def n37T := 0x7e0e00007e0e0
def n37R : List Nat := [0,1,2,3,4]
def n37E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,16,24),(4,0,16)]
theorem n37B : Bp n37T n37R n37E := by decide +kernel
def n37z0 : List SliceD := [(0x55555555,5,[2,4,1,3],false),(0xaaaaaaaa,5,[2,1,3,4],false),(0x33333333,5,[2,4,0,3],false),(0xcccccccc,5,[2,0,3,4],false),(0xff00ff,7,[0,1,2,4],false),(0x550055,4,[4,1,2],false)]
def n37Z : List SliceD := n37z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37Z_ok : GoodSlices n37R n37T n37Z :=
  (show GoodSlices n37R n37T n37z0 from zCons (mkMap (m := 0x48270) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x86241) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x48207) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x86214) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x80642) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x20650) n0B n0L (by decide +kernel)) (zNil)))))))
def n37C := (BC (C 10 33554432 20 [0x1800000400000880035c4001aa2000d31000688000005000001000000000000]))
def n37X := cutIndex n37Z n37C
def n37t : Tabs := (n37C.flatten.map (mkCut true n37Z),[],[],[5,6,7,13,14,15,16,17,18],[0,1,2,3,4,8,9,10,11,12,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 10 9 23 n37X := mkDagCfgOf n37B n37tp (cutIndex_flat _ _) (by decide +kernel)
def n37d7 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 8 := by
  have f7 := S n37cfg (nx := B []) (nl := 0) (Z n37T 6) rfl rfl
  have q7 : L n37T 7 n37d7 := (f7 n37d7 (U 16 128 [0x33233276543233329191919191918080808080801080]) (by decide +kernel))
  exact lowSearch n37B q7 (by decide +kernel)
def n38T := 0x3ea03ea03ea03ea
def n38R : List Nat := [0,1,2,3]
def n38E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n38B : Bp n38T n38R n38E := by decide +kernel
def n38z0 : List SliceD := [(0x5555,5,[1,2,3],false),(0x3333,3,[0,3,2],false),(0xf0f,3,[0,3,1],false),(0x9999,4,[0,2,3],false),(0xa5a5,4,[0,1,3],false)]
def n38Z : List SliceD := n38z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38Z_ok : GoodSlices n38R n38T n38Z :=
  (show GoodSlices n38R n38T n38z0 from zCons (mkMap (m := 0x6420) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6242) n0B n0L (by decide +kernel)) (zNil))))))
def n38C := (BC (C 10 33554432 20 [0x20008e10004508002184001042000430000004000003000000800000000000]))
def n38X := cutIndex n38Z n38C
def n38t : Tabs := (n38C.flatten.map (mkCut true n38Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 10 7 9 n38X := mkDagCfgOf n38B n38tp (cutIndex_flat _ _) (by decide +kernel)
def n38d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 6 := by
  have f5 := S n38cfg (nx := B []) (nl := 0) (Z n38T 4) rfl rfl
  have q5 : L n38T 5 n38d5 := (f5 n38d5 (U 16 128 [0x93837161315100000034031201]) (by decide +kernel))
  exact lowSearch n38B q5 (by decide +kernel)
def n39T := 0x24e024e024e024e
def n39R : List Nat := [0,1,2,3]
def n39E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n39B : Bp n39T n39R n39E := by decide +kernel
def n39z0 : List SliceD := [(0xf0f,3,[0,1,3],false),(0xff,3,[1,0,2],false)]
def n39Z : List SliceD := n39z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39Z_ok : GoodSlices n39R n39T n39Z :=
  (show GoodSlices n39R n39T n39z0 from zCons (mkMap (m := 0x6042) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x624) n8B n8L (by decide +kernel)) (zNil)))
def n39C := (BC (C 2 8388608 22 [0x200000000000]))
def n39X := cutIndex n39Z n39C
def n39t : Tabs := (n39C.flatten.map (mkCut true n39Z),[],[[],[0,2]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 2 5 11 n39X := mkDagCfgOf n39B n39tp (cutIndex_flat _ _) (by decide +kernel)
def n39d3 := F Wd 607 ((U 512 56 [0xcad3a2241]).take 4)
def n39x3 := (B n39d3)
def n39d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 5 := by
  have f3 := S n39cfg (nx := B []) (nl := 0) (Z n39T 2) rfl rfl
  have q3 : L n39T 3 n39d3 := (f3 n39d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n39d3.length := by decide +kernel
  have f4 := S n39cfg (nx := n39x3) q3 e3 rfl
  have q4 : L n39T 4 n39d4 := (f4 n39d4 (U 4 256 [0x9c]) (by decide +kernel))
  exact lowSearch n39B q4 (by decide +kernel)
def n40T := 0x3ca03ca03ca03ca
def n40R : List Nat := [0,1,2,3]
def n40E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8)]
theorem n40B : Bp n40T n40R n40E := by decide +kernel
def n40z0 : List SliceD := [(0x5555,5,[1,2,3],false),(0xaaaa,3,[2,1,3],false),(0xf0f,3,[0,3,1],false),(0xff,3,[0,2,1],true),(0x9999,4,[0,2,3],false),(0xc3c3,4,[3,0,1],true)]
def n40Z : List SliceD := n40z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40Z_ok : GoodSlices n40R n40T n40Z :=
  (show GoodSlices n40R n40T n40z0 from zCons (mkMap (m := 0x6420) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x6341) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x4062) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x463) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6422) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2774) n0B n0L (by decide +kernel)) (zNil)))))))
def n40C := (BC (C 10 33554432 20 [0x20008a100042080020d0000002000430000000000003000001000000400000]))
def n40X := cutIndex n40Z n40C
def n40t : Tabs := (n40C.flatten.map (mkCut true n40Z),[],[],[1,3,6,7,8,9],[0,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 10 6 10 n40X := mkDagCfgOf n40B n40tp (cutIndex_flat _ _) (by decide +kernel)
def n40d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 6 := by
  have f5 := S n40cfg (nx := B []) (nl := 0) (Z n40T 4) rfl rfl
  have q5 : L n40T 5 n40d5 := (f5 n40d5 (U 16 128 [0x2191287216510333020333010403]) (by decide +kernel))
  exact lowSearch n40B q5 (by decide +kernel)
def n41T := 0x7f207f207f207f2
def n41R : List Nat := [0,1,2,3]
def n41E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem n41B : Bp n41T n41R n41E := by decide +kernel
def n41z0 : List SliceD := [(0xaaaa,3,[1,2,3],false),(0x3333,4,[3,0,2],true),(0xcccc,4,[2,0,3],false),(0xf0f,3,[3,0,1],false),(0xaa55,4,[2,1,0],false)]
def n41Z : List SliceD := n41z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : GoodSlices n41R n41T n41Z :=
  (show GoodSlices n41R n41T n41z0 from zCons (mkMap (m := 0x6431) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x2704) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x6214) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x2064) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6246) n0B n0L (by decide +kernel)) (zNil))))))
def n41C := (BC (C 10 33554432 20 [0x1200088606146480011940011940d4470000004000001000001800000000000]))
def n41X := cutIndex n41Z n41C
def n41t : Tabs := (n41C.flatten.map (mkCut true n41Z),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 10 8 8 n41X := mkDagCfgOf n41B n41tp (cutIndex_flat _ _) (by decide +kernel)
def n41w : Code := (J (J (V 405) (J (J (J (V 540) (V 608)) (J (V 610) (V 623))) (V 607))) (J (J (V 273) (V 447)) (J (J (J (V 105) (V 414)) (J (J (V 115) (V 257)) (J (V 422) (V 459)))) (V 334))))
def n41d3 := F Wd 607 ((U 1024 51 [0x19e6554e4465f72e626799553869]).take 11)
def n41x3 := (B n41d3)
def n41d4 := F Wd 607 (Y n41w 623 1024 [0x35b3e1539d4e6bd4e4bd4f2a723])
def n41x4 := (B n41d4)
def n41d5 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 6 := by
  have f3 := S n41cfg (nx := B []) (nl := 0) (Z n41T 2) rfl rfl
  have q3 : L n41T 3 n41d3 := (f3 n41d3 (U 16 128 [0x585]) (by decide +kernel))
  have e3 : 3 = n41d3.length := by decide +kernel
  have f4 := S n41cfg (nx := n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4 := (f4 n41d4 (U 16 128 [0x10011911ab0076076c432]) (by decide +kernel))
  have e4 : 6 = n41d4.length := by decide +kernel
  have f5 := S n41cfg (nx := n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5 := (f5 n41d5 (U 16 128 [0xc1e12222122321040d0baf01032022]) (by decide +kernel))
  exact lowSearch n41B q5 (by decide +kernel)
def n42T := 0x3ee03ee03ee03ee
def n42R : List Nat := [0,1,2,3]
def n42E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
theorem n42B : Bp n42T n42R n42E := by decide +kernel
def n42z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0x3333,3,[0,3,2],false)]
def n42Z : List SliceD := n42z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42Z_ok : GoodSlices n42R n42T n42Z :=
  (show GoodSlices n42R n42T n42z0 from zCons (mkMap (m := 0x6420) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x4602) n8B n8L (by decide +kernel)) (zNil)))
def n42C := (BC (C 4 8388608 22 [0x20008e40011000000400000]))
def n42X := cutIndex n42Z n42C
def n42t : Tabs := (n42C.flatten.map (mkCut true n42Z),[],[],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42tp : TabsP true n42R n42T n42t :=
  mkTabsP (cutsGood n42Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42cfg : Cf n42R n42T n42E n42t 4 8 8 n42X := mkDagCfgOf n42B n42tp (cutIndex_flat _ _) (by decide +kernel)
def n42d4 := F Wd 607 ((U 512 56 [0xdfe569d11]).take 4)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n42L : Lo n42R n42T 5 := by
  have f4 := S n42cfg (nx := B []) (nl := 0) (Z n42T 3) rfl rfl
  have q4 : L n42T 4 n42d4 := (f4 n42d4 (U 4 256 [0xe050]) (by decide +kernel))
  exact lowSearch n42B q4 (by decide +kernel)
def n43T := 0x2e772e002e772e
def n43R : List Nat := [0,1,2,3,4]
def n43E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,8,24)]
theorem n43B : Bp n43T n43R n43E := by decide +kernel
def n43z0 : List SliceD := [(0x55555555,4,[1,3,2,4],false),(0xaaaaaaaa,4,[1,2,4,3],false),(0x3030303,3,[0,3,4],false),(0xcccccccc,4,[0,3,4,2],false),(0xf0f0f0f,6,[4,0,1,3],true),(0xf0f0f0f0,5,[0,3,1,4],false),(0xff,3,[0,1,2],false),(0xffff,6,[2,0,3,1],true)]
def n43z1 : List SliceD := [(0xffff0000,4,[0,1,2,3],false),(0x44444444,3,[2,3,4],false),(0x5050505,3,[1,3,4],false),(0xaaaa5555,6,[1,2,3,0],false),(0x30303030,3,[0,3,4],false),(0xcccc3333,5,[0,3,2,1],false),(0xcccc,3,[2,3,0],true),(0xf00ff00f,6,[4,0,1,2],true)]
def n43z2 : List SliceD := [(0xf0f0,3,[3,0,1],false),(0xff0000,3,[0,1,2],false)]
def n43Z : List SliceD := (n43z0 ++ (n43z1 ++ n43z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43Z_ok : GoodSlices n43R n43T n43Z :=
  (zAppend (show GoodSlices n43R n43T n43z0 from zCons (mkMap (m := 0x84620) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x68531) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x64002) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x65813) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x29064) n38B n38L (by decide +kernel)) (zCons (mkMap (m := 0x84162) n39B n39L (by decide +kernel)) (zCons (mkMap (m := 0x642) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6294) n40B n40L (by decide +kernel)) (zNil))))))))) (zAppend (show GoodSlices n43R n43T n43z1 from zCons (mkMap (m := 0x18642) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x64310) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x64020) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x86428) n41B n41L (by decide +kernel)) (zCons (mkMap (m := 0x64102) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x84682) n42B n42L (by decide +kernel)) (zCons (mkMap (m := 0x4217) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x29964) n38B n38L (by decide +kernel)) (zNil))))))))) (show GoodSlices n43R n43T n43z2 from zCons (mkMap (m := 0x2164) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x10642) n8B n8L (by decide +kernel)) (zNil)))))
def n43C := (IC 16 (BC (C 16 134217728 18 [0x4800000781918c08002144000003800000b000000880031910006060000004000000200000000000040000002000000c000000c00000])) (IC 16 (BC (C 16 67108864 19 [0x440019de045414820d95d000467400115e041454400197c00000740019e800000540019b80000044001155000425000001d00064])) (BC (C 10 134217728 18 [0xe800209e08c413a000d678219acf042b5b40000022000d2740018e0000001e08963]))))
def n43X := cutIndex n43Z n43C
def n43t : Tabs := (n43C.flatten.map (mkCut true n43Z),[],[[]],[1,2,3,5,8,9,10,12,13,14,17,18,19,21],[0,4,6,7,11,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43tp : TabsP true n43R n43T n43t :=
  mkTabsP (cutsGood n43Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43cfg : Cf n43R n43T n43E n43t 42 14 18 n43X := mkDagCfgOf n43B n43tp (cutIndex_flat _ _) (by decide +kernel)
def n43w : Code := (J (J (J (V 405) (V 273)) (J (V 549) (J (V 608) (J (J (J (V 17) (V 65)) (J (V 327) (V 611))) (J (V 108) (V 239)))))) (J (J (V 334) (J (J (J (V 610) (J (J (V 623) (V 20)) (V 56))) (J (V 137) (J (V 210) (V 387)))) (J (J (J (J (V 74) (V 169)) (J (V 236) (V 260))) (J (J (V 278) (J (V 18) (V 21))) (J (J (V 109) (V 138)) (J (V 149) (V 230))))) (J (J (J (J (V 240) (V 241)) (J (V 242) (V 257))) (J (J (V 269) (V 276)) (J (V 317) (V 320)))) (J (J (J (V 322) (V 330)) (J (V 337) (V 367))) (J (J (V 368) (V 380)) (J (V 383) (V 407)))))))) (J (J (V 607) (J (J (V 540) (J (J (J (V 468) (V 481)) (J (V 555) (V 612))) (V 460))) (J (V 609) (J (V 518) (V 494))))) (V 447))))
def n43d3 := F Wd 607 ((U 1024 51 [0x895bf3b06c]).take 4)
def n43x3 := (B n43d3)
def n43d4 := F Wd 607 (Y n43w 623 1024 [0x13e0c0e9ad7e7c6b829a6b99ed35afc54d7bff32ed5578f98f529ebe62b4f87e96e096b16ec5d7cb7cae6f9eec6e0e6b706dadcc36b79f37e2af3030358b3328e,0x2bdf5b5cfa593bedafd574])
def n43x4 := (B n43d4)
def n43d5 := F Wd 607 (Y n43w 623 1024 [0xb2e63565e2af1ae0c0d35c45671a2f9994f8335a7c194a65f17ff4577abf7c0bc751785e96f833d6f835d8dc185d6e0cf9b83235b83156e63cdc1939b83328e,0x5705ba6b825a6b8deb22dd8a8bf62ad7db55ee52bdc857c368bfd4b2e57435c1cd35c44e9ae0c74d7be0fc68be632e0b554d7be632f3e])
def n43x5 := (B n43d5)
def n43d6 := F Wd 607 (Y n43w 623 1024 [0x145f6d3bdcbdf0dae3a965c11ec35c199d35c19f1ae0c6a6b83234d7063b4d7062a6b98f1ae0c9c6b83329f060e])
def n43x6 := (B n43d6)
def n43d7 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n43L : Lo n43R n43T 8 := by
  have f3 := S n43cfg (nx := B []) (nl := 0) (Z n43T 2) rfl rfl
  have q3 : L n43T 3 n43d3 := (f3 n43d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n43d3.length := by decide +kernel
  have f4 := S n43cfg (nx := n43x3) q3 e3 rfl
  have q4 : L n43T 4 n43d4 := (f4 n43d4 (U 64 85 [0x12aaaa8984925e]) (by decide +kernel))
  have e4 : 26 = n43d4.length := by decide +kernel
  have f5 := S n43cfg (nx := n43x4) q4 e4 rfl
  have q5 : L n43T 5 n43d5 := (f5 n43d5 (U 128 73 [0x11830600000418c18e0e8106240956405a2a022040102040812ac4083120ca896890e2b025449512544af6cb41bf5824aac5a559891250a155c544b06a5151b,0x102141020408105020408102000000811d0c7a4a1077209eb8280013a5a386ba1a3468d04f86821a09c820009e2c2834a391a3469276349ab020c3820a482aa,0x20a14285020408100006010419a411804d3740cd002040810204edf03020c1820e08103021c18128083840f0e032500a0820c0810280c13020e081040804082,0x408102000354a08382]) (by decide +kernel))
  have e5 : 41 = n43d5.length := by decide +kernel
  have f6 := S n43cfg (nx := n43x5) q5 e5 rfl
  have q6 : L n43T 6 n43d6 := (f6 n43d6 (U 128 73 [0x41804204083c20b021020a06102050808216080820008102011225c0902055b60225609122448154d408912244ae5ad1788160448906dc483640d983600d883,0x411e09f0001001140484111220a69104183021e08882569c107043008000081027808581040e603040800004441020418102040a3840416885041151c2cec78f,0x180e0000001142000b4828008b4a1686f003e2c0000008521040010204021018402125040c0820422582040a1020428b1122445000200080020008a0f443df8f,0x5021418508103020a14c070a163020a168000a142855c5c10704087850010284021418502147850414105081028502040810200000000008006001000c08000,0x4021020f02101840a103020810c16081010400102045e40107043e00204081048810200082c0840828184080424b08082020814204080408102fcf810814242,0x588d0a1392141850215e8502148870a143020a00004083c2851e14285080020102080800404002040418304000060408118040810204142050804081023c784,0x43921c03a060000b0201b1400088800e0000600091cf2800000000008000002840a1000f0ae41850a2c0856a6c2040e1428233380050a0a09918142850a10084,0x91421c88102e008152043060c0438c021c8870f203810f3c08118300910e1c8817738087]) (by decide +kernel))
  have e6 : 15 = n43d6.length := by decide +kernel
  have f7 := S n43cfg (nx := n43x6) q6 e6 rfl
  have q7 : L n43T 7 n43d7 := (f7 n43d7 (U 64 85 [0x2ea2cb2cb1861861861b81862cb2cbbecdf41ad1861862cb2cbc6bdb3186186c2ed72]) (by decide +kernel))
  exact lowSearch n43B q7 (by decide +kernel)
def n44T := 0x3c5c00003c5c0
def n44R : List Nat := [0,1,2,3,4]
def n44E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,0,8),(4,0,16)]
theorem n44B : Bp n44T n44R n44E := by decide +kernel
def n44z0 : List SliceD := [(0x55555555,7,[1,3,2,4],false),(0xaaaaaaaa,6,[1,2,3,4],false),(0x33333333,5,[4,0,3,2],false),(0xf0f0f0f,5,[3,4,0,1],false),(0x550055,5,[1,2,4],false),(0x11111111,4,[3,4,2],false),(0x3030303,4,[4,0,3],false)]
def n44Z : List SliceD := n44z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44Z_ok : GoodSlices n44R n44T n44Z :=
  (show GoodSlices n44R n44T n44z0 from zCons (mkMap (m := 0x84620) n20B n20L (by decide +kernel)) (zCons (mkMap (m := 0x86421) n11B n11L (by decide +kernel)) (zCons (mkMap (m := 0x26804) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x42086) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x60420) n5B n5L (by decide +kernel)) (zCons (mkMap (m := 0x42600) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x26004) n0B n0L (by decide +kernel)) (zNil))))))))
def n44C := (BC (C 11 33554432 20 [0x4001ac2000d210004508003184001870000010000002000005000001800000800000]))
def n44X := cutIndex n44Z n44C
def n44t : Tabs := (n44C.flatten.map (mkCut true n44Z),[],[],[6,7,8,10,14,15,16,17],[0,1,2,3,4,5,9,11,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44tp : TabsP true n44R n44T n44t :=
  mkTabsP (cutsGood n44Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44cfg : Cf n44R n44T n44E n44t 11 8 24 n44X := mkDagCfgOf n44B n44tp (cutIndex_flat _ _) (by decide +kernel)
def n44d7 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n44L : Lo n44R n44T 8 := by
  have f7 := S n44cfg (nx := B []) (nl := 0) (Z n44T 6) rfl rfl
  have q7 : L n44T 7 n44d7 := (f7 n44d7 (U 16 128 [0x4444a1914418417060404010503423323323421423310220]) (by decide +kernel))
  exact lowSearch n44B q7 (by decide +kernel)
def n45T := 0xf7370000f7370
def n45R : List Nat := [0,1,2,3,4]
def n45E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,0,8),(4,0,16)]
theorem n45B : Bp n45T n45R n45E := by decide +kernel
def n45z0 : List SliceD := [(0xaaaaaaaa,5,[4,2,3,1],false),(0x11111111,4,[2,3,4],false),(0xcccccccc,5,[2,4,0,3],false),(0x5050505,4,[4,1,3],false),(0xff00ff,5,[0,1,4,2],false),(0xffff,4,[2,3,0,1],false)]
def n45Z : List SliceD := n45z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45Z_ok : GoodSlices n45R n45T n45Z :=
  (show GoodSlices n45R n45T n45z0 from zCons (mkMap (m := 0x26481) n28B n28L (by decide +kernel)) (zCons (mkMap (m := 0x64200) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x48216) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x26040) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x60842) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x4286) n25B n25L (by decide +kernel)) (zNil)))))))
def n45C := (BC (C 6 33554432 20 [0x20000004000006000002000002800000000000]))
def n45X := cutIndex n45Z n45C
def n45t : Tabs := (n45C.flatten.map (mkCut true n45Z),[],[],[4,5,6,8,9,12,13,14,16,17,18,19],[0,1,2,3,7,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 6 12 20 n45X := mkDagCfgOf n45B n45tp (cutIndex_flat _ _) (by decide +kernel)
def n45d6 := F Wd 607 ((U 1024 51 [0x2256fd9553911]).take 5)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 7 := by
  have f6 := S n45cfg (nx := B []) (nl := 0) (Z n45T 5) rfl rfl
  have q6 : L n45T 6 n45d6 := (f6 n45d6 (U 8 170 [0xda4b66daed31245249248b001000000600010]) (by decide +kernel))
  exact lowSearch n45B q6 (by decide +kernel)
def n46T := 0xafdcafdfffdcafd0
def n46R : List Nat := [0,1,2,3,4,5]
def n46E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8),(4,2,18),(5,0,32)]
theorem n46B : Bp n46T n46R n46E := by decide +kernel
def n46z0 : List SliceD := [(0x5555555555555555,9,[4,5,1,3,2],true),(0xaaaaaaaaaaaaaaaa,5,[5,2,4,1,3],true),(0x3333333333333333,9,[4,5,0,2,3],true),(0x505050505050505,4,[1,4,5,3],true),(0xf0f0f0f0f0f0f0f0,6,[4,5,0,3,1],true),(0xff00ff00ff00ff,6,[5,0,4,2,1],true),(0xffff0000ffff,8,[1,0,5,3,2],true),(0xffffffff,7,[1,2,0,4,3],true)]
def n46z1 : List SliceD := [(0xffffffff00000000,7,[0,3,4,1,2],true),(0x1111111111111111,7,[4,5,3,2],true),(0x4444444444444444,6,[3,5,4,2],true),(0xa0a0a0a0a0a0a0a,4,[1,4,5,3],true),(0xaa55aa55aa55aa55,5,[1,4,5,0,2],true),(0x55005500550055,4,[1,4,5,2],true),(0xaa00aa00aa00aa,4,[5,2,4,1],false),(0x111100001111,4,[3,5,2],true)]
def n46z2 : List SliceD := [(0xaaaa0000aaaa,4,[1,2,5,3],true),(0x5555000055550000,5,[2,3,1,5],true),(0xaaaaaaaa55555555,9,[1,4,2,0,3],true),(0x55555555,6,[2,1,3,4],true),(0x5555555500000000,5,[3,1,4,2],true),(0xc3c3c3c3c3c3c3c3,8,[4,5,1,0,3],true),(0x3030303030303030,5,[4,5,0,3],true),(0xcc33cc33cc33cc33,9,[4,5,0,2,1],true)]
def n46z3 : List SliceD := [(0x33003300330033,4,[5,2,4,0],false),(0x333300003333,6,[0,5,3,2],true),(0xcccc0000cccc,5,[2,3,5,0],true),(0x3333000033330000,5,[0,2,5,3],true),(0x33333333,5,[0,2,4,3],true),(0xcccccccc,5,[2,0,3,4],true),(0x3333333300000000,6,[0,4,3,2],true),(0xf00ff00ff00ff00f,8,[5,4,1,2,0],true)]
def n46z4 : List SliceD := [(0x5000500050005,3,[5,4,1],false),(0xf0f00f0ff0f00f0f,8,[1,5,2,0,3],true),(0xf0f0,4,[3,1,0],true),(0xf0f00000f0f00000,5,[0,3,1,5],true),(0xf0f0f0f00f0f0f0f,7,[4,1,2,0,3],true),(0xf0f0f0f0,5,[0,3,1,4],true),(0xf0f000000000,4,[3,1,0],true),(0xff0000ffff0000ff,8,[1,5,2,0,3],true)]
def n46z5 : List SliceD := [(0xff000000ff,4,[0,2,1,5],true),(0xff00ff0000ff00ff,7,[4,1,2,0,3],true),(0xff00ff,4,[2,4,0,1],false),(0xff00ff00000000,4,[4,2,0,1],true),(0xffff00000000ffff,7,[4,1,2,0,3],true),(0xffff,6,[1,2,0,3],true),(0xffff00000000,5,[3,1,0,2],true),(0xffff000000000000,5,[3,0,2,1],true)]
def n46z6 : List SliceD := [(0x444400004444,4,[3,5,2],true),(0x1111000011110000,4,[2,5,3],true),(0x44444444,4,[2,3,4],true),(0x1111111100000000,4,[3,4,2],true),(0xa000a000a000a,3,[5,4,1],false),(0xaa000000aa,3,[5,2,1],false),(0x5555000000000000,4,[3,1,2],true),(0x3030000030300000,4,[0,5,3],true)]
def n46z7 : List SliceD := [(0x30303030,4,[0,4,3],true),(0x3300000033,3,[5,2,0],false),(0x33003300000000,3,[4,2,0],true),(0xcccc,4,[2,0,3],true),(0x333300000000,4,[0,3,2],true),(0x3333000000000000,4,[0,2,3],true),(0xf0f0000000000000,4,[3,1,0],true)]
def n46Z : List SliceD := (((n46z0 ++ n46z1) ++ (n46z2 ++ n46z3)) ++ ((n46z4 ++ n46z5) ++ (n46z6 ++ n46z7)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46Z_ok : GoodSlices n46R n46T n46Z :=
  (zAppend (zAppend (zAppend (show GoodSlices n46R n46T n46z0 from zCons (mkMap (m := 0x428b60) n12B n12L (by decide +kernel)) (zCons (mkMap (m := 0x36a481) n15B n15L (by decide +kernel)) (zCons (mkMap (m := 0x52a906) n22B n22L (by decide +kernel)) (zCons (mkMap (m := 0x658030) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x4391a6) n24B n24L (by decide +kernel)) (zCons (mkMap (m := 0x3608a5) n27B n27L (by decide +kernel)) (zCons (mkMap (m := 0x608b24) n30B n30L (by decide +kernel)) (zCons (mkMap (m := 0x8a526) n31B n31L (by decide +kernel)) (zNil))))))))) (show GoodSlices n46R n46T n46z1 from zCons (mkMap (m := 0x174b82) n32B n32L (by decide +kernel)) (zCons (mkMap (m := 0x436900) n6B n6L (by decide +kernel)) (zCons (mkMap (m := 0x462910) n7B n7L (by decide +kernel)) (zCons (mkMap (m := 0x658031) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x658a38) n33B n33L (by decide +kernel)) (zCons (mkMap (m := 0x650830) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x260491) n14B n14L (by decide +kernel)) (zCons (mkMap (m := 0x402700) n0B n0L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n46R n46T n46z2 from zCons (mkMap (m := 0x608531) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x914360) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x84a728) n36B n36L (by decide +kernel)) (zCons (mkMap (m := 0x86340) n3B n3L (by decide +kernel)) (zCons (mkMap (m := 0x172940) n4B n4L (by decide +kernel)) (zCons (mkMap (m := 0x52a778) n37B n37L (by decide +kernel)) (zCons (mkMap (m := 0x528106) n10B n10L (by decide +kernel)) (zCons (mkMap (m := 0x52a9a6) n22B n22L (by decide +kernel)) (zNil))))))))) (show GoodSlices n46R n46T n46z3 from zCons (mkMap (m := 0x260408) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0x406902) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x604318) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x718502) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x68502) n18B n18L (by decide +kernel)) (zCons (mkMap (m := 0x86314) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x156902) n17B n17L (by decide +kernel)) (zCons (mkMap (m := 0x34886a) n43B n43L (by decide +kernel)) (zNil))))))))))) (zAppend (zAppend (show GoodSlices n46R n46T n46z4 from zCons (mkMap (m := 0x240070) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x57a728) n44B n44L (by decide +kernel)) (zCons (mkMap (m := 0x2146) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x914162) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x72a748) n45B n45L (by decide +kernel)) (zCons (mkMap (m := 0x84162) n2B n2L (by decide +kernel)) (zCons (mkMap (m := 0x102146) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x5aa728) n44B n44L (by decide +kernel)) (zNil))))))))) (show GoodSlices n46R n46T n46z5 from zCons (mkMap (m := 0x800562) n19B n19L (by decide +kernel)) (zCons (mkMap (m := 0xa2a748) n45B n45L (by decide +kernel)) (zCons (mkMap (m := 0x40296) n25B n25L (by decide +kernel)) (zCons (mkMap (m := 0x120487) n9B n9L (by decide +kernel)) (zCons (mkMap (m := 0x22a748) n45B n45L (by decide +kernel)) (zCons (mkMap (m := 0x8526) n21B n21L (by decide +kernel)) (zCons (mkMap (m := 0x102946) n23B n23L (by decide +kernel)) (zCons (mkMap (m := 0x112784) n28B n28L (by decide +kernel)) (zNil)))))))))) (zAppend (show GoodSlices n46R n46T n46z6 from zCons (mkMap (m := 0x402710) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x516300) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x64310) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x152700) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x240071) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x200471) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x112740) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x516102) n0B n0L (by decide +kernel)) (zNil))))))))) (show GoodSlices n46R n46T n46z7 from zCons (mkMap (m := 0x46102) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x200406) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x120407) n8B n8L (by decide +kernel)) (zCons (mkMap (m := 0x6314) n0B n0L (by decide +kernel)) (zCons (mkMap (m := 0x104702) n1B n1L (by decide +kernel)) (zCons (mkMap (m := 0x116502) n13B n13L (by decide +kernel)) (zCons (mkMap (m := 0x112146) n0B n0L (by decide +kernel)) (zNil)))))))))))
def n46C := (IC 240 (IC 112 (IC 48 (IC 16 (BC (C 16 268435456 18 [0x240000028000004400000a0000008000000a800000ac00000e40000040000006c00000680000060000001000000340000004000000c00000])) (IC 16 (BC (C 16 268435456 18 [0x200000084000001800000b4000007c00000090008d090008c080000054000001c00000090006b9400000250006b14000007000000b800000])) (BC (C 16 268435456 18 [0xd400000560b06a29000600a0b26b3900045260816b0500045560aa8f25000687500022990004738000000208f890a0b36b00000009c00000])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0x250006a4a0a16af1000431a0a1876d000230208c890a0b06bc8000000a08d6b690006225000697e0a98e2a06160290006258000007e0698e])) (BC (C 16 268435456 18 [0x6a0826446081474500041560b26ae0000007900063c0000006500063dc000000208e892a060612606a6bf900047760824471000235100065]))) (IC 16 (BC (C 16 268435456 18 [0x2a0896329000615606a8aed000226900060020a98d550006a95000427500020be08d47110008a860a16a8d0004289000473c00000120aa8f])) (BC (C 16 268435456 18 [0x6a041626e02368ee062440a0616b11000880208d897e06a8e920a56a2a0856359000670208789290006a45000437e08e6a5608a6a2900063]))))) (IC 64 (IC 32 (IC 16 (BC (C 16 268435456 18 [0x208f8db90006b98000008c0000088000000208f8e010008f4e08d424d00042bd000470208e8f5d0006b310008d26068697d0008e0208589])) (BC (C 16 268435456 18 [0x5e0656b5e06b63560416aba06b67020828c0208f815e0616b5e08d6b99000210208f690208f855e0a56b2606b6930000007d0008c2606968]))) (IC 16 (BC (C 16 268435456 18 [0x4d000411100021ba06b637e0668e7e0658e020828d010008d7e0a28e50000007e0a18e0a0b16b0208f210208f655e0856b020858c4d00040])) (BC (C 16 268435456 18 [0x208c814a0816a1a061870208c690208c850208c8e490006a910006a1900087f800000010008c7e08e227e0218e7e08e62020858d7e0618e])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0xa50006aa606a8a7a0636b020a58e2a08562020a28e020a18e2a08962010008e7e08c8e0208c210208c65020858f120ad88b900068020828f])) (BC (C 16 268435456 18 [0x4500045be047634500047f204347020b162020828e2606b6a1a0878f5e06b8e460866295000661a08f876606b631100063e1000474c00000]))) (IC 16 (BC (C 16 268435456 18 [0x4a06a694a06a8a020b26001000808606a8a850006a7e0a58e8d00045110008d860816a020b365020858e4d0004345000644500066be04761])) (BC (C 16 268435456 18 [0x660636b720682346085438e04564920856a7e08e690208e694a06a811a08761020b3694a08d6a890002195000457e0628ebe061475100021])))))) (IC 112 (IC 48 (IC 16 (BC (C 16 268435456 18 [0x8d0006411000678d00066020b3610a06b8d0a06b8ca60856a02085696e06823960456696066458606a81110008f0a08c6b0208d69f900021])) (IC 16 (BC (C 16 268435456 18 [0xf5000237e08e467e08e44da06923cd0004645000606e0882345000626e08b237e0a68ebe08e479e0896a7e08e617e08e650a06b8e1100064])) (BC (C 16 268435456 18 [0x9e06a8a950006402082639e08a6a3d00021120a563860686a2a0816a0a06b611208f22190008401000827e08e2189000236e06b237e08e66])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0x21000657400000090008f7d00069020698c49000811900061010006948000004a06a8d9d0006a01000850a06b63110002011000220208221])) (BC (C 16 268435456 18 [0x9100085b9000218500081650006b71000686d000216d00020bd00061f0000001a0618f9e089815500089d000000e80000075000691a08f61]))) (IC 16 (BC (C 16 268435456 18 [0x6d000681a0a38f640000029000690208169550008b1a0b061020698ea5000857e065697e061697e0ad447e0696a7e06a69020698fec00000])) (BC (C 16 134217728 18 [0xd20008fa4001141031b48206169fc0d2c3b4001181034c38208769940d302681a5841034c1e90004334112c3a4001054800358208369]))))) (IC 64 (IC 32 (IC 16 (BC (C 16 268435456 18 [0x20a58cbc000005c000002c00000020a98c4900088190008c020216961000420206967090008402067694a08d81020656978000000206963])) (BC (C 16 134217728 18 [0xba000cf7400196f055b2dd00063bc14ac7782cd84c80047fd00065fc156cb7400186f055b08a08d8c041191b7400236f055c68208d8c]))) (IC 16 (BC (C 16 268435456 18 [0x5e0a18e6d0006bf4000000a0a18ed800000020a18fc4000009d0008969000640a0ab8da400000b9000605d000851d0008d5d000819000000])) (BC (C 16 268435456 18 [0x7d00022020218f7d00021b900063790006b020658f5d0008e7d000627d000617d00066020818f090008e490008a0a0a68e020a58fcc00000])))) (IC 32 (IC 16 (BC (C 16 268435456 18 [0x850008a0a0b361020af81860a38a0a0b061020ac819d0008a19000839500047bd0006309000610a0ab6101000810a0a68f0a0a18f0a0a98f])) (BC (C 16 268435456 18 [0x1a0af890a0a1640a0b164090006409000630a0a6631900089020a583020ae830a0b163020ad8301000839e0a68a1d0008e9e0a38ad900021]))) (IC 16 (BC (C 16 134217728 18 [0x4162c6040018ff058b3020b061120010204001844800330a0b1660415d0e082b61c080043ca0b3690415f0a082b2164800349900069])) (BC (C 16 268435456 18 [0xb000000090002301000210900086020b267020b16701000677e0b162020b065490008d01000650a0a18409000830a0a683020a563020b263])))))))
def n46X := cutIndex n46Z n46C
def n46t : Tabs := (n46C.flatten.map (mkCut true n46Z),[],[[]],[4,6,7,8,9,10,11,13,15,18,19,20,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,38,39,40,41,42,43,45,47,50,51,52,54,55,56,57,58,59,61,63],[0,1,2,3,5,12,14,16,17,21,37,44,46,48,49,53,60,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 480 46 18 n46X := mkDagCfgOf n46B n46tp (cutIndex_flat _ _) (by decide +kernel)
def n46w : Code := (J (J (J (J (J (J (J (J (J (V 302) (V 332)) (J (V 455) (V 161))) (J (J (V 203) (V 220)) (J (V 402) (V 512)))) (V 613)) (J (V 476) (J (J (V 581) (V 597)) (J (V 614) (V 292))))) (V 608)) (J (J (V 184) (J (J (J (V 598) (J (V 464) (V 509))) (V 540)) (J (V 606) (J (J (V 588) (V 123)) (J (V 390) (V 442)))))) (J (V 610) (J (J (V 604) (J (V 603) (V 391))) (V 273))))) (J (V 447) (J (J (J (V 558) (J (J (V 88) (J (V 69) (V 90))) (J (V 174) (V 450)))) (V 607)) (J (V 518) (J (V 612) (J (J (V 76) (J (V 301) (J (V 353) (V 511)))) (J (J (V 594) (V 527)) (J (V 568) (V 589))))))))) (J (J (V 549) (J (V 405) (J (V 334) (J (V 579) (J (V 285) (J (J (J (V 38) (V 205)) (J (V 308) (V 496))) (J (J (V 501) (V 560)) (V 571)))))))) (J (V 586) (J (J (V 609) (J (V 362) (V 611))) (V 623)))))
def n46h : Code := (J (J (J (J (J (V 9) (J (J (V 18) (J (J (V 197) (J (J (V 91) (V 257)) (J (V 271) (J (V 458) (V 24))))) (V 19))) (J (J (J (V 243) (V 75)) (V 151)) (J (J (V 96) (V 205)) (J (J (V 210) (V 167)) (J (V 264) (J (V 80) (V 92)))))))) (J (J (J (J (J (J (J (V 193) (V 253)) (J (V 282) (J (V 191) (V 266)))) (J (J (J (V 397) (V 400)) (J (V 404) (J (V 40) (V 62)))) (J (J (J (V 111) (V 136)) (J (V 150) (V 156))) (J (J (V 185) (V 188)) (J (V 199) (V 203)))))) (J (J (J (J (J (V 213) (V 219)) (J (V 230) (V 234))) (J (J (V 236) (V 244)) (J (V 245) (V 265)))) (J (J (J (V 268) (V 272)) (J (V 301) (V 304))) (J (J (V 305) (V 308)) (J (V 313) (V 316))))) (J (J (J (J (V 329) (V 333)) (J (V 375) (V 396))) (J (J (V 401) (V 411)) (J (V 412) (V 416)))) (J (J (J (V 420) (V 421)) (J (V 440) (V 462))) (J (J (V 473) (V 477)) (J (J (V 69) (V 104)) (J (V 105) (V 110)))))))) (V 118)) (J (J (J (J (J (J (J (J (V 112) (V 132)) (J (V 134) (V 138))) (J (J (V 143) (V 146)) (J (V 147) (V 148)))) (J (J (J (V 164) (V 172)) (J (V 174) (V 176))) (J (J (V 177) (V 178)) (J (V 180) (V 181))))) (J (J (J (J (V 190) (V 221)) (J (V 222) (V 237))) (J (J (V 246) (V 250)) (J (V 252) (V 259)))) (J (J (J (V 269) (V 274)) (J (V 276) (V 277))) (J (J (V 283) (V 284)) (J (V 293) (V 295)))))) (J (J (J (J (J (V 298) (V 323)) (J (V 324) (V 328))) (J (J (V 350) (V 351)) (J (V 352) (V 358)))) (J (J (J (V 359) (V 362)) (J (V 363) (V 374))) (J (J (V 381) (V 391)) (J (V 403) (V 417))))) (J (J (J (J (V 428) (V 431)) (J (V 432) (V 437))) (J (J (V 438) (V 450)) (J (V 463) (V 464)))) (J (J (J (V 467) (V 474)) (J (V 475) (V 479))) (J (J (J (V 58) (V 98)) (J (V 101) (V 106))) (J (J (V 117) (V 122)) (J (V 127) (V 130)))))))) (J (J (J (J (J (J (J (V 131) (V 139)) (J (V 140) (V 145))) (J (J (V 154) (V 159)) (J (V 161) (V 163)))) (J (J (J (V 170) (V 184)) (J (V 186) (V 187))) (J (J (V 198) (V 201)) (J (V 202) (V 211))))) (J (J (J (J (V 212) (V 217)) (J (V 220) (V 223))) (J (J (V 229) (V 249)) (J (V 258) (V 260)))) (J (J (J (V 262) (V 263)) (J (V 267) (V 275))) (J (J (V 278) (V 280)) (J (V 281) (V 285)))))) (J (J (J (J (J (V 286) (V 287)) (J (V 288) (V 294))) (J (J (V 299) (V 309)) (J (V 314) (V 322)))) (J (J (J (V 330) (V 336)) (J (V 337) (V 343))) (J (J (V 344) (V 345)) (J (V 347) (V 349))))) (J (J (J (J (V 355) (V 356)) (J (V 367) (V 369))) (J (J (V 370) (V 371)) (J (V 372) (V 379)))) (J (J (J (V 380) (V 382)) (J (V 383) (V 385))) (J (J (V 387) (V 388)) (J (V 392) (V 399))))))) (J (J (J (J (J (J (V 402) (V 405)) (J (V 410) (V 413))) (J (J (V 414) (V 415)) (J (V 418) (V 423)))) (J (J (J (V 424) (V 427)) (J (V 433) (V 434))) (J (J (V 435) (V 439)) (J (V 442) (V 444))))) (J (J (J (J (V 445) (V 446)) (J (V 449) (V 452))) (J (J (V 454) (V 455)) (J (V 456) (V 457)))) (J (J (J (V 460) (V 461)) (J (V 466) (V 468))) (J (J (V 470) (V 471)) (J (V 472) (V 476)))))) (V 45)))) (V 307))) (J (J (V 8) (V 56)) (J (J (J (V 303) (J (J (V 128) (V 247)) (V 208))) (J (V 228) (J (J (V 224) (J (V 42) (V 51))) (J (J (V 72) (V 144)) (J (V 189) (V 239)))))) (V 14))))) (V 36)) (J (J (V 13) (J (J (V 302) (V 7)) (V 2))) (J (J (J (V 6) (J (J (V 15) (J (V 83) (J (J (J (V 241) (V 361)) (V 153)) (V 225)))) (J (J (J (V 353) (J (V 200) (J (V 376) (V 162)))) (J (V 88) (V 194))) (J (J (J (V 34) (J (V 183) (V 196))) (J (J (V 310) (V 331)) (J (V 395) (V 407)))) (J (J (J (V 419) (J (V 93) (V 107))) (J (J (V 115) (V 152)) (J (V 226) (V 231)))) (J (J (J (V 232) (V 251)) (J (V 273) (V 325))) (J (J (V 342) (V 365)) (J (V 406) (V 441))))))))) (V 124)) (J (V 10) (J (J (V 54) (V 306)) (J (J (J (V 312) (V 192)) (J (J (J (V 30) (V 78)) (J (V 94) (V 173))) (J (J (V 317) (J (J (V 448) (V 453)) (V 79))) (V 39)))) (V 65))))))) (J (J (J (V 0) (J (V 20) (J (J (J (J (V 27) (V 28)) (J (J (J (V 32) (V 50)) (J (V 52) (V 68))) (J (J (V 84) (V 209)) (J (V 214) (V 377))))) (V 364)) (J (J (J (J (J (V 389) (J (V 165) (V 169))) (J (J (V 289) (V 334)) (J (V 393) (V 408)))) (J (V 73) (V 86))) (J (V 61) (J (J (V 44) (V 256)) (V 81)))) (J (J (V 31) (J (J (J (J (V 469) (V 100)) (V 21)) (V 29)) (J (J (V 25) (V 66)) (J (V 121) (V 129))))) (J (J (J (J (V 149) (V 157)) (J (V 160) (V 182))) (J (J (V 255) (V 335)) (J (V 340) (V 429)))) (J (J (J (J (V 102) (V 114)) (J (V 206) (V 240))) (J (J (V 248) (V 291)) (J (V 319) (V 339)))) (J (J (J (V 348) (V 354)) (J (V 390) (V 394))) (J (J (V 398) (V 451)) (J (J (V 35) (V 46)) (J (V 70) (V 76)))))))))))) (J (J (J (V 1) (V 59)) (J (J (V 125) (J (J (J (J (J (J (J (V 97) (V 103)) (J (V 109) (V 120))) (J (J (V 133) (V 141)) (J (V 142) (V 155)))) (J (J (J (V 171) (V 175)) (J (V 179) (V 204))) (J (J (V 233) (V 235)) (J (V 238) (V 261))))) (J (J (J (J (V 270) (V 279)) (J (V 315) (V 321))) (J (J (V 326) (V 332)) (J (V 341) (V 357)))) (J (J (J (V 360) (V 368)) (J (V 373) (V 378))) (J (J (V 386) (V 409)) (J (V 422) (V 425)))))) (J (V 37) (V 74))) (V 216))) (V 12))) (V 480))) (J (J (J (J (V 4) (J (J (V 126) (J (J (J (V 60) (V 82)) (J (V 218) (J (J (J (V 426) (V 443)) (J (V 447) (V 459))) (V 23)))) (V 71))) (V 16))) (J (J (J (J (V 227) (J (V 41) (V 320))) (J (J (J (V 89) (V 297)) (J (V 300) (J (V 64) (V 87)))) (V 113))) (V 38)) (J (J (V 22) (J (J (J (J (V 338) (V 346)) (V 48)) (V 95)) (J (J (V 53) (V 63)) (J (V 254) (J (J (J (V 465) (J (V 478) (V 67))) (V 26)) (V 99)))))) (V 123)))) (J (V 47) (V 3))) (J (J (J (J (V 215) (J (V 366) (J (J (V 158) (J (V 57) (V 166))) (J (J (V 318) (J (V 119) (V 384))) (J (J (J (V 33) (V 90)) (J (V 108) (V 116))) (J (J (V 137) (V 168)) (J (V 195) (V 242)))))))) (J (V 17) (V 49))) (J (J (J (J (V 85) (J (J (J (J (V 290) (V 292)) (J (V 296) (V 327))) (J (J (V 430) (V 436)) (V 55))) (V 311))) (J (V 135) (V 77))) (V 5)) (J (V 207) (V 43)))) (V 11)))))
def n46d3 := F Wd 607 ((U 1024 51 [0x24a6fd6132a5f896106fe60709bf586606fd612f4b897e4a8e26192a2e830ae]).take 25)
def n46x3 := (B n46d3)
def n46d4_0 := F Wd 607 (Y n46w 623 1024 [0x1b337e001f598cbbd535994657c1e64410fecd10982afb344260a3ecdc8813fd86e6476535f3b464f921a20b3f1fedce9bc97e98db7f6347bc84c3ed8fc51023f,0x29a417fecc65dee9accacbef619833ceca0765e98bf0ca0607c330679d975bcedfaf476585f3b4df1dc5fddc3f4ce66dfda76530f3b29179d9483ced17de426,0x2dfc8297f0dfcc6377c466b37f20cc4ffd864403b464f909efb4b1e51091fb37f26623fecd2e423becd253e4237ecc64f60645ef9218c9988cfb1f8a210ff6e6,0xb3df2fb0d37c947c319245f037335ec31987e28c0f86322ffe067238c972f7c966e9833e1bf92cbf0dfc964f863258fe18c9be8])
def n46d4_1 := F Wd 607 (Y n46w 623 1024 [0x2c661f8a5ccafb31afca1954cbcc6fb319c7ec319cf8fc33df6fb0cefaf17c31a0cf3b1a0af3b19d6f38cee650c64c27c0dcc9786fe4affc37f257be064399a4,0x1652cbebeda5dfdce32b0ffac142aba65f66324a3fc2cc64b1fc31937cf6cc64bcfb6])
def n46d4 := (n46d4_0 ++ n46d4_1)
def n46x4 := (I 64 (B n46d4_0) (B n46d4_1))
def n46d5_0 := F Wd 607 (Y n46w 623 1024 [0x12134344261f411fb32973dfe195de9d94637a9a1a2130fa087d9ba977b0dd4bb3434b909a1ba88a603bedcc9a42686884c3e815f66884c3e80ff6655ea9803f,0x587e2890ca0c68f771d7eec6ddc51fb9f9e93bde677303feedf7fdcf32634d8fb1a63bd8cbd6346d790ed10b2f261f6cca213047f66eaf02437221302bf6e64d,0x4aa65e4865107cf86577a7ca6b374a2432884c21fd99418cbd213081f63f1dcf326903dfb32884c19fd99a8e39c657c21ba7be205bf66e4be04ff61b992f90c6,0x594a75fc32967d82abbd204355de991f0dd2c66a23b2829d957a637c346eb1bb16fa3b3077b1c7ffbb8b3d29d8c973b])
def n46d5_1 := F Wd 607 (Y n46w 623 1024 [0x2973bfeee285e8d3b2e001ce33e07142d201d97189e48650632f498086577b7486577ba63eb329532f865280219417c20e3d60ca9dba58cd463feee285577aa6,0x2c65c878432baf9ec32973b28367d8977de38cdf8effac14dffc5c7385dc03b2e3f4ecb928738f181739de77247b98ce511dff5829b9c785197a1d983bd8e3ff,0xbdcfc5061439991d7bc373269d94200765a9af9da3dd8db9f8ee799ac6600f4eca317ceca303c90ca0c65e93010ca211ff0ca210fe4d6652e76506802196337e,0x165f1f634])
def n46d5_2 := F Wd 607 (Y n46w 623 1024 [0x1723b192e76335e934d66e9632abbd86fd7a5f2194b9d941a657c328c6f86518bf0cf7c768f7636e7e2e633df319ca30bb991da3dd8db9f8ee7992e7652cbe426,0x2dd281d94159b0166fe446627fecc64f484f7d99df51099fb3297d2123f66e94f61ba53311ff66323b19251e4233ecca0d661f7eccaaef46ffb32abbd173ecc6,0x92c5357d2161f6977de38cdf961a3758dfc8ecc1dec71ffa55e1ba52cbf0d1bac6fe40edfc976c374a10086fe4d4abe1ba7be3b7f252fc8cd6677d47652fa48,0x271971fff0ca5f4f5f86326cfb03269021a3dd8db9f8ee79934caf863231be1ba5181f03269c64d4a3cbdf])
def n46d5_3 := F Wd 607 (Y n46w 623 1024 [0x4d47263f0c6723b192ebe8ff26a55f0d3529f863391d8c974a3e19a8f1f9da3758dd8f7d8c6633117b18ce4764fd6329463923f771e7a53b1937c218c949f7a4,0x58c9759be18c963f86ea3b752eb17c3191d8c976fa1bf92c1f0d1efac1b993619df540219df528df0d1eedfdbcb1e534eca802fb0cb8ecbd0ecb98cbd1a99fc3,0xba60cf3b74c17e7ff3ae3b1a04f3b19dc03b1bbe3b198c673f1e76e975bcedd2eafa8660bf632eafa5838cb98bf86327a4374a617e3fcea3b296df5e18c968f8,0x450a55e3fa9576902cffac1429731fecc63b2804637d99415a61fd99414c2fb3])
def n46d5_4 := F Wd 607 (Y n46w 623 1024 [0x14abc374a597e1955d5df86325db0caae997c3193528f7b619dcc97cb374b19a88eca0abc32abbd3dfecca5f03afecca55e19415a74fd994ab999f66f7f52ae40,0x1652f0ca5da99fd996337e40eca5865056a65f665c82a63f666fc960a55d66f8652aa5e00b32f1fa07660df4b0ca54cbfc2cca55d1ffb346eb18c8eca518e3ff,0xb282b53afb329574e7ecca55e19415a9c7d9ba51d94abc374a0765056afb6])
def n46d5 := ((n46d5_0 ++ n46d5_1) ++ (n46d5_2 ++ (n46d5_3 ++ n46d5_4)))
def n46x5 := (I 128 (I 64 (B n46d5_0) (B n46d5_1)) (I 64 (B n46d5_2) (I 64 (B n46d5_3) (B n46d5_4))))
def n46d6_0 := F Wd 607 (Y n46w 623 1024 [0x4a5c87d0ca522980efb3297c08067d994a453011f6652f812197221f00df665c43e017ecca55dec32957668652e43e8652914c01fd994be0400becca5229800f,0x5d4b9219710f811fb32973b2976bd866fcc660e47660973b2952f3b4d4afceceecb97812194b9d9418ca5dacd0ca63297229810fb329577b0dd4b92194abb343,0x11f6ccb91024fb329577b0ca5f024329573b282b59a197263297632d7a43e8652914c0bfd99723b297202df66eb91d94be0486e4be13432e443e057ecdd723b,0x2e3af798cf38a3de3f41277978c0fef1e64be1d94a8779d94a7cf9d94b403b79ba53194ac65358caf084d0ca5f02ff])
def n46d6_1 := F Wd 607 (Y n46w 623 1024 [0x1568021ba5352af867765c97c2194ad9f60e32e53b46ea69dba540090dd298ca526002dfb31b73f14c65373ea7652a35fe43296810dd2890ca69bd8d1a5f0987d,0x125d2194a4d34329721f29acca5229844fb3198ca0112194159a194426865e90f841fb32884c207d99415acc1f7d994d21307bf66505660d3ec7992b7c0bfecca,0x4eca55c7cd8f86e9633511d9dd9bf20c6901c81720b08250f6f375e716f9dd975fd29dba7766a263282ae7652acde7652af8ecab1955de92194a7652aecd0ca5,0xb2d7a4ba432e441e3e197263297632d7a4d31f5994a411becca53b3bb29577b0ca5])
def n46d6_2 := F Wd 607 (Y n46w 623 1024 [0x5bcdd79c7de7765dbb2d5feecbd376576b196af9e9ce32ef0ecbd3d3ceca6cfa729ac7016bd201db5e991e4865e90a7f865af48527c328980865c98ca5c9743e,0x5c89fbb90bf77fddc51eff3c747a4bf7a32f7a2ff298cb7bec65b7f69d94d001d972632975f1d9dd972f03b2e632f4632bb1ff771479a407205c8259f80520b0,0x1385dc063923dc97c838f76605c76901c81720b06f374b98cbb808ed203902e4160de6e94b9d94bacde7652a1e76529fe7])
def n46d6_3 := F Wd 607 (Y n46w 623 1024 [0x4eca6a55e76f374eecab5e9cf326f87651e9e76534caf2432898026b32e4be09df665c8eca5ce71eb029a4137eccb924ff0ca632ab9d95bb2abb5ec7f8b97c3e,0x1dcbb9929e3af806e64adf21972543be197253e7e19725a04379ba5c8ecb929dbcdd298ca55cede6e9418d1eec6dcfc7765db9e64c650563297632958f69d9500,0x14a7cfc32e4a7652ae7650569d956bd20b9f665c94eca55ceca0ad3b2ad7a416fecca55dec319c97c863269d94be048652ae765056b369acd1bcc678fc5dbb394,0x25c97c17bec52b482efd8c49ee4be432e])
def n46d6_4 := F Wd 607 (Y n46w 623 1024 [0x464427becc64d212bf6652a59e487d9ba5108ffb319348437d994d4faf841fd994ad2103f62e4be0fff665cf77af83f7d994abbd8652f812194ab9d9415acd74,0xc3294eca55cf7f865053dbe19414f4f866a38e719729d9a8e6346eeedfc9a76e9500233599415acc527d9ba50476504a76e94c652bd24374a632948cd80b3,0x13bb37edd9720c6506afd4edd3bb35131941573b282ac1ed8652ae765056a6df0ca55ceca0ad5f4374a6a55f0cab521f865573b2abb5ec32973b283194bb4fff,0xae416104a9ede6e94abc3295759be1941560f86e940ed20977e03902e412cfc16104a9ede6ebce3ef])
def n46d6_5 := F Wd 607 (Y n46w 623 1024 [0x9dc1fd7850a569021ba534caf8695e8647c3297c0c1f25994ab96ff6632690b5fb329572d3eccb94857fd99bf319720766fc961ba58cd44765063480e3295766,0xbbbb193193f776528ad3b74a801d96a67ef618ce47672897c8652c1e7953d94d3ffe18cc65008f4f8652b4e9f865c94eca55e7d8652b4ccf82e4a7295e872957,0xa6a67f0cb929d94ab80218c985327ed5f43193528f86e9633518dd3bb351c8ed203902e412bfc160de6ebce3df3bb3c04a7652afbc2194be091fc32ad487e1a3,0xb295a9cfc3295a9c7c3295a9bfc379ba53194ad5f619])
def n46d6_6 := F Wd 607 (Y n46w 623 1024 [0x94aa97c7f9d6319cc6e97c7d8de6e9df58d1ba831972011d8cbe8764fd418ca094632fa7eecbe7fbb3bea53bfebc2852bd0ec6dd94025db0dd282804319293e4,0x77660efdd93f776529b973bd30a66bd4eca64fceca643d78652aeb4fc3294eca55d67f83905814abacdf0ca53b295758be254f652ac1f0dd28e7205c82c1bcdd,0x594af4868dd63198e49fdd8c58cc35ec65008eca65fceca65bcee44fddc85fbb8fff77fddddfbbb1b7714fee28f4a7ef4a3ef49fef7f9e3a3d25fbd197bd17f9,0x114])
def n46d6_7 := F Wd 607 (Y n46w 623 1024 [0xb2e80fd8cba02f61c82c0bb80c67765d94633bb2e7efd8cb8fd632e4a30b9cef472e4cd7ac32e4c9fc32e4c87c374b931bf0cb9589f866a3b721ff7714295e84,0x9d97250f2efc07205c82c1bcdd37e63923f77227eee42fddff7777eeec6ddc53fb8a3d29fbd28fbd27fbdfe78e8f497ef465ef45fe77660df7319740bec677,0x573b4abb5e991f665c96194ab67977f665c96194ab5f973f66e9bf1da3758c663927f7631633117b1986bdc76e96374bb28765c8050cb932ff0cb932df0cb8fd,0x129576bd2059a5])
def n46d6_8 := F Wd 607 (Y n46w 623 1024 [0x6ccd476e213f677eeec6de53f7a51f7bfcf1d0b98ce512c3351c766a353fb87cfd9972537becceecbb289681666a3b70d8fb3295786504ad9f6ce029577a40,0x1866a39a5f877eef29fbdfe2e7bbce7430dffceb98c677018cc29f94631b76339f8f633947bbd1ce32e697d606e64ad83cc95a8d7c1c65ca8bff966728950ef,0xb19a88effbb8a3cd203902e4029058379ba529d95dc5e194abacdf0caaeae7c374eecd44c7fd7850a5632bb8bb6194abafa1ba5352af7b665c9512fb319c9a6f,0xb74a09a957d99a8e493fd99a8e50cd44ba4bf667766fdbb2e412f8599bf2586e9])
def n46d6_9 := F Wd 607 (Y n46w 623 1024 [0x165c952ffb3295786504ad005997254b3ecca55d2bf])
def n46d6 := (((n46d6_0 ++ n46d6_1) ++ (n46d6_2 ++ (n46d6_3 ++ n46d6_4))) ++ ((n46d6_5 ++ n46d6_6) ++ (n46d6_7 ++ (n46d6_8 ++ n46d6_9))))
def n46x6 := (I 320 (I 128 (I 64 (B n46d6_0) (B n46d6_1)) (I 64 (B n46d6_2) (I 64 (B n46d6_3) (B n46d6_4)))) (I 128 (I 64 (B n46d6_5) (B n46d6_6)) (I 64 (B n46d6_7) (I 64 (B n46d6_8) (B n46d6_9)))))
def n46d7_0 := F Wd 607 (Y n46w 623 1024 [0x55abe241725f2e90cb97c3b29a43e82e4be02fe02fd997253b2957241725f34d0ca690fa0b92f80bf809f6652ae400feccb929d94ab920a56934d0ca690f801f,0xeeca098cadc69d94d7a4865348cd0ca690fa194d205be087d994ab900efb32e4a7652ae48653487c057d99725f009fb32e4a4865c97c3e01beccb929d94ab9ca,0x82ff665c97c8653480b7d9983cdd725f2197252432e4be1f02bf66eb92f90cb929d94ab9dba9a4865cbe1d94d21f023f6660e4be432e4765c94eca6329573b30,0x18652b49a60b7ecdd297c870374a5f0987db32e4be049f665c97c067eccb92f80c7d997253b29573b282569d94ad7a48652b48cd0cb92f87653487d0ca56902df,0x1652b4974])
def n46d7_1 := F Wd 607 (Y n46w 623 1024 [0xc32e4be1d94d2698facca53b2957229acca095a40fbecca569bfe187d994ada005ff665c94eca55cedd298d1c0e382e3858381ba52b4eca56af8ecab5e902df,0x1295b40865c8ecb929d94c652ae76901c81720b06f33079baf38dbca632be8c65301a765357c7677656ecab5e92194be60219725f0eca692e90cb9319725f078f,0xb295a4157ecca56f8277d9972539c295be4329a4137ec71bccc0b98d1c0e382e3819840dd2edd9770129dc89ef390bdeff40748232f822ff295be43295a6ffc3,0x2de6e94c652b490ca5f3004d6])
def n46d7_2 := F Wd 607 (Y n46w 623 1024 [0xa56037c8652b482e7d994ad20b7f663256f90cb929d94ab9d9412b4eca56bd243295a466d359c0dd2e4a768de633c7e2f1e65bb29b9f56329771be43295b4026,0x1b32e4a7652ae76504ad3b295af490ca56919ae9665c97c1ebeccb92a4ff0cd4723b2958dff21972520f1f665c94eca55c839fd8a56f82f7d99725395f4561,0x94ad4dbceca56af8ecab5e9d94d3ffc8cd668d3194dcfa9d94bb9e43296810dd28eca52602cc64be13df6652b7c217ecca5dc6f841fd8a56f83ffd99725f07ef,0xb295a42bfecca55e19418ca095b0cb929d94ab9d94ab079dba7766a263286ed1c0e382e3858384a9ee06e94ad3b])
def n46d7_3 := F Wd 607 (Y n46w 623 1024 [0xb74a5632bb8d3b295abe7b0ca56cfb052b4edc0a56bd20434ad7a647c3295a5e7c3295a5d792cca5690b7fb3295a42dbecca5690b4fb3295a42cfeccb9290b1f,0xee36194ad00432e4a7652ae76504ad5f43295a95fc374a6a55f0cd44d497e19dd9725f0865c94eca57a1d94ab9dba7766a263febc290347038e0b8e028e160e0,0xeecbb7fbb294dcb9dfbb2e27eecb81e98ca6fbd8ca6f7d8ca6f3d8720b02be8c65373ec6536fec65369ec299af53b2993f3b2990f3b29589f3b74eecd44c6505,0x18bfceec9fbbb470977dc0e382e3858381ba50])
def n46d7_4 := F Wd 607 (Y n46w 623 1024 [0x16eb18cc724feec62c661af6374a0c65008edd29b9f3b2997f3b2996f3b913f77217eeffbbbbf77636ee29fdc51e94fde947de93fdeff3c747a4bf7a32f295a4,0x2cb93194d4faee4374b19a88ed203902e4160de660f375e71b79dd9a9bb282632be8a7652b00eca5dc5e194abacdf0ca55d5cf8652aa5f0ca5543e194aa7fc34,0xb295a5dfd994ad2e7ecdd2c66a394337e63480e40b9058379983cdd79c6de7766a398cbb80c66fdbb2e411d972fa2c32e4ac0865c958df8])
def n46d7_5 := F Wd 607 (Y n46w 623 1024 [0x632f29771be5997258652ee34dffb3295a6f7d9bcdd2e4b0ca6e7d4eca5dc6d02cceecd4725867766a255c7e19a898ca5dc69b1f6652b4dff347ecca56d00d0f,0x29590f865c958ff866a391dba5c958df865cac4fc32e4ac47c3351c738de6607766a398dd2e4c66a6edd29a9f5dc83a186ffe77765cff4c632fa29dc85ef1d20,0x51d70b97d0edd2eddba5fef4dcf9e5af6f3903ca6a7cecb9337e72e4cd79d972663cecb932fe765c996f5865c9594f865c9593f83902e172560432e4ac8fc32e,0xb2e807d87205c2ee031bcdd3bb81ba5d94632e7e7d8cbb3ec65c9461739dec65ce47b1972018cb9c1f])
def n46d7_6 := F Wd 607 (Y n46w 623 1024 [0xb913f768ddddc85fbbbf77636f29fbd28fbdfe78e8f3927de720fbce40f7a32f79c63ef3bf5e8bfde633ce27f79c4de776622fdd986ff7661af7319740be97c,0xb295a97fd994ad4b3eccb92a4ff665c9526fb33513525fb3295786504ad7b665c943b923f768cc37])
def n46d7 := ((n46d7_0 ++ (n46d7_1 ++ n46d7_2)) ++ ((n46d7_3 ++ n46d7_4) ++ (n46d7_5 ++ n46d7_6)))
def n46x7 := (I 192 (I 64 (B n46d7_0) (I 64 (B n46d7_1) (B n46d7_2))) (I 128 (I 64 (B n46d7_3) (B n46d7_4)) (I 64 (B n46d7_5) (B n46d7_6))))
def n46d8_0 := F Wd 607 (Y n46w 623 1024 [0xb295a402beccb92f8037d99725f2194ad2414adf2e90ca56f87d052b7c05fc05fb32e4a7652ee37c8652b49052b7cd343295be1f414adf017f013ecca569001f,0x9d94bb8df2194ad243295be1f02ff6652b7c05beccb92f80afd997253b752b7c8652b490ca56f87c08fd997253b304ac652ee37c8653194ad243295be1f021f6,0x2df09acca56f826fd997253b47038e0b8e06610374add95f456329580df2194c652b490ca56f9748652b7cd31f5994ad205bf6652b7c067ecca56f80c7d99725,0x6cca56f83f7d997253b29771be43295a4ba5994adf07afb32e4be0f1f6652b7c1d3eccb92f90ca569073fb3295be0b9f665c94eca5dc6f90ca56934d670374a5,0x5bcdd297cc05994bb8df084f])
def n46d8_1 := F Wd 607 (Y n46w 623 1024 [0x16e94ada0599dd9a895a6c7d997258652af0dd2c66a23b480e40b9058379983cdd79c6de7766a6eca098cafa29d94ac03b29771b0ca56afa194ad7a4b3295a466,0x1564fce7205c295807652b23e7652b21e7652b1fe7652b13e7652b11e766a263353768e071c171c25af7033081bb03903cbccd44ac652b0371be5994ad37fecde,0xeeca5372e77eecb91fbb280dd9707d3194df7b194ddfb0e40b857d18e06e94dcfb194d9fb194d97b194cdfb0a66bd8ca663d8ca65fd8ca65bd4eca5653ceca,0x5986ff7661af])
def n46d8_2 := F Wd 607 (Y n46w 623 1024 [0x561972560432e4ac6fc32e4c65353ebb90d1986ee44fdda37777217eeefddd8dbca7ef4a3ef7f9e3a3ce49f79c81ef465ef3bf5e8bfde633ce27f79c4de52b7c,0x2ca56a4df66901c8171bccc1e6e9dd9a8e632ee023b2e5f4])
def n46d8 := (n46d8_0 ++ (n46d8_1 ++ n46d8_2))
def n46x8 := (I 64 (B n46d8_0) (I 64 (B n46d8_1) (B n46d8_2)))
def n46d9 := F Wd 607 (Y n46w 623 1024 [0x1dd9a898cafa29d94ac03b29771be5994ad25994adf2e96652b7c1cfecca56f9a6b3295be1f5994adf017fb3295be023f6652b7c043ecca56f802fd994adf004f,0x5972586901c8171bccc1e6e9])
def n46x9 := (B n46d9)
def n46d10 := F Wd 607 ((U 1024 51 [0x92a256fd9553911]).take 6)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 11 := by
  have f3 := S n46cfg (nx := B []) (nl := 0) (Z n46T 2) rfl rfl
  have q3 : L n46T 3 n46d3 := (f3 n46d3 (U 2 512 []) (by decide +kernel))
  have e3 : 6 = n46d3.length := by decide +kernel
  have f4 := S n46cfg (nx := n46x3) q3 e3 rfl
  have q4 : L n46T 4 n46d4 := (A (f4 n46d4_0 (U 512 56 [0xf13b58ceef1787c3e0f0787c3e02093bc5076613bc7e57bbdd0fe437341a11288b41a0cd37c59a0cd66b4225e4]) (by decide +kernel)) (f4 n46d4_1 (U 512 56 [0xc1277949cedf0139dde3]) (by decide +kernel)))
  have e4 : 90 = n46d4.length := by decide +kernel
  have f5 := S n46cfg (nx := n46x4) q4 e4 rfl
  have q5 : L n46T 5 n46d5 := (A (A (f5 n46d5_0 (U 1024 51 [0x87360f3340cf7a1f221ccf335e121de70edf17805f13dfb0acf77d91e340cd794e47b0d03cde40d84f1384f1382b3ddf77d603340cd78de2125eb340d00ede6,0x4b21ce1445117821a0edfd340cf340cd341fa335e9340ef334cd340cf334cd21cd012d11340d0444d033cf317cd03dcf721ccf0ede93410f3dcf721ccf0ec3b,0xee2d141ef141ed0a9ee7f03b7f1ff338cd7d1fe345e0348f743c3b2c83b116378a8b27a9e94ed8e340cf17ce133c5f3343b17e1b340d03408734087104e1,0xbc4e0922d1384e0ec3b17def]) (by decide +kernel)) (f5 n46d5_1 (U 1024 51 [0xb02c0b0902402c0b02c0b090240902402c0b02c0b0be2c3acd83c0ec33cd738ccf0902402c0b02c0b0902402c0b02c0b1104d134247c202092370bc458da35,0x9d1d80d8709d344d21da1c1d80d7e6017f03b3bdfe7fc410ec511443b7f61a86c510ec760343b7ec561344f3ce0417df0159f002c0b02c0b8c5f07c0240900b,0x4602f880f7345e93ddfc2740d7a00d]) (by decide +kernel))) (A (f5 n46d5_2 (U 1024 51 [0x5138ccf33ce433ce47cdfc38ce1390cf0bcef894e133ccd384e133ce4104cf33cd738ccf894f70bc497e2231585f0a8008c0567822f88ded1b5fc8044113451,0x2017e83b1b62f0ae3013dee0bc3b0bc2b0bc2b0ec2f12d0f0ac0b0ec2f0ec2f1404b0eccc3304e0ec4e3bc3b3bdfe800411044b43c4130c4e0ec4e0ec501404f,0x290a43b85a0a85a1f842118543b8888c0360e8285f0ee0d1da0c0345f0ee0782c5f13c501584d81e0517c561345f17e2618c3b818568786318e02002311da02,0x3b0ac2b3042b4302b0ec2b1382b0ac2b0ac2b0ec2b1910a42909860c5429093150985e06425081e0418e23782a140ac2b0ac290a82985a3983a110ac2b0ac29,0x410ee1f8e42b8c60d3042b0ac2b0ac490ac5f0ec2b8c2048bcf71b43b]) (by decide +kernel)) (A (f5 n46d5_3 (U 1024 51 [0x3b0ac2b4682b0ac2b0ac2b3150a8210b0000000000146183845f30c2b8ae3487a171584d18e1930c2b0ae340ac2b0ac5f0ac5f0ac0017cc11d8c30343b89233,0x2b0a429314d2314d2348d23dcc53de25872201ba238aa291e07617c3b1da0b87c410363902c0b02c0b0902402c0b02c0b090240902b8b02b0ad1b1d82b0ad1b,0x2b0ac3b0ac4d158560ac2b000008244d1344d0aa28158561344d8ce130ec630ac2b1344d1342b0ac2b134567e04d1345f0aa288784d8ca1218c4d17c5f8842b,0x2b7a8cf33ccf3d4f533ccf0eccd876280aa0f33cee33c5f30ccf334cf144cf3be2717dfb140501405f30c2b0ac2b0ac891342b0ac2b1344d0ac2b1582b1342b,0x2b0ec2b1382b3050c430c10ec4e1383b0ac2a8b82b02c2f02c2f02c0b02c2f090247f21616ccf33cf50accf0ac2b0ac3b0accf0ac2b0ac2b0ace13842b0ac2b,0x24090240904e0ec4e0ecc10ad0c]) (by decide +kernel)) (f5 n46d5_4 (U 1024 51 [0x23702c2f090247c02f0004913a020ae078c82b7bc2b0ac2b0ac2b0ac000003b0ec2b0ac2b1343b804511403b0ae358d8338b6073093b8942402c2f0902409024,0x2390902402c0b02c0b0923802c2f090240cc24]) (by decide +kernel)))))
  have e5 : 298 = n46d5.length := by decide +kernel
  have f6 := S n46cfg (nx := n46x5) q5 e5 rfl
  have q6 : L n46T 6 n46d6 := (A (A (A (f6 n46d6_0 (U 1024 51 [0x4d135e40ec36090360ec36090130902621ce10c4240bc2f090240902402c0b02c0b21c240902f12c240902402c24780420f456109e00f426090260f42609013,0xb02c0b02c0b02c0b0d80b02c3b02de902c0b0bc0b02c0b02c0b0d9ea0003b79c4d0ede51344d135e40d84d191e77983618c4d0d84d0002b0ac0701c290a5e6,0xb0d80b02c0b0bc0b02c0b02c0b0d80702c0b02c000000b001eb00000000070000002c000000702c0b02c000000b0000000000000070007302c000003b02c0b,0xb02c0b02c0b02c0b01c0b02c0b0000002c00000000000001c000000b0000002c0b0bc2f01c0b02c0b02c0b0bc0b02c0b02c0b1ec2f02c0b02c0b02c0b02c0b,0xb02c3b02c0b02c3602c0b02c3602c0b02c0b02c2f02c0b02c0b02ce102c2f02c3b02c0b02c0b02c0b02c0b02c0b02c0b02c0701c0b02c2f02c0b02c0b02c3b,0x2c3b082b0ac2b0a429090240902402c0b02c0b09024900870902f090ef090240900b0900b02c0b7a80b02c0b02c0b02c000003b0ec0b02c0b02c0b0bc0b02c0b,0x3b0accf0ac2b0ac2b0ac2b0aed53842b358cf0ac2b0ac481202b0ac2b0ac2b1342b0ac2b1344d0ac2b1342b0ac2b0ec2b0ac2bb20560ac541342b0ac000ac2b,0xb02c0b02c3b02c0b02c2f02c0002c0b02ccf33dee33c36334cf191ef0d8cf0d8cf02c2f0bc2b0ac2b0adef090367b92e360cf3602433ccf3d82b33c2b0ac2b,0xb02c4102c0b02c0b02c0b02c0b33c0b02c0202c4d0ec2f33c2421c4d13424094242743b02c0b0ec0b02c0b02c0b02c0b02c0b0bc0b02c0b0080b02c0b02c0b,0x497e1fa7ddfc0ec3b0edf09443b0ede835ccf38cd00d8cf998f33cde87d0d709887360d7180f33cd0f0ec3b050760bc0d0edf27f9b033ccf3352e4e0cf098e4,0x14f53df680d386354f53df938d3833cf33cdf915c8733cf33cdf938d3833cf33cde17fcd0340cf7b0cf7d5e27c5f3801f634201341fb7d4cf808cf7f4d735c49,0x1fe4e270335fd80d384f0cd335fc4b93833ccd335fb4b8874e04b639327e92e4e138639327e05f4b938]) (by decide +kernel)) (f6 n46d6_1 (U 1024 51 [0x874e18e638f33cccd0d8cf35cd70d8360d8cf3cc3638cd70d8cf35ccf7e4d733c3635c6433c360d83635c360d8cf3cc360da967e48733cf34e1ff33d2e4e0cd,0x20505076af03d0343b234141da840d80d0d83b098760d80d0b4360ed3833e02360cf33ccf17d3833c5f334064e1384e0874e08721d38804876c08721c114e04b,0x2402c2409080b60241c8d23447ebe0142c45b0343b16c248180b0bc240902409024090240900b092fdbd42481c360b44109a060983db2c7b034141fabe0ec5c,0xef82e0c1044112d0f104c33343b3343b3ccf3144510ec3b0ec3b9ae670ec3b0ee6c9483b7e43bb66098282b4404914451050760ac0d97df00ec0b0bc2409024,0x2f0bc4b43c2b02c3b0bc3b0bcf30bc2f0bc3b0bc3b0bc2f9b42f0edf90ec2409024090240900b02c0b02c2402c2411024090241104b0ecce338cd0eccd3bc3b,0xd60ec3b0ec2b0ec3bb6e970ec3b0ac0b0bc0b0bc0b02c0202c0b0ec0b02eda02c3b02c2f008240902402c24090240902d090720bc3b0bcce0bc2b0bc2b0ac2b,0x24878411820f84838000131042f84e1502c5d090133343b3343b3042b3382b0ec2b3342b3042b3382b0ec2b3342b0ac2b0ac2b0ec3b0ec3b0ec3b334cd0ec3b,0x32004010be148540b174241044102c2f090240902409024092240bc2402c240902409211092180d80102c2f090240902402c240902d0c42404c2d0c83187c50,0x24090240900b090240d8248643817a260c824092170ee27092250f438142240f61002c3d02c0b126cc184508583b105e40bc3688c07134070ec5e888240c436,0x3817987005870be1702c0b0bc2f0ac2b1242f0ac2b0bc2f0bc2fb3a0e0be160bc360bc2f0ec2f86c0b0bc0b0900b09024090240902417824090310921a02c2f,0xe02c240902409032bf4248a1ea88de00c82f0bc0b02e1d8821c8843288a180c80000024092ec0b60f888320903804c2d090240902402c240905e090240c424,0x8a8d7098d821e758a40091a74108be8a6730bc2f0902402c0b02c2f09024090240902402c240902409024092250bc2402c2f0900b09024090240902409024]) (by decide +kernel))) (A (f6 n46d6_2 (Y n46h 480 1024 [0xffd39abf9fffa9176c9248bb6493fe7ffc8563e64917249ff3ffe49249a664ffff9e9b457b1669c339c33a532125799115b7b2296591eed8abab156df10a6b79,0x6493fffe7c5db0aae49246fb18ec924ffff9e98f98db62ed8f98d762bdd32f71a3cf5a6c63b196e99acf74cc8fb23a492483a64444460c1917646da776489924,0xffffd51abf9f3e4d339e1c248da9b6490752f2490b5722dd9249ffff5b6cf9237d8d76491c6ae6999249ffff5aecf9249247d1d323044446088c8b92471b196c,0x222229111221f1944464924ffff25fcfd45ae4924111111111190b18324822222222224b183186c192f64cd91247db58ec8fb586dbcc8bf62e69992492b64384,0xcd1c927fff92fe7ea0451172490763dc4927fffc85fcfd45c924903668e4924ffff25fcfd4ffff111111e622222443e22308119241111111111258c111ff11,0xa99a4f3969338279966ce6acbd5975c67b234db1746c7db799044444444963044641111111190b1822324927fff92fe7ea7f888888a4444887c651115c9242d,0x21e3cd4ba5f3f2bd55eac9aabd55ad722d71dee7e561d7ab3557aade4e983fd3d58979d31c239d0fe13e996dd71d6c7fb342d3df4be5f2f21ec99a39cb49d3,0x2978ff5d1d6baf186f26aeaad79f412f1fec61a97922fd90f63dd]) (by decide +kernel)) (A (f6 n46d6_3 (U 1024 51 [0x440000b02c0b02c0002c0b02c000000000000002ee0000b000440c424bb700000440280a02c0b010049000b0902402d470280b02c0a02c0b010040080209024,0x244c8240bc040902409024091334cd334cc244ce290902483c240902409024090000001304c240902402c0b02c0bbc82f02c2402f010900b8a800,0x240902402c0b02c2f09024008240bc2f0902409024000000900010400000000002f00024000000bc2f1042409024090240902402c0b0bc2f090240902410400,0x2f0500d050140340d0347b0347b93e500edf90ec3b0ee4e0ec1405076050761ec0d0340d0340300c511243b0ec3b7e4090302f0bc2409026090240bc4109024,0x7b96cd2104d20bc3b0bd050bc2b0bc2b0bc3b0bc2f0ac2b0bc2f0ec2f12d0f0ac000ec2f0ec2f1ae080ec2f0bc0b0bc2f00e4d0ee6e9be98a642ba684914451,0x141d82b034640ec070bc510be570bc2f1d89d0bc2f0bc0d0bc2f0bc2f0ac2b0bc2f0bc2f952550ae567ce0b0be5802e4f94c7600c0d9c80b02c76034039c400,0x3b0ec4f7e50f0ec14034140500d0340d1ec3b0ee6b99c3b0347b94e590ee6010441050761047b0340d0340d00c030d9f90ec3b14451034141d82b0365f9383b,0x1fb43d0f82a990342f0ec3b05014349ed3487b050140501412e6578c7b9525c12e611ecd2af4d2968141d900400f77d8413dc4b8269802c0b00c01000010342f,0x25a1d8761d8763142b0acc23083b8083b7f43b0ec3b0ec004429a000761d89d3f8d11d8d11f4761d90f9a0761f6559750f988140507d34476344763f8fe8050f,0x2f0bc0d0ac0d0ac760502f0502f0ee6a0ac2b0bc2f95e5e0ee641ec0d050762789e7fc3b1469b1d80d1d8760342b3082b0340d0ee690ac2b959100ee63af4c5,0x4d0da0e01c4902c0b15671098250000700036184011242f9782f2742f0ac2f0ac2f0bc2b0ac2f0bc2f0be5c9742b2702f00e008302f9b80b00c0d9425901c07,0x8702cd73cc2f0902f9902f1582f0ac2f0ade50bc2f0bc2b0ac2f0bc2f0bc3b0be619882b000540be630bc557c20d0bc2f1242f9bc0b1544d93a609c8581582b,0xe34e13335cf30be6a7b82f0bce10bc2b0bc2b0ec2f0ac2b0bc2f0bc2f996680ac0b3582f9a5f90ec2f35c2f0bc0b7e66635ccf38ce10accf35cf302c0b35c26,0xc5a7400b89389a80a33d3c9a6ea4e0cf33668029384e13233cd7998e34c8cf35c04996ea4b94f0265b53e5a3460353c2f38d3802cd73cc2f15ce002cd73cc2f,0x3800c01000011f8039d80021c2400401098010047e8a442107089d476314c50acc50ac761d8c19d42b0ae73288c19d02b0ac763080d314763143b3145f0ec00,0x93b1320240b02c0b0bc24090240900b09024090090240b35c0b090559d80000001]) (by decide +kernel)) (f6 n46d6_4 (U 1024 51 [0x314001d8000ec00034000ac000ac001503b000000002f02809000d701001004030440a02c0a0280b02c0b0280a008028a84214024bc424bd024a92e5b92e3,0xac2b0016c01d6c09001090015b024090010205815436134551364e1544d0d8551904d0da7c9ec360d8550d83613436b3c6b0d83b0ec2b0ac2b0003b00000,0x761d8760340d0340d9fd0e4390e0ec3b0ec3b0343b0343b8083b0ec3b0ec3b9e83b0ec3b0ec3b0ec2b0ec2b0ac2b0acc50ac760ac3b0ac0d0ac2b0acd60ec2b,0x22ca04360ee4f05076124030d80d0d83b9f22b098760d80d034030d83b0ca82a0c0d0da7b0d83ba04600b4360ec0d1d80d0340d034761d8761d80d0340d03476,0x2ba1c290a429a282b0a4290a68fa24291e0291d829ae429034290ac290ec3b0a429afc5f0a4290a429a1a88a32b70343d0ec8d1440303436942820d83b03403,0x4720040001c00090240902400400004720040b0bc0200824090300cc24ad80b092b20902409291a7c3309033ad031a2e900a42901c07ae83b17280a142b,0x7000000902400428004000042409000000000028a01c001cc24090010040100001a242800007000240902409001000010a001b9828000071cc240902409001,0x3b0cc240cf000c4809ec0d16c3b16c0001c240902409073090240900000401004240040001c2409024090000902409000006e6004240042409000000000028f,0x28e0002e000071cc240902409001000011c80101e8b000000bc2f0ac2ba0a880bc2fc0c070a4290bc0701c07a2e92c2691c1a780000000281203020cc80bf083,0x307000000b42ec1007a3424]) (by decide +kernel))))) (A (A (f6 n46d6_5 (U 1024 51 [0x2f0bc2b0ae7ba31e601c2f0bf0501c290a42f01ee901c0b0bc00000240903009033c040b09024092e80900001c00090240902400400006e700690a4708,0x2f2002402c2f090240c02402effbf8240902402c240902402c2f00824bec240902402c24092910902f0b42402c2f090240c02402efd0b4240902402c2401e90,0xc5002ae1d8000000d034000002b0002b0003b0ec00002c617c00000000000001c000902409024004000043b0040b0bc2409002008410902409024a4824,0x209024b82de0922eb7c0b12451000070d83b14449090240902402c2f008020902400007000240902409001000010f4014290a0ac2b1d8760ac2b0000031400,0x2409038092e21042402c2f09024090240080202c2f0902409024008020902402c2f09024090240902f0902402c241042409026b840b0bc24090240902409002,0x3b0ec3b18c630ec3b0ac3b0ec300ec2b30400414000ec0018c000ac000ac000ec540ec0b0bc0b0bc000000b02c3002c3b02c0b0ec0b00001b8ee400c2409824,0xb0ac0b0ac0b0ac0b0ac2b0ac2b0ac2b0ac2b33c04014240900000000002bf01c00000240040100401004011d8630ec630ecc10ad050ac3b0ac630ac3b0ec3b,0x2ed0ac2b0ac41098001047b00c26bc65305076144030f40d0eec9bbc0b02c0b02c240902409024092b5acc24000000902420424090cf33c3b0ac2b02c2b02c2b,0xd0507ea6c9e0ec5cbce730ae560ae7fa802b0ae9c3142b0ac761d82b0acc43102b0ac0d0342b0ac000003b0ec2b0aeca17c2b0aeeb0ac2b0002b0002b0aef2,0x360903117a07aaa2f0f6060e00e02c0b02c0e14449aa42fa8c0ba9c24bd824a942fa88240fc0ba9ef6000070902409024000240902400001004010042495c7b,0xd002eb4183bab00d0342faa80b02c2f0bc2b0ae961442faa42f0bc490bc2b0ac2f0bc360bc0b0bc0b0902409031092ab02c240902409024178247bc2f0bccf,0x306b03147600000090240bc2f090240000000000050001d80d0ac2b0340d0eeada54c5a50761d8761d8c5000000ac9c26c2b0ee7a0ee790ec3b0ec3b03400,0xb000000902409024204240902409301c002400802090248c02409afa09024090763142b0ac761d8c1ac400000760340d3142b314a00ac3b3145f0ecc5000c5,0x3407ae42f0be7da78290a40701c0701c0701c00a0eb70507e0a40d0d83bc0f0500c00000411f80001c010d83bc0b0400c24092b6092b402c0b02c0b0342f,0x24c200000706c1c0300407ae82b0ac2f0be93ae029]) (by decide +kernel)) (f6 n46d6_6 (Y n46h 480 1024 [0x32cb97cbcbde5acfb88ddbaa66596596519465ee764b996765b5f688d222291224482222965965294a5965b4b65964489120888aa0d5b818a062896596c4d965,0x1ee50ef9cd23bf722efdfbf79123bf7ef2f796d4def59f7efdfbf7ee3dc7bf71698a2ec698a28bb14511a853d2ee32d8c74a122414252297badc567deb39739,0xcb50e8d6632f7acfbfaeafaa5fd4e7b93d2a73baabed11aaaefdd6b9fb6bbd5ad1344eaaaaaaaa846aa136bcd3d2efbf75afb931e5ed97f8517b29e07877ee50,0x12410450ee47dcae282ee4820bbcb2cb29120841045de596d5d97bc8ee47dcaafd2efdfbf7965ef646cbdca122414252d9a5965ace5e9a595bb797bf7ef2cb2f7,0x444ccac46482304465110bca2ad727ffae492493e48bfbe76a193fec3d5fc924927c92c2dabf808ad7dfb9ea1556b2a1522689aeaaaabe345e93113c24ca8208,0x8d31cb8fffca3e22328fae4924f92c10bc69b215db662d1da2d35545110bd3bd345bc745661a63ffff87c447f0fae4924f9fa2d720888999588c9046088ae464,0x193e6797c408e723ffe302af88887e446a192414455c8b27fd91abf9245564927c967fa98444cce5c47ffc461128c447c446519044ccd4232494628a2c1445945,0x11cbe5e33d53429b4ef0da3772f97965f5c9267b38b927c967ae4924f92c530a98563971ee3e2a6537f8caa61f1119446a19241445945f5c922ab24f8b99eb924,0x15cabcbaf2eb115ad7dd7df2f975e5f2eb5ad6b58ac56b957eb1927c93f4f5fac47fffffffe5ff58c924f92cf58c924f99e7ae4924f92c1a63971fff947c4465,0x33a6f7ce7bcc7bdf2fdeb3ce739b1767adacf2f97b076c0deefc4425b2ceb3ef5868e7235668e5c6f2dee3dd4c8cb2cabcbff85d7dfb85c2f975ad6175f7eeb,0x635daaa1cbe5f2fdfbad7326e5f2f28f3959b2f9785f7f822689d5565d39bcf690d97ecf2f9ce5f39]) (by decide +kernel))) (A (f6 n46d6_7 (Y n46h 480 1024 [0xfd3f09d3ffa7fffffffa7ae4935a5ae45ccffff732bf92493524967fb995fc9249a87971ffebfd24935af5fccf35a924f5c71b3e4924d6a4f5c6fb3e4924d6a4,0x7fffffe59eb924d6a683deda1d6b924fff5c9249f3c3afe3fd5f8c038709b70e783c73a1fb9b3743b73cb924ff732bf92493e3999247da13fff91ee87f2447ef,0x573e4924d683f3f62afff4df02affffffae67ae493e54a8924b3fed5d5fc81b3e4924935aff97f57ffdccb7ff1847fffffffc92cff732bf92493e4bff4fdbd3f,0x1a6ddbcb3d7249ad4bff4fdbd3fffffff967ae42d9f24926b52cf5cf924935ad5d597f57f57d7ddbfeafeaff7ffefffff2cf5c927c5ccf5c83b3e4924d6b3cf,0x64935a5ae9d394e5a7feb809c952ed3e93b1ab4e9d3fa7287a7e1ff54387a71ee87ffa936987b1226df5b496c87b7d6ca477a4cf59bbfe542595bb78eb756a3d,0xafbad6dc3e807fc300f62a7da7eb93f4d6a40e1309b70edc39e6eb899b43b75c0c03874e5bae3b9b5b4f375c7afd7eb97fffff5fff2cf5cf924935acf3d73e4,0x3dfa6ef34ef76fde5965ac77be71deaddeedfbd51b536f7c44567dfbf7efdd6dffc3876eb0ebefde55875f7eeb5ad6dd6dd7feddbadbb75ad6beebef2ad6b5f7,0x1fe1fe7ad6d3cb5afbf73cb2a0befdcf2d6b5afdbb76edd71d304dbb7efdd6b9ab5bcb70efdd6b6e9cd55bfc1bf4cdfa6acfa6e9ad3d80b6b36eded1db43675d,0x6dedb79fd27c921cd9249139f921dc1dc493d717b7cb992cf5c9a966a920b645945cf3d726a59aa482d91738ab]) (by decide +kernel)) (A (f6 n46d6_8 (Y n46h 480 1024 [0x1f1ce22223044469a8300e1c3fafe679ad4922d727fca359a46d59a9d387b69ca70511969c8bb4c516dfdb876de7f7ae7c921dd924b835724b1f24984c2492dfd,0x1d6b5ad4d376ee88fffffffa447fe7d7eb5ad6b5a9a0fcfffffffff9b8d6b4e88d7ffeb5ad6b5a9aff7447ffffffffff8c03b76eddbb76e1dbfeb3eb5ad6a6b5a,0xa4aadeb3f4437b83730ded1dd56eddbd67686b7281e0503c0f03c2be4a15f3756d7ba5f2781e078155f2300eddbb76eddb876e1c3feb3eb5ad6a6b5a7446bf5a,0xc9a6edd95477a4477ef35353535ad4d4d4d6b535353535ad4d4d4d7fcd4d4d6b534003705e07ff801ffeddbb223dbfff8dfaebffa3ffed5dfefdfe04d6f69eb7,0xfff29cccbbf015888cefa23248305922ef0dfffe6de7f7ac641933249249059b7d2af6fb3cb7b64544b34542e648fb33d9dbcfe5567cd49851dc950294a86c3,0x6488764b836e1d922e496eefc9347a3927ae7c9220d92dfd92496e6fc9355d564979ee5e58976e2d6935ccedb2c46937e16feb49ae6449b4da4d7338ecff5c99,0x2afa49d921e923649333d73e4924cf2664963e48bbcf7fe72d5ad7dfbcf9b77ebcfab5c47ab5ad69ca72b5ad6baaa9655ad7ebf9222d92492c7c933e7927ae7c,0x2b22a0b94a82d7a20726a493f59f5ad6b535ad785fc2ffe17fffffff9240bfc9eb9f2495b3e487a5efb136d8]) (by decide +kernel)) (f6 n46d6_9 (Y n46h 480 1024 [0xe7924d2d727fe739cc99aaaaab7cec4fb7d6c55458239e592f6fad1453135d6492696a6917ebf5ad4cb5ad6b8b165815ac54cb]) (by decide +kernel))))))
  have e6 : 581 = n46d6.length := by decide +kernel
  have f7 := S n46cfg (nx := n46x6) q6 e6 rfl
  have q7 : L n46T 7 n46d7 := (A (A (f7 n46d7_0 (Y n46h 480 2048 [0x45a85a8582c16c08b30980a28beb924f922d713ff22e4963e4922ded4c5ae49122222222222321630444a8ac562a13608e4e08e8671151da701111b02233e111,0x13c9bd26d274d7278f54a6a7545569c10b85c69d3173d3156b91733ffd72539249f12f17171d9ebb2d93c1e92492c7c92aaa4111a86494c51458288ab91555,0x11f11a623b158d8608a7c45229111111114888debd167167abaa001471c387d7530635d5ce5afbf2504e9aab4d55a6aae739c9e3d55699e3d4cf16d3a6aa9e5d,0x1f3df3fe7fcff8a6537fd311115987ffc6988f888e710b8d42a6183e222b309e11444500faf03fca0001e0d750c3d69ce916fe8016b7fff888888fe11111916,0x3ff217f3f50ac5c5c93433c8f083848320a7e0a5029418d52faeab5d8d5daeae38faea9cc6baea97d7559f99daeaeaffe7fa7fffe13fa7fffffffe1fd7fabe13,0x6429509828a9ddee77ffb87ce7645dce039ce6f97274ee73bdcef5cbae725d2ffe18679b7e4f29dfeeff0c3d6a44bffeacc3ffffd6b4c917243cdb1ee24924ff,0x1f924924d692f171726130923a6df91e6efc9248b5d3927ffae492493e2e62ab2a8b92381d191cbefc16fdadf764f07a416417d7248b5c9fff244caa48d574641,0x21c807b03d534bd33c7a9d34bd35cd34bf4dd31e7d4bd34b9e8da7d266e0f1e5ead35d3a733d39e1c3fc4bd38973cfa500c0fb3ff86506b5d3922e67ffacf36c,0xa72229dc1dc0a28b248b11111111111258c11148a1222a1f4a88ac541ec11c9c11d0ce22a3f4e02223dc888c4502221861c3b830066030c4061e830f41c3b1a,0x10b8d550aa63c2c92cff732bf9172493e28514e4771a979171d66babd93c1e9249139f924822666a11924a316a145160a22ca2f42298a2b89d554516a160b05,0x111904623cea112a847c659444fc69e111111a847c4448479888d33c794c7b2e7bb72ea63d9aa6a8f1ea8f5e9e3ca63dfa7b772f973d29e531ea678f4531e8217,0x458553c222223508f888908f3111ffff111111e69119046235089108f8ca27844445436a445446f311d8c11e7e239c4e0222222223cc44846afff11f11111e69,0x3cc44447ffff9a7fe411fff3abfc97f508cb2ffb0aa7bffffc7c7fcfee9fcdfffff5ffff978f3ff1d7d5ffe22227cf7c444fa69f2d148918f3a844aa11f19651,0x9797ffffa7c8ff9d5fe4bfabfc47e5f94fdef9effffffff13e7be3fffebff2f1e7fe3fffffe91231e750892c47c7fc6519585513c2222222222222b111f11211,0x223e22328b88da622e2b6518885c60f888ca313c22888a4b25c8f91e5cd72cb2cab225fcb29fad97e47c8f3efabf25fffffcb2f9f9d97c8bc8bc97fb2f2ff2ff,0x72f579f1d3e1a7ef4f7ca31ce4451d42666a13fbbe3e7d34659653339c8999ce4451999cbf9991733be328c4f08d81f023fea61530d426672e23e3e3fe329e1,0x13dfee67de7efffd8ff1ffff2feafeafafdccb7ffd5f3dffffffffffeedf69ffbb9d5c7f87f5c79ef9ff3fe7fccbd597aa51fe73e28eaf3f3aba8f6727a51d597,0x103fdd0790d7ff4187affd6bac8dd6dd67ba63cb85b76eb5c7f4dfaf97e7eb57f2cb2ae3f38fef32fe910bf3eda7d77cfde9efffff733d37b99e9bf5f3996eb8f,0x1ff757d7ff50c3d6a4ff541a97fd5ff447ffffae4921fed9a392493fffc97f3f5142ea64513a5645c93433c8f083848320f3f83ef6fe37ebffaffff9fadfffff,0x12ef2cb2ca45b36cc45de595006cbdca1de4772f9505dfbf7ef2cbdcffecbdc88bbb72d9045dd51911772d98bbf32ee45dc8bbaa3efdfb977ff0c33fdbf27e26e,0x14bc8b87707712474bbf23cedf92492a927f9ffd5fc924927c96387da7238bd55645c91c068c8e637e0b7ad6f3b2783d20b20bb316cc450ef23b95c505dcb66,0x1403a55e30df57fc3ae1b76e5147b7fff1bf5d7ff47ffa00dfefdfffdfe68fbcdf37fff8c44623ffffffffd711724967fa00d5f9fed9f249249ad3b6da723bad,0x16f5ee060c376e813755bb76edebd76eddbfd76fffeddbfe8d14cf2cf1e59ed53d29e6e8135beaa01dd53daa80f4f376e7b54f533c796b9aa7a7870ff354f4d5,0x197d3f23f9afc97fffff2cbe81765f22f22fdef7e5fcffcbcbfcbf9ffde31a86187783301861986faa186df55b860afa861e830f4187af0e46e537aeddba02d,0x1b152b699ec70b0d8a88d8a8fe23232bb89698a4462ff8dffffffe81b7fffca7780700f707f0feb87affd6baffd49a2592d3f23f9afc97f2cb2cab225fcb2a06d,0x184471046fe232322b4b4d076c223882f5066d552e3cb4c5223152e82b5c71ebb7f4bfb8e3b92bb2d6bd1a0ad5ad0468851a3413a92bcc88ad6b112d76b1596,0x1a74cf1ea729a5e7870ff29a5e53aa9d4b5a9a9e5f2e82754d4e9d3a681f69d5520ed419b97cbcb2d5529a9ca6aac10b85c699e3d4c5a6aa8ab5958428969a0bd,0xe80dc0dce3ae2f5e38eb838edc6b86aea870eddbeab7d5b807006ee00036f5c3d3738fad5c1ff526a9ae9ae9d3a74d6b965d5a6ddba0add55ad06ed36edd6bd5,0x3e9fddfee0c30c341fbffff5dde007bb5f6fa87e1c3d7fe830f5269dabb530ebd79dabb5738676abb55beab9cb737d56faeba20e7380e0dd5c3d39daf70776a4,0x1290ce8f91368f90e6955e8e5ba27d6e87b6b870fd4070e706e8435126b7435a86f68e50ee8c30c30c306501c3b742da86350a684c7c8976bb7595a301814b8f,0x870e8975bd70e1c3876e1d11e876e1c3d80eddbb7445a1db870f5eb86203d7aedc615e8e51068f87cdd4d437a390ca28e4387a3943fa857509ea11d443a85f4a,0x2a2afebe3f3b5dc7ea6b9b4545bbf8af3d8f771fa9fe14a8a1c261caaedc3b7a39]) (by decide +kernel)) (A (f7 n46d7_1 (Y n46h 480 1024 [0xed1a92323b08ab9f75dd9f524647204555cee9a23146e86850991b36f3291565dcf7f15e7b1eee3f53d7746a92419208a28b051451451150228a2e8bb05145,0x1a91344d75555555253555208eaab6fddbb6ae75555155554baa596aab77d3d55555515ef3148549191978512ff08b3631d1522918a9232390e142e776d5c7,0xcd7cb93bfd5c84c4d2783d2492147c906a19241451445d017a114c5178cd55451451d428bc86d428b051e5022ac758e2ac7145aa2bd115afbf78a762ad5ae30d,0x1c60145a85a8582d916c8b785a628a2c905145b22a5228a8e4628bcea1452a85160b645b228c29e14516459b17a13d724b39f17ec5db24924f8a145393bbd4bc,0x1f0b87bc783d3d3cde3e58d95f642d91b640db163c685355555a752994d51e3c2170b8c8b1c59037393130e6164b09e66fd4e35d23dab7e2d920a28b6454fe145,0xfca7bf244d926ec5c5c967643d9252d920ecf1e3e49d78364cd8f356f4ec95abf1e3c780aa39be41d99f409898730e68f86c91b1eec8fbe1e2df122eadebd,0x172d69899309776496f799a612e6c8bb5965539d27048a669d14f33739168ec8e664a6c2c6c5bcc303eae50d5c7db24fd8b8b91fefc9dbeb7c77e54d92f7e4f28,0x2579dad6b6f7fbf5858db7983bc1980c3f0c30f41e830e54bb0384a2f1884a03f0c30c387caa061e1861e5ed3807ffd055e31abe1f512eea5c0070171696b800,0x4e1bd9c339452528e92a557afcc88ad5f7bda6208e0702ae30d5fe61dfdf37e8737e571aa0b5bff3cc3a232fef33679834457bb2e6d3e667de7da8abb4a6f8e9,0x39e47841c2483ef320c9526d45b24ffffd0f57f3f59d9fad492fe8ceda2b19cb4474ccdfa3fffe23363e3fe222351ed43a3e2222223e2288a29b6f7b4c44c5bb,0x563356e9919ef66dd1f79c9ccf9cf91cf9cf91cf958e7ce7c8d8a81cf91cff73e7c44465bd93bec5c5c91becd333eec9c364d1a9928ad2b22665c945eae411d0,0x19b36bcd30a03525535e6e72356d915e64a5235e61b0b1046ae78d5cc7ba6675dd32bd3338eae66d99f64f3b3a6c9975727ad5c99374cc9f366ed93668ce7a2b1,0xc9060c9ffffb5eafe7959fa96b7fec5332c468cdb08c112be23fe39ce022222222222229111d8f61f11112a223f84456b926140e88aed65c4a7ccce938252291,0x954ad7ceae64456ab7b94f1e96a22aacbb2d76115c5c9176b2d6b5ad62b15ad6b8951b1d64b125d856b25d9765ad6b913131332e4a375724924d099de110e124,0xad76916b5c5c5dacb5ae9cd5e8d62b1916b5af855d8eb258ed7b15ac9765d96bda7694d847611373fe62dde7def4379f3d2fbbd0a04672d69519e91d4a529909,0x2233b6f4519e93dda7ca7f24afee76b5adbdd3a761602365d96b5b79a15921c339c33bdc531a94a452339eac21ee292d5840951584152b22448d8e94d8585976,0x192cbb2d6b4a531323e63e4e19ce19dee1ee29dda6b5ee282d12a324efbd143dc529a9f23b14f92a5644891b1d29b0b011b2f6bb59bcd373ff3ef79f3d33bb5c7,0x6988f1baaa888a3a84791d5308f888ac713c2b1c511f0222ad76b59695f3968b5f3b1c2d6cfceda3a6f798d856be769e3765468e95de6361e65799115ad622,0x3054cc5323a1a1a0a654c8a995322a65666479dde6f54ca991d17533ea644e02a646c0f8f0a644660d1a4f456348e8c1533e23fe29e6380d47be222239c783d,0xffcffffffea369fff79a97ffd7cbfff03757fc9bc3fffc93fe413aba57572e6ca5362e2e1c1e3d38521ab7b34e0b8fc447bb2cce1280d1a4b4562b1a9367bd,0xca6362e2e4ffb3f6cc441c24fbb2622249672cfe59cb3f966b733feb6fa9b2ce59fcb3f387e8bcb3f963fc7cf4bfeae7f9877e99df5fd2fbf2f6f9c3e7cb3,0x659b3674681b3a036529b3651d366cf3aacd922b367459b3646b27ac8b66c8b056ae9bd59c1e7d3852dab8074e0b9775e6d94eed35b16ff6ca7357343434281d,0x222223affd7fd0bbf27a777811c1eee7aff917ebffad07f49407a935bb32cd9b3a340d9d01b29fd66ce3059b38eab366d6b367459b366f59a7645b3645dd95d9,0x1c7aff917ebffad07e49407a935ff61110088ffd11a22220e7988e3008e30b3112211f111bc216622222e111ffa1b444453b8451d223cdbe4448847c444616f9,0x1a377e4f4eef02383ddcf5ff22fd7ff5a0fca0f5269c223ff4668888a7708a3a4479d8448847c444612844446dffee77febff5ff506fe8e89df93c1cbbc18c1ee,0x5bffb9cea6b5c0039c038e3ef0ffa3e99d714038fabffaebaaf131f6be1f5d5b9c1128f0ffa3e97d098fb5aedcb9a9eda7f7f4296d75e31fde87e970f5ffaff,0x39f9bd79cedf37e7a97d5cfceaffeae86a9736a1c3ebfe60c68d14e6eaad7ab899a20a55cfc9a22bea52a87d75295757530635d56bfd54bead37ab8003ca057,0x8d4da9158ac60c1987e1aa3698a7f0a522b21248cd01df8fe1a62242911ffd5d54ba5f3e825e9fd7070eeffbd7b468a7752f35ea5d2e53b7cc1dcedf325dc97,0xd53bf2794ef003ddafb7d43f0e1ebff5ad6a4d17c97ca7f4bbfddad7fd4fbf27a5dfeed75d6b5a913f97cd2b4fe953ea62e2e7efdfbf2ff535c987eaa769c4fe,0x9523aaa905b55554babbe1aaadeea196a3d50b5542a6d6b634ef7bde7aab538f7bd5238c18dd5eac640b0ef62ed8875eb86228a252e3fcaff5c27f77fb830f5a,0x1ce2f73f0815249491173def7b22aaf765bd8d47230c31452528e94728b9911116f7bdef644455c61861abd7a39aad54aa4222afaaa5ad6b92aa8aaaaa4feaaa,0xcb2d5dce5db526c949797ed3b4ae1105fb4ccbf5ee511bded79ec1dcfbdcbff57ed6dbb2cf5f6a7f25255257f4f1b15aadec5752f7bde80ec225f07a13d3d9e5,0xcabee634df84559abda7694942236494ed7bded64445ceabddcbbdd67bb965b0b77596973ac36bcd96bfd4a5299099095af9d5cc888aadee588b4f429a7a5,0x30aa164b4ccb4cb2255912d71c6cb61ed71ab4ae42d70885ad332eb1d5aebdd5aeadd957606d6babadf5322b9d909ce65912a32aeb497bdee5857612dad3636d,0x124ccbaef496990b91216b2]) (by decide +kernel)) (f7 n46d7_2 (Y n46h 480 2048 [0x7636caab703f7b44ba1efff636caab700477d406924a4b41685e85e8dec6589ba34116d699b6b4a529474a3a668b244556f766add91911e9e42da78618614885,0x16e6b32949e066a0f0e694a536e6dca5330593bcd646ab7d4aaed4a5dccf07eba782c7dd3518d28f6e6dcbadcdb94d7c945219d293d7ccc0f0465afd34f0fff,0x230c30c366c8a3a3b621d9d9947b32551cabb37668e8e210b2f4aa3ab9d2adcc54aa74a4056cca3d9947c6ecdd981d9bb32b7913688421cd108c5ef0845996e6,0x3a0895ded8889dcc893b928ee31cc731cc72aba20dae323923a397ecdfffb36cc4432ccdd1a15d6d8889fae94163ea3a3a3a3943ff66d98766d984644fa321ed,0x562e94e593a01c0165ebb5fe6f9baccdd43af5e8e438c18c1c3eb50ffa935f472b2b43876eb135636ac2d098fb5edc38c0925e5e8e9474a7fed631cc71966ee8,0x17c7acdb698b2582799bf5359db3f118b1f16a5bdfcc11cf63d84fea6b4f5afeaced59fb22e3fea6cd74b9966ea02d2e61f0f9bfb7f186ff0e1f468587ab0756b,0x109c8b4369f49d89174f5574cf1ea697a7e1c3fca6cdf62d74e539ff28d664b9ab353a68fb69c8b4f567ef49d8fdfa4aa9a9aa5569885c2e34cf1ea7d08169d3,0x25511918ef6329e3d28bf922a3940a1e50fff4747010b4b74685a3a506e628143fd1f6622823940766d98462856630d9b22b5d3a74e538b85c7efdfeb809a5dd,0x1def3adbdcfbff5b1ab6777619d6d6cf12a92bfaa22ab7b1def7a02de694f1e945b13e156b238473fe448e662baaad7d916a6ad5db0b0d556b6c8295232bfaa2,0x2003b56e0d43bc00c00d381fa934b51e300000003fc0000000fff3c000063001c0ff5a8edffe541fe0003ffffff823823f6ef07ee3f82d64fa7f7e9fb6f7ccdb,0x7edcf83fc055e2af0261796fede07deb73fa3f4783fc09fff4fe8fd1e02f90240000016e41e0bc0bc0d00f02ddd05e0000006ade003c01f4016deadcdd00038,0x15cf924935a74fb4e477ba13935f2e4783ab9049ff1e49a2ff069a4f5c183249f33c705b4e471dab34828ea91c96ae411d17f824c49c9e0f49bca24c602f905b9,0x43f861abeafe187a0c321a0c3d0720f6c0c30c30fc3fff0cc06187e1d70c30c3ce300f4f5439ef0fe97b43a223c07b14c384c3ac3eaaffe072681c3d8b01f3cf,0xebaeba355ac394ed751c035d75d74435d750f5301eb5d6bebae83eb635ac843b35d06187a030c30fc061c3de0ef06b0cc06187030e070ec580fc30c30e186187,0x10bd30b9e0b805001405ffec37ccdfa9ae0d9bb091b4eb0a84bfbf8af3b58dfea6b8f6341d9b04440950b83570e88ae3fea782a19c6ebaa635d7531aebfaeba87,0x2b8b6987b1feb0faaba61cf07747b0387797aea743c0e1cbf25f90ea6a7ff4c42e2a60ba60d0bd3a68ff6985e988ae3d5c3a17b1fb3cc23505d4d540bb84d817,0x2ecdc9dc53bdda1daae4bb9cecee77b9ce0ee73b439726870ee768839ced5cdf50dd5c3d39c539da03ac69d2126c76b569d3a7fff8614fc3fea870f4d30e87ff,0xd440ab400685c010ef0031145111de75cfab700477d4078dd021cecfdd9fbbfdc527293b8664eb974a77bb3767fa3f47bbfdc57ffcafe8fd1f8dd021ce739dee,0x1def72f83d9e53c48e44448e8e8e8e44456b5ac44456b5ac444444444444bb36c444444430c30c4310c89f4618618618618888816000441b002cd9dec4471800e,0x91114a88b4f4b29e9574e9e9653c493d623d4d29a67888f6d3bdef7b2def7bda62ddef7ba694d33c447977ea28d5e3abb7765b94f4a78f111e97c1ecf29e977b,0x122222222def7bdec63c31e22221911e9e1863dbdef64445b4ef7bd924888b65b4a529557bbdef7b2222e6494a53b4e764445cc9786a29d5e5abbb653d29edcbb,0x1def7bd91116f63225d186186ae8976b8c30d5d36da6237b29292ab9157def6988defa82ea0ba8ce357ea2b8d9c6ae4922224a5292222def7bdef7bdef7b2222,0x8a2ec451452ae4444452394514518e463918f628c728a31ec63d88888888888888ac46398e4444443571ab8c557186ae318e63d7222249252445252511116f7b,0x7f536cfa354920c9045145605ac0745c9c16f9408a28bb828a2c82222bd76a11828abff60a28ac0357f68a228a2ae38acef45a85a853e5105d0d0145679a70,0x16bda2242ae720a189eb1ed6bba28a42aae6028625ac777f0a2b3bd5cb78d115dbbdf40a8623ac735ad688e05129f1d83eb08d1455c7fd4c8d82eb06d1455c7,0x45627a2d42d42c149c08abeb49c0a2b22d615a28ad1760afca0451451455edac63590ef31485aaa232e0a25fe0be358b6b20d6bfb23050b9a0a2ee18aeb1fd,0x5866d49a88ea6b9ad6f6aa8aa44eae75226baa596aa8f8e7aaaaaabd62322f9d8bdf75a9327248c8f585ec4c2b17171acefc933e792610afa4906a192305d,0xc14ff9114730e6145146a1920a2b1ad8288a28ab1fa81698ade345a85a8582b3cd1173f7c28a2d4bdb4456befdd776af4d5ad826d489a27554c67575555324d,0x33de6493e4917c6c5f7d3d722f9d9f2325dea248c9b64d6a9c4bc5c5c3726e6488147c906a192306d158f68b50b50ac0b60a2b22d8288bdf0b4c55545a85a85,0xb27d61fb049c30dd160fa2b12d16a16a17de581ecf795ffa2bef63f22b1ad613a2aced8c5b655170517d7afe510664e0e4e78c8c97675111cec270c9b630ed,0x1158ee8b50b50a6e5816c3fe580688e65fbabf3505ed4c636a46bb18becaa2e2e0d162ba351f3d1633ac47461381c9f8af3d270c5349c544e1886d5119e938,0x8c9bf839e593c1e905905419b5321da967ec641b2a8b8b87458fe8d47d345926b1cd18a64591ef8f507937a8637b51eddea2a89075206b25dea20dff3d40b08d,0x7f4f5c92328d94e4d6a4fd122d51724d0]) (by decide +kernel)))) (A (A (f7 n46d7_3 (Y n46h 480 2048 [0x182908b9e514512678514516411547508c90516a160a228a2fe148c5a8516d50a2c160a422e794514499e145145f13d7249e0f493e538978b8b86e7c4924b1f24,0x4f0a28a2d554822350c905148c516a8288a28bf8514a918a2f3a8516d50a2c160b6022e794514499e1451451a86482d42c11451594ee8c5fc2918b50b50b05,0x464dfc1cf2c9e0f491727c924f5c927e8462d51720b210c9bf839e593c1e9211c5c9f24906a1920a462c11451595eeaa2fe148c5a85a8582c16c045cf28a2893,0xc89f9261fa4667b4e42b197ec926b523e0d7bfb244cbb3e4939f390a91c9228a8f939fc8770b99196e9e93d768b924d6a47bdaf77649eb924fd08e55162c1642,0x29f8bfd4d7261f99a6d39ffa9faff2573f267fe4ffefdfbf2e2e49226c7cc3f4665b4e7e89899f632fd9cd98ed84fea646f877d699b67c92735c8cc3572493ef,0x6342dfc579ec7b09fd4ff42b202ead727ff34a69d4cc19bec16253f93511550a918a3bd8ca78f4bfa7e88b75f16a6c4c29be3da6cdb7f7e5c5c5f3f4a7e268df,0x56a6c4e7a984712464722c12b980a207eaafd9fe9cb56bbf6d9a647c226e73225ed729f1dc5440ed15e7c8888c92088c147632411114451181bb01b460a6cd,0x301f648d1353c6f38512464645697f8413d4efacd752464722c12b9a0a2096ad8d89db67d371246476b0de720a3c54411d4e9bf997ec84722c0aae5cfec10d,0xc92330d663b26c7912735c90e11f25be4d1cb23a1d6cbb24926b52415d811b24f5a79d9f248965fb0aae4d8eb924b847c857e4d557323a0d6c9b24926b52414d,0x77b5af9d4b592d755554b2ad67c73cb5c04d5f7eeba9752d705f6056ad6bf5e7cfc912990a95939ae4b2e4f1f24cf9e49842be935a924920b6c09d927ad3d6cf,0x1a7238fd5564147548e4f5720a2f819345fe0931349e0f49017640fd8b8b9058c0b60bf2d9c916d137fd58eab0d5ad7dfbaf0d681ab5a52b5c8235afe10cbb56b,0xac79278f9345fe4920c6c999249ad49eb4f9b3e49199ed391d06b9fd9196eae4743ab924f1f24c23e4cf6ce4926b52418d93324f5a7bd830521ec485b2332d,0x2b407be17e2d99f5d6a3a888ff1e9fb5a86d34ba5e9af5755724ce4d3c387f3d3c1ef11176c19db160f1eb673d69f767c8cd369c8efb52f26be5c8f0b5722c7,0xc5c5c5c5bed377d67db7da9eb4adf89ff7da96fc659a7875a66b46d59ead693ab99ed9931b99e888f1ed1f634bd8b8b9117ec837b278f1fe3c78f07a37c348d,0x3dcc04d461b07f5826cb2ca541392a09ccbbfdfaff7f9f3fffbdfffa53fe553ffcd7ff6b7fcff99ff3fa7d3f6fb7ebff59f3ffc1cdcffe83756d3f56b43634ed,0xacf2d71716b25ad7083746b5af69da524f2a364acb57b597729cee5defb9dcb2a7294a53213213ceaee4888aa5f72dc3572ae9d3ddc9e96595294a48888bb92,0x182170b8d33c7a9d31698b28e51c05d60dbd2763f7ea6aac9609af37ea73f11c8dab582eaed21f7d5fafd6b5ad3f96b2a46b58b2596ba85a973c0ad7bdac65,0x246b5d3a727efdfeb809a81d09c8ba7aaba678f53651b29d3799aeab69cf0e1fe9ca71a3ed3e93b14d2f555208ca3599406acd4e9a44da628b553535529b85d,0x335a9249241588c18393119046093811117262288ad727fc890a0b4aeaad634590a9195fd511542fe4c1dec653c7a523847118ec22db0b0d5755847baab57d23,0x329ccf25f10f4935a82c1645d8456befdd2b4af39b6ba8962be750ad7bdad6b95729f1d6797b588ad6ba9752d7eb114c4c5c5cc9fc924745b33ccf33cc2267,0x15cb2e586c36590aa32b10cd01df8f39644ab225cd1cae97747065b0f3190299963658c182423611d1ca2e037463fa2e7ae49ffa246a8b92680c9bf8323a3d,0xad82130a91c5c5cbe3a44a91895590aa322b206680efc52464695c890b9aaae5d36eab0572545aaea44a918ac563060908f811d55722e0775512592f9c911e28,0x35493420ee78c933c97c43d2482c175a9171717facb9f93176fdefe64ff7f37fbf5fea6b99ff3a7da73f7efdfbf7bf5c5c924fd133763f3fe8e0b69c2a959523,0x189950ae49eb927cd083b9e324cf25f10f4920b05d6a49173f423954965c828bfea8d7ea0f60c1911441dcf1926792f887a4828b0582eb524abf423950b5492a,0xc5c93d724d083b9e324cf25f10f4920b05d6a45aff460860885572493ffd722a7d9f24924926b522d722ded2b0ad52493ffd722a6d8306493f4145f9244c5fe,0x8a6551724f5c93e6841dcf1926792f887a490582eb522d7211c8bfd21523939d5259720a2fffad426c18327d0773c6499e4be21e920a2c160bad4908ff0a472a,0x1b0330fc2e0f698fe8472a8b91628beb9dcc1dcf1c9c18333c97c43d2482c14517e49fa11caa2e4238b145f5cb10773c727060ccf25f10f4920b05145f9244fe,0x3e08816c05683ada777633b84d4fe2f9fdcfcbe7edcfa7edcf314db91b72914db91fc98a7c69fea7fbf7efdfbe61f9d46d3f1fd6e6dcfe1e625f23f8523e3e29,0x242a188efe1532a8b82c93d70a0ee78c933c97c43d24fd2493e496b0cf4a7f26a22abf7fefb5b7b4fefedbde827c8ef63b4f9def67a53d2d3cef2f5d4ed3dfef,0x58befe148e496094f95cbc9d845b18b6d89b9feb676586d3e73bc8da150c577f423922d5d96095842e5e3eb13dee66e7fab6d9feb2daf8555af1d3672bc6d,0x14fe4d44557e9fa7efdffcd3b1d8a7ca4f4a7a5a730799aeab69c85452315a16b6ad4d898385de70a2d6464db74adc2a25fe0c637f48b576c0aa7cae5e56c22d,0x92c97fa262e2e7efb7acbc8be285dfb7cfd2fe95644b9a395db6d39f2d3ffd13171724908bf472c70fb4e2d62c89]) (by decide +kernel)) (f7 n46d7_4 (Y n46h 480 2048 [0xc148874728ae277462845ec5fbf7a7ede5e11748d822e211721208b8fa86d1b78fe97f4b2914bfa395dbed3f19422e117947f0a46c243e3e2443a3945c46d31,0xd88e4798918f3b0d887c7c48874728b8add1895455158470ad52cb961b0daa2154656218a1f46de2b9948e5a88aa9a395dc6e8e0cb61e62918a56a16d50b05,0xe8e7cb6f2b08e155cb2e492117e8e58e2f7470ac4736e7e47fcedf62fb11c891cf312392392154644724723ea2346de2b9948e5948a5fd1caee7747fa31239,0x15cd5224553555cbbbdd560ae4a895148c5a85a8582c16c2c07555c8ae3375514964b6088470aae5972df6fb2cbdb96958be289dfb7c5cca472ac8973472bbad,0x8ae48c8c3f2470220411feaa1f9779baafeaa2eccabb312a24624630207c7c6c2c07550fc8b8ddd5448ea23a8ac239545cbe38918d5206448199312be2b92323,0x3171737fbf5dbf7bf993fdfc4a5295dacb99f3bbddcf3f7bf4c4c5c5c924dd87e7cf1c76e790208e041195f767e47f023ef8eecc5d995176720643b31fc9895f,0x1221d1ca2b90dd18a46b235b044238b8b857c8fd723e448f8a2b7cafc5c9191ae572242e6aab977dbaacf5c95f2b08e2e2e49258587eaab98e3f755965d96989,0x3a3fd18cbb35b66944a03206c243e3e2443a3945c8ee8c4aa2ab63c912a8b961b0d44244332636f1d1cb225a88aa9a395dfee8e0cb61d8e2c816a16a160b05,0x1dfc4ca995644b99e5783b9e7ef7e9898b8b9249b2fcf2c725b9e158ac50f91f6fd9bedb3481b6cdb1c6db31096cd61b7e4c6df931284b225b4a45697f472bc0d,0x74728b95da624b25ec79222e2e5bedeb2f22f8a2f7edf3472c895644b9a395e16e8e7cb6fd8f2445c5c92422fd1cb1c9ee8e12c969898b8b9bfdfacbf7bf993f,0x34e7cb4fff44c5c5c92422fd1cb1cb6d3863d8bf7ef4fdbcbcc748d8c7131c848c71f519a36f1fd2fe9652297f472bc3da7e3298e63ca3f85236121f1f1221,0x6262e2e6ff7eb2fdefe687efe25294aed65ccf9de6ee79fbdfa6262e2e4926ec3f3e78e5f73c2592ff44c5c5cfdf6f597917c51bbf6f9fa5fd2ac8973472bc4d,0x1e75775af7b5ad72ae53e3acf2f6befdd6b5d4ba96b2592d313171737fbf597ef7f343f7f132a655912e6795e76e79fbdfa6262e2e4926cbf3cb1cc6e7965d969,0xfacbf65fcfe47acbc97e45fce5912ac897f2f3ff475b2bcfd6d9bfcfe47afd7f6cfff9ffffffb39d97dcceb62df597fad2b5ed64beebee95a579cdb5d44beeb,0x7763e4933fe8e6b69c5b6ddff4ac8d7dcf72b5ef6b5d44beebe757757baaf356b5f7ef554bcb5b0eae55caf6356796b5c1fd5f7eeb5aea633aba96b2592f9fc8,0x24452ad72caf53655c85c85f724b225a66592c96a8d6b5ad72cab737b2aff2ecbdfefd65fbdffe898b8b9a1f37f3f7efdf97fa9aff7bf99ff3d2da73f44c5c5c,0x79ae5965977bdef7b5912d72caf57655a5695eda28dac96be6b5ad6b9655b9cd956444445216452164452172179cc4bd92fa542c964bce65cb2cb29111114ab2,0x2aeb48b399a84b2255d9b291360d9575ea3bd95eb6b71d95ab6c890cab5aa6912a3687b93c9e4d9d6caba35ceeb63d977bdec92b225ecb695a57bce6dac96b,0x488c7222222e6499094a52aef48c7231c8888a59659488c731c8a59657afb2ca4445cc9321294a491541344d457adb757b6cb2cae7b6594a41485a3b22436bd,0x8a24cf0b4ea23aa9c239545ca62b30d520642cc31476895f13d4cf53a8f1eaa6aab9f07a0acc78698a462d42d42c160b616039d7228933c29248c72231c88c7,0x9e1a62b74d16a16a17de60b3262d8b039fc0a24cf0a551554e489545ca6361a88488628fd1b789e94f4b511553472f83d0653c34c5902d42d42c160a4439e5,0x4f538aacaa2e487fc8c824fe08e6f1205ec927cf133c82c58f05a757f0aa9c6edb2a8b94c5bae8d47e345bbeb73d19931c9f89ea67a9d478f5507378f07a0893,0xac711738d39474dbe6d359a51acca435663d4e99e48bb4cf1e147553a6e5354d4ea94dc36c5e5034c2e24c2f4c69d3a6def6066b1bde93b1fbf5314985f5c924,0xc82c17e7e94d4dfe234c45661f0b88a3a845caea98460f888fffe11a678447c44445117f08ac460d315546a158c153223208e611cc24c4f0c0dd822223604451,0x1fa71559545c145f5cb10745e78a9983066799fc43d1296c48db21b9920ac8b60bf0d9c5ae4a729c147548e5b57249ffeb922a8d82e6b678c912d6ca7e21e924,0x1aa2e49558a8451d417133350d42b5d4a63d529aa5ae51d555550b50abab2f54b505fc2ff5785ea110bf85fd7e17f92299f183e170bffff85c2feffcffffffe7,0xa98455f6c0bcff0bacc1759aaaaa33397114750ad48e85d7e02e782e1712617126a694692f5e36e5c2e175e3a72174e446076b1cd0be5e5cf353a94d554a6145,0x5e3ed3a74c5a62c0fd63dad26d26b95cd35a996b534955554aa2cccac5ce6ac2e27e757ebf5ad6a63cb532d6b841ab58ab653ab1645af2eb956175982f4d66,0x2171a62a60ba93d0b9e0b85c49aaab324ed791b4c2f602f604608eb1fd0bb49e7cf30a2a9aa5355554b5b62ab240b885c44739ce5496aaa7b39e26555bdea4dd,0x2a6a96ba74e9ca702e2171ffce739529aaa9e554f37fd555be6a4fd793b08f5556afa2aaacaf555164825ac835a4da4d72b911535417a94ca65b5b02f3fc2e17,0x19191eccf9f3d5553a74eaa754a38a68b5ca35305c42e2a65329b2ee7b72ea652baa63ca63d28d559474e9a50dfe128c5530b55528d4d04f590ee5f2f2cb229aa,0x228ea82faba96c936a965954cb532c2fe17f5a05df739a17f59a2ab171714ca99f5995557cb32d4ca65f85c2ff129ea47d9e3abe8b345562e2e41cd7fe7e0b6c,0x173db97a8cc999cbaccbce56b0355feadce685d751ffd5ac51d47b393cb32e9d3c170baf1d78f51eedcbe5c51d4b4a9a9235ec69e5acd567352729ca735199aaa,0x1fa7e97f5feaf87f9ff3ffffffe7c8978bcf3d723a2d9f4e25e2e2e67cf24967f24935a9249056230698a5c562b1839f38cb31111111111110bacc1759b2e28ea,0xca735f2e4789ab9355a724fff5c9154ecf7a5b3e4924926b54f57fff7ffd3ff09d3fff0ffaf97fef0f757fe9f9ef9ff3ffffffffe7cf0b8cff4ffdd26ff9eff,0xe73671296a51d927ae589f3c79f259cf920dec1ad9063649193ec9f29c4bc5c5ccf9e4f07a436724f5cb13f45e7c9673e4837b067649248c9b64f8b5c94e45fe,0x6798abffffffff4d707a9d33c78f6be5d3a6f177569ae9d3a6ec37f7ea709a5309ae0261d07ed3f7a7b4c3fa96d09d375fad2369d38ed76749d8a71e56c5c5c,0x21d39ff695af1b43b7a6bd55af5645ea9e5eaad71724956bb0bfd7cb0fee657ebf5ad6b5c5c5adbac3f87f5f87ff0e1ffff3f87f0febf0ff207f0ff259ffba2d,0xac3f9fad5fafd4e6af556b5c5c916b5adbac384c3d309eafff80e7838775da1dd6eeaae160ec0f3fe51807098709ad6b732dff5f2fc39e0ee9356a5f43ad39,0x21cdc49aabd55ad6792e79d8ea5dd7ead7d897922e5721fc3ffff4dd3298d4bd3a74e538d2f5e3e9b83714d7aab5eac8bd53cbd55ae16b5ae2e4ab5b995fbd5d,0x1fffe9ba653baa6b52e974bb58d8979234ed793a8b357c69b8371ffaab0ebd5d53c1c3bb4d4b84d6dec0f3ff38c03870ff4ff543d30ea6743d80f63fda6ebc8d,0x69ae9acf6a9e5c25d714e9ae26ac5ad71ab2ca1fc3feaeaeab77afadf554deeaae26ac5ad71aad3f7f8376f26aaf556b59ece78992eec369d3a729c5cae43f87,0x157d2622245f3b29aff82cf533d4d678f2e9c793b17173c0e6f14fde46facfdefbd8d78dbfe3cf7c967f3c7f94e3c7d8b8b9e0dcf8831b2464bb2c58f5ae9d3,0x15afbccb6a7ad4756f634f2d6b5af557aab0fe1fd681b7deae87f09a5d5f04d7abaabf0e1fc2712f1717259cb3fcf9f384e25e2e2e41dd3157da96b50d93c7,0x39c50e130e136faf96f5f5badccb996e7ba63c13445a783877a3af43568135bb7d7cb09afa65ac3d585ab7aba1d6b401ab5ebe5cb2ca135e70b4e5394e57488,0x22d42d42c160bbb22d9d8b9e515edee716d55aa4c4caa2e6eceecd56b3bdd9967eca5294d56b5533e77b5b9e59deeca4548b50b50b0582eec8b6762e7ce2bd9d,0x95455262655173767766a2b3bdd9967eca654cb5115533caf7373cb3bdd948a9]) (by decide +kernel))) (A (f7 n46d7_5 (Y n46h 480 2048 [0x6ce7b23646cd91b22d916cd9905160b64516f00500b50b50b05b22d9173de14534a2f0a28a2c828b05b228a49148c5a85a8582d916c8a30c28ab2a9e145145,0x1b3e05cf9f385fc2ff5785eab366496659f0b85fffc2ff63ffffe4f1fe67ff5d9b393f9248f93667935a92492caecd9965365366ab2bb32cd9b3259cf673e6a8,0x7df26cfb1fffffff27cdf14d529aa59a2ab2a8b817b217b35590bd9967ecaccaaabe59aa5329aa895b52aecf1d5f4b2170bd959855545a85a85b1059e05b1645,0x13d6446c8b645d55eaac269757c135eaeaac2712f171733e7ce1fc3fafc3f87f0ff3fe04e25e2e2e1b3367278eafa49258f9fe207f0febf0ffe1c3fffe7f903fc,0x2dd70b136079a340c305ad7a17a2c076fa34075f7983ae262d3132ab2b924d12ce8b3241a0cb2ac3d2482c1752cd9965365366ab2bb32cd9b32591ac8cb2ad9,0x45214856eb6eb3c3e3c135b76eb09c1f45c5c186183e80fa17a03e80fa03e89a3446f1bc5c5c6f1bc924b1a268f10384c384c26df468447a1cf070ef9b43be5d,0xcb20b20b35595d9966cd992ce7b378d28b37ac88d916c8a551549899545cdd9dd9aaceeccb3a2c8c30c35445541867cfa34b3bdd921485a85a8582c177645b3b,0x8888888b85c2e16f91217088b9c2308c50b7c8888888d300177800bcbbd4d60808b8b99f3de0e00685e80fa2f680fa268d129c045c5cbd29c924b1a268f12cd9,0x12fffffff1f14747fff1bc6fd51f59fd91b22daf7fbf7f1170b85c361217088b9c2308c509422222220008888040201c616622442201110006f08c37bb540de11,0x9178c33fcd1bfd04208fd1fa3cb47e82fffff6e5b62ff2f2fd1fa3ece11172773aa7154e73b4ed08b8402edb83ae1b9d66c8a228ef6781e1fe50f287f9947ff2,0x41e4725e4725e0ff05e002f15e2bc01af3fddbc0fbc37e8003f47e8f07f82dffe5fa3f47a082410450fc7e5f2a9792082f411e823cac823fffc6186188904208,0x86e001daf87d75a0fc386a4fff3fffffba2df9a8fa77f5ffd407a0fe1f511fe309a5e8443a93f1ce22364445f468888f501ae7d11185915900040000058cac0,0x19a9a7c9b351f8eea6a6886b500775ad69c0d750c30c37000e739da76af392ee912e9773f6dd41a835a0c30c3d43fea688d75d75d6ba31aeaeb22f5755801e1c3,0xea6a6a69d1ecd4b1ad6b5a0000b8bc073bef000e0035a81bea182f07a0034e77fcd4d3b506ae001daf87d5c1803d43301f861c3769dad75ae94990fcf9c39a9a,0x750feb87affd39dff35346030c3f0fc30c3f0c30f4190d07fe1fc95c35c57ffd1ee935da83570600f50cc06e001daf87d43f0e1bb4ed6bad749d387fafd4d4d4,0x1fbde00001a3ffffcc6baebaeaed41aebad750f5301eb5d75faffcd4d7f8dffedfc30f5a7000ed7fcdf37fd43f0e1ebff5ad3a5df93e6a686f73bdbb800d75037,0x400ff1f061eb4ef00e01eeafaff9be6ffa87e1c3d7feb5a74dbf27cd4d3b55ce4ee77fb972eb9c7e6d5ced430f4ed380e77ffc9aa1ffd3fb9cdf90ffdf90b3ff,0x32c7e9e76fc9f9fdc003b5f0fa87e1c3d7ff95af003c3861ebc86bf5aff7b5bf352c7e9e6efc9f8bb9ce739da73b5737d437570f4e7680eff9a9a4ba5fff17ff,0x9451451c7286186a00e0aee0fab706a1d70e1e955687d383b83b70ee71471c7cc1e6a580fa0e1c6f7000ed7c3ea1f870f5fff5f5fe1c30f5e435fad7fbdcdf9a,0x10f40069c077debc0039da003e604d4b00d070fa86603d75ae93a70f570350dc00f4e76b5f0fa87e1c3d7fe9c003a6a6a6a6b5ad6a6a69d3ecd4b1a282cca0b3,0xbb506baeaed3b5ad383006186e73840223646c8d9b2974bbb506ba80475d6bad6b50cc06187aeba887111b23646cd95ea80a05e002f0340000a70356e0d43bc0,0x5bea182f0600007d7800069de0f04d4d03ffd7000000488bc05bfa0077e42cc00062f7800039de00001ffe89743d07fd447f8c269689743d07fd957fc6134b11,0x6c7bb576a61d7af6bad5d5dced5c0d06eae1bb576ae6e339ce38ee7787725dce5cd4d3ac25ec380076be1f41fd70fdb8dfffad7fffe6a6bfde7effffb800d6a0,0x173bdcef069ceaa03b9da26a69d62c39d4ed828a28a29c538a714e5c626ec4f137274e9dc538a73827e13f2bcaf7794e77fbb47e8fd1fa3ddfa1ceff73a8dfff,0x2302861701857180c3018619c619cab83cab70b85c2e170186b80c35c3c5c3c5c33e7180c33dc313714e769ce29ced5cdf50dd5c37645dce714e72e1daae4ee,0x15c57faef976a557a1a19870600f50cc061861861861e83d185c7861f870fc39a9a5c2aa8b84c2b8d70ae30c30d5ee170ae53caaf2a955ee170af5ebd71871a8,0x10e1b75c0c039830603980ef9b43b70e1df96876eddbbd1d0edc387bc1de0cc0660370600f50cc061861861e83d075c3861f870c36f5c39a9a75bb52ad70c3b7,0x3783301980c60c3b4406187bd782661b87301d70e186894070c277af3730ddb980dbbfad0c36efdf4375dacf743877d5adc3debc1309b70edeb87aedd70b2b43,0x861b837067e6d430c30c37061861e83d3af786a7f43903b0ec36c2e2f5ebd7af77e42cef5ebc005ebd7af000e77fdebda3404c26dcc5e31783bc1980cc07783,0x1306030383007a866030c30c30c30f41e8abde187e1c3f0e6a682613718]) (by decide +kernel)) (f7 n46d7_6 (Y n46h 480 2048 [0xd70dce7393bb40f77ba6a69dffee001daf87d7c30e1febf49fdced6830f5a1f37cd4b1fa7a5bf27860301b83007a866030c30c30f41e830e1f870e6a69da6d8,0x1003500000ae1b70ef5e38fa6fa0006b86ae0ffff3535a346ab77000ed5b87d7c30e1e8683e938c1ce0c30c30c31f3079a9603e9e9e87b01c3bb4e76ae6fab83,0x861f176e1d66ddb9736a2341f54aa3dbf8d70d741ff57dbfcd4d68fd1ef537556b6eed41aea0d6b50cc06186688d75d6bad68c6baf87d7f5d5d66a6a4d56b6ee,0x10faebe1f5d5d66a6a6a6b55adbbb506ae0c01ea1980dda76b5d6ba1860dc003b5f6fa87f49407affd4d4d4d4d4d4d6b5ad3b6d9a9634e001cdc7cdc7dff5dbd7,0x3fee77e8768fd1fa3f47bbfdcedf7ffec7b800718bc187a866030c331a31a3060c1831e1f5301e6a6b55bbb506aed41aeb5a86603d43301ebad75aeb5d18d75f,0x75f0ffff3535a346ab776a0d7506b5a866030c3d75aeb5a31aebe1f5fd66a6a45b7737cb7738a6f9737cb76edf2e739cdf2e6ee18619de539be7dbf95edf3ee,0x2faf7dc003826dffeb87ae187b44070dbae03ea23fc6186baff870ef9f43cd4b01f5a34376ef5743ad61dc0038c5e0c331a8660310603301980cc68c6830cc18,0x19a9a21ad3fedd69dd6cd47d9ba6e00059de002f059de6f7800003bf216607fbadc030d7b5400f37c167e6f9bfdef0b3f07f834001fa3f47e8fd1e0ff03b9dfff,0x1bdf02af83fc1a000fd1fa3f47e8f07f81de6fffbeddf76a0d5c1803d43301e45dda710d10d74435d0c306e001c7e6d7dfe6b7d43f24a03d2a0dff21a9a9a9a9a,0x176b5d6bacf9c37000ed7c3ea1f870f4a4ffc86a6a6a6a6a6a6886b4fff75a77bb351f76e8e380071ef00178e3de1f5e0000038e01f0317c5ef37e400f38fe3ef,0x11f3fbd44fb59b76efe75fc6ad2df1f7accdf6fe30c36afeafeafb7fd5fd5fffffd1fa3f47e8fd1fa3ffffdeb6bc0d67dbff00b7df7efbb506ae0c01ea1980dda,0xfe8fd1fa3ddfee787bfff63dda83570600f50cc06ed3b5aeb5d0c306e001daf87d43f0e1e949ff90d4d4d4d4d4d4d10d6a006eb4f0766a3f0dd371f371f5663e,0x5703e0994debb76ffe3e09acdd6e35c1bfb7fd5d56f5f4686eddbb77afbaaddbb7714ddce28a714ddb94e739cb873770c30cef29dabedfcaf2bddfee77e8768,0x2dc17800f06aeab7d5048b001beab776a0d5c1803d43301bb4ed6bad7430c1b80076bedf50fca0f5ffa9a9a9a9a9a9ad6b5a789b352c69bd77794ddbb9bb9bb7,0x980cc06e0dc1980cc0630c1baf5e7186edcc075eb861a9edd50dd7af38c376e6036f5c30dbd80de2ed86fab61bebabb4503576aed430c062f5e0681a06b89835,0x2539c514514e28a28a7645dce29cb876ab864ee28a739bf250729c1f543ea8728394edf307714e2ac14eb1abab60a28a29d62c39e5ed80e1ec58718bce707783,0x67fff3267df06be1d90536086c7bdab905757163b02d9e3c3ff3f20b6fd884c4c6e4dcc831b2673c93d7ad49ef33e4920c6c93324926e4c9c86cfe4923b1328a,0x1d6ed9feb5ad67d67d20ed5c13d5ad3d904b62e2e2e3df823beb3fbbf05f6076fc549aa8f7e0b6fc0dd9264f2ec99819ab3dfb265712cea58d4afb06364cc0bd,0x1d6bacf9c37000ed7c3ea1f870f443c87ea6a6a6a6a6a6b5ad6bc4d4b1ab5ad6dfeff7fbf4e93ab6adadfbcfa5294dad6b7ef7facf9e0eee7d253a2a9d73b6ad6,0xe717398a6bbcbbc1de0d61980ef4bd171733e70c3e8bda17a03e80f4070e2a5dd107b74497a538b8b9e0f444407249e26896343b506ae0c01ea1980dda76b5,0x4570b50b50b059b16c8bbb22e717395455262655359bb3bb35159deecc9b51677a2ca4c24c5460c553398843a625931bb22a4548b50b50b059b16c8bbb22aead,0xbaab54e8e9545c759dd9aaceecc7b51677a2cb9297556b5533e7849b9e59deec8a9]) (by decide +kernel)))))
  have e7 : 417 = n46d7.length := by decide +kernel
  have f8 := S n46cfg (nx := n46x7) q7 e7 rfl
  have q8 : L n46T 8 n46d8 := (A (f8 n46d8_0 (Y n46h 480 1024 [0x354d5572f1eeab052914e1ca4a91a45a85a8582c16c2c07555c8af16eaa2952a47ceab0b6ab98b68ec2a2da7b0a8b3e2a5449b3955c89316f8df055739c54a45,0x5f07c1f07c1f0af67c1f0af64a529c694e9d3c59945459be18d294be1fe6b26c55351523a9e1d4c2a472a8b97c7489548d520642463c1a257c5246469aa448,0xbe16b3e0f85ad6b5a2cdf07c22ccac5e2cde5d2a2cca8b32a2cdf07c1f07c1b99f06e67c2d67c2d67c22cdf029f0b59f0b59f0c767c2db7c3767c22cdf08b3,0x409d3fde05e079e409f04e9a9482d6ff488880447fde6d11114a711c6011c78c451ec23e223784a11111d8a46c29f114f8888a452222229c47188a447188d9f0,0x224c529ce291f02912a38c08e04fa7c1fe02af1578130bcf3ede07de2bf47e8f07f813ffe9fd1fa3c164f6027c6900369f60f05e05e06807a5204f3024000039,0x954f91fdbd3bdef691dc814ec7de6d14f8a529491dac47f30cef4ecc3e603b4ec52912a91231b0f8f8a6c06619c5e8d980ef7b4a6c36b7314f9514f9514a4529,0x128afb1e3801aa8fb00b00007088888052011c6011c636100888003787171bcbaa06f088888880751b0a7422900888a711c622911c62218de11111b5936b2529f,0x4071c03e062f8bde29bf250e005784fc27f7bcaf07f834001fa3f47e8fd1e0ff03d3bfff6aa3c7038057098e01b2684eb835fdbd5c15ef0e004003806a5a0200,0x71d99d51dd8ddac0847763810e30e3fcbaccb96eafaebad7d53a7d4ae3d60463d7198d7198d578f56e65ea5bec78dcf2e9401c00abc005e2af1579e7d000700,0xfeb41f941ea4d15fe7f6fff1ff1d0cfff72a9c3fc6cd914ffebaebaeb666cceba95811aea60c6bae2e61ead31a9460a31aad7aeab5ea557665656ccaeccacc63,0xa7727719fb8cf43b9e37408e6e4e9ddb8feefdc77154ee2a53bcaba7deea0b4ccab8a954fffb623fff5ffaff7b37eb10f5efc9e0e5de0c60f763d7fd1d1ff5f,0x12ab9f1378fe0aae73ca8f615952ec2b31ba0439d9fbb3f77fb8a4e52770cc9dedd29deecdd9fe8fd1eeff715fff2bfa3f47c0847723c087381cb81cb9d8f1bb3,0xf954fae47c84fc7af7cafc49191a572242e6aab97c37559e94fbdda98548e2e2e49258587eaab98f7eeab0a9523e6bb4b2f9c4a6593a54afee5ddbb2be561367,0xf90d4d4d4d4d4d4d10d6b928d69f0d9a9c94687041d5f521ad9775afae957a552019456b46df21ad237c86ac6886a3546ac68aa56548d69608495234c5c5c2a9,0x219462b865141941930650640328a1c06514380ca2ac065156037ab5da8e01ab83007a866032b22ee20e2b5aeb5d62f8b86f6eb803803b5f1f6a1f941e9ecdf,0x80c155ef570141980cc0650031c003301980cac5c328a00e005181f0f8c075eb861be3a970ca000a303e1f180ebd70c33716037cb6c1b8b160dc57ae0ae6313,0x657db747065b0f31640b6bc2ab556160b05221d1ca2bebba3170e536b585b874adad616d6aaccd9616d4d96152545ac24d9ed2d85be77c5a5b0bcec29450313,0x889108f8888c35c444464ad488c97bcc4763cfc479f8888e713808888d711211e62242255155ce48978552cb961b0daa2154656218fa68dbc79cb225a88aa9a3,0x328a4640f3b0d887c7c48874728bffba31b83536b586e2de76b5877bdf3fb0f3fb0dac39e5b0f896c3cc6c3cc6c3ff61b088f888ffbf3a2223cd2228f8c479d7,0x2a8e412a3905782a32e6a8caf1de65294a5cfc1137322b1593f23f9dbec5f6dc81b6f98db7b5465bdd86defce8dbdfcd14cb225948a5fd1cb00ee8ff4632eedb,0x222235c44847988908863d408888948291ce448e7787327fb4b9f39644b2914b5f9afccb016d7e65e722473bc3992a32e6fdebf1afeebf5b5f996bf3006d7e65,0x3e445f9aea3917899222fd917902ff2f2fb179797f9797fffea22223e291c63ceb889108f888ff8d8461187540d717f34444444472fd708e61a011d8f3d08f3f,0x7ebd737de43cdf7ea7be43ebd7fb1e6fbe5547d8f222247f47f2e656fb796cbf645ffffe30c30c4445e30d01e8dfe30dfa3f47e8fd1ffffeff6d8bfcbcbf47e8,0x1aff01eb7f1861b57f57eb9beae6f9bd7fd5faffffffa3f47e8fd1fa3f47ffffc05b00eb4abfed2afb4abfb56946f87c38fdbb4706f87c57c9337cdf58d5c57,0xffc0bbfa38137e4f8cbbc08e0f74675ff22fd7ff5a0feb87a93524ea7fe4cd2bff6fff1ff1d0cfff72a9c3fc6cd91e7fedebb7af5c7d5d715dbb7aeb8f1f7c93,0x18237473e5b7f39225e0b965c92422fd1cb207dd1cb7f536b5a5c7a56d6b4b597ced2c8db5bf72efdddbed09b3da5b4de3f8b4b6950ecb4a9b65a5bfffff5ffa,0x7e06db17f9797e8fd1e445f9a6a39178be222f2d98bf997d8bfcbcbc8bc8bfcbcbfc964be7244b3c50bb2ed2df6fb2cbe06d2b17c8137edf39cb2255912e68e5,0x1201d7afad0b7c86b49df21ab1a21af551ab1ad98b662287a3f97caa5e5b317ecdfb3795b66ffff18618622d9b6622f18682746ffd9b66fd1fa3cb47e82ffff,0x10f13769d89eab90d486b5f430c1b8007493d7e09d6fa87f5c3d40bbfe435353535353534435a64a35a82366a3251ad9f4a20e21adbf47041c56a4990d6311188,0xea8655ebcdcc376e6036f5c30dbf80e0bdf0df57c37af7b130ebde283af5cc57ae1d70c983ae1900ebd77cf43af5cdf075dbf80ebb7b01bb506ae0c01ea198,0x719117ef7bafe5fcfcbebfeff7e5e3117d722f2f2f2f2f29b98bd5cc5e0ef075eb98ae62b87783bc1d7301c1ba603ae30655ebc55730de0cd6e603af5c30e0ad,0x1d8e7b1c2c366c8e31b159d8cad885c44449f47fe65e45fbfdfef7fbdfffff8c30c3111178c341fa37fef7fa3f47e8fd1fffff076d8bfcbcbf47e8f334e445e79,0x95adb2ddac59e5b17896c456d622b6b126d6b154daceb59da384b525611db2e3dac9dc94e3495763afcc88ad5ed67386af5c62a350b8e49b5ac57ed62a56de3b,0x954a53fac456fd6b5adfac44456b423b6b5adfa5fd2ca452d3d1cb0bed3969cb4e5fc55294feb115a14d843615d84f488b472d385b69ca9b7eb588adac456d6,0x5b94e76aed75d6ce739d676376ae4eed6bb89ce759ce738670c53abb9cbb59c5770ed75038ae9ce2ae7685db1c62e273b1b9c42e0ddd406366c8a6d6b15bf7e,0x128a29d5dbb7ae557ae53a12dd5714e6f60a7376eddb94debb7737b0e85f6c37d5b0debd7762653728aaeeaf5ca710714ed535c53b41d28a7695a514eb0dca758,0x122222222b16f64444455c8888f38c888b7bde3222c64455cb7bdec886222ae44444444444557ae537aee71455729d5ca6edcaaee7ab5ce29d5dcddc30c339e5d,0xe32713888abb89d8dc4eb16ddb2270c44eae44e222711138b1911111271e3c7cd38c8888b76b6ed6decb7b2ddb761861862222188618686346186dec6222222,0x45beb7c64f279c558f9315d8c88889cec6e7465d8c9c44e75ad6b3ac44444eb59ce186711110c4e1868674670c30c3138889c4444e2275888888888ab9389c79,0xe80e618874588f45a85a85f79883664e64c5d0d011cda02c51a3985c394e4f26545b934ae4f26916f0e793aac2dd1b6c9d5cc50f9c9c439439c989367c9e8093,0x38d2973af1455eb0e395c7b0dbb78c0279071ca770c21b544db543db225d9545c87f4624d1a9f8d189f622d19931c9f88e6d01cda15680e6aa0e6d08a747341,0x1dedce4e5149ec38e571ec284ddf1cf34a7d3ffee4a5d308c374688bf52b8e94fff3b59255219106fb9b601ce938246cd914ee480f20e39773c7cd1e6ed47e39,0xff1f2639f38931f193ce2b1c7c0930e4c6d6ff48ec6db76f6ecf1a6d9b319eed71f7b11b6edbfdf737ef79f79f7a03bb2e9459d8a77253b8e92aee76e76b5ad6,0x1fc98a73954f3b5b3fd50cf22ed50faa03a1baa1bd0148951e63618db7c727e3a1a0354338c87b5406d5d4e4d2546e5d2b932a91bc39e4f9d86e9db64edcc77bf,0x72793c9e4f2793c9e4d51e4ef6dbd372793c9e8be4f27a193c9e864fc681364f276e764a7caff3fb7c67bb79b4640ddc75a299b6fce8c7bbb4cc393dfe4f27b,0xc85a99a2fd7af641d8ef533409b1f6a66aa1a1543413368550d0aa15434246daa1a11cebc1b1fea450999f4d8f3533471b1bee4f2793c9d50d0aa1226d50d0,0x21f941ea4d5adfe229114b844763e67988c9bb6112be2257c4447fc739c063ad111111114ee112a911e78c4763d847c445388e3112a229c4538942222308ea66,0x1afcc88ad5f7bdb330d5eb8c4ccd8141279ffa7d3fe679ffc9db6ffffffd7febc7c7fff43f3dcabe70fb236463bdf93d3bbc07907bb9ebff996a3febfe57ff5a,0x2ccc4456d6d6d75315eb9825acb69da536117f37effff69def6361def6ccd1aeef3ef7a1bcf9e50d91f77646ce86c6cd98f77706a37b4a529474954899db3373,0x7b98855b0b15b2763dbfedcedf6f7f36bb1d86751ffd6d6d4e16b67d1e8e55d947747646c8e8d11f6d96bb464e55666c68f8f639cab19d599888765bafa8c675,0x957ac3b99828b011b6f76b5b8e7f7fffbdec5220dec19f7bcf9e52d92377646ce86c6cd990376a2aef799eefb9929d20c602a9f1db9dad6b5b7b002f1455eb0,0x5b10d88e3976c761970ffb92971c339c33d622b112b6ca7b588b236474689074aa1a82a54cdddcd8c03b06d3b84cdddcc0c602aec78caa3a3a3ec7c694b9d78a,0x3b1b5ad605ac0385ad9f9db472a6d91b23ccac85b623516b73b73200902dcec2669f983180aa7c75f99115abdac005eaf5ef161a8e0a0bfedcedcca954a53e9f,0x1fc957f55d2949a931c7ee1a38526a4caf9275d49a9337dfb96ecdaa4d49d7f265275feb9c09bef66a4fc810fb1ea4fd028fb1f6e76b5ac9b73fb795e7cedb1,0x30569c0b9a30d7b37e56d94f7cb9a05df957651dfd0d0d08d37e52df2e6f9437e32d8c77ce0a4fc8293f527e43f47e8fd1fa3f47e8fffff91b645dc957ff255,0x14e50d91b23646c8d91b232bea67c229148d91b22669d29d23b4a538d7490926b8a7f4077f8c53a71193d71ae50c2433e14890c25a5cd2a69731c1f1d3849fa70,0xa5294a3a51d2437316f32e644445bdef7bd8d0eed786f6b8c30c444494e9e694e94ff2c6a7f9ff3f4e94e294a7148a453e3e4053a74e9ca4e527f98279674af1,0x1186f15e1cd28bd728b930c517188bbe7be7be7be48b69da5251946c929def7bdee62d2222e7bdef65bdee5cdd8dbd945f630d33ecc1bb2defbe764452f6ecb7b,0x4a2e367dec64923979922ef922ef92ef9297f65ddef9ef9df7cefbe48626392334f31ea71a39e71cc9a8e9d35fccf32217c532e957e7bdec84c3bbdef7a0fe6,0xa5294eff6d29fd9ff27f78fc9fd87294feaaf529fc5e651e66d24a51d1d1d1d3ccbe55222f33cf69da7719416fccdb7b7f36f730ea46471862218a2e5171a68d,0x1e7f9294a7f279a5294a62fd4a529fdfbf7ea7fa9fea730fd36ed3fd4ff53fdf9e1d4a53fb9f3e7ce6ad87b66bd9a75361330fd4e6cda7f929fdcd36fd64a7f15,0x1758014ed75769da039ce725c0e5da72776b1b91dce725ce7393baf14ebce91297585dc3b5ad5c0d5ce17004ab9c1b8018d9b23fb9a529fc96084a529fdcf9f3,0x5cf3e80053826b809ae2f1455e7461a13714e05803ac58b162f1455e758b0e9b76c04c2762c1453ab80a76260aee2815dd5c05387053b3dd014ed334053ac00a,0x339683180f38cf204e0ae02b102be3dec0401bdec1a1c72302bdeae01af102ff37f9bfc80ac1d89800539c5000538abc55e2b22ee29c5397189bb13c4dc9d3de,0x520c67906304e5a0c60b0367900271d4eedbb6c1c73bd82f0017b1deb5e00cd7a73dbc0cf7b77b2d4240790271dad8c1617f904e1b7f9deeff3617ac2422f27,0x36b2e67cf3b6e79fbdfa6262e2e4926ed9fe7cf275dcf2cad4ef7b9736a77bdcbc2db5ee5d5b6daf73f8fb9a2fbdf9367def7378f9f7bdcb4d69b72c790016a3,0x12883886b71d1c10715a9275c86a435b9eed1a435afaea33792019021abd990ff16086886b7dd315486ac6acbb2d313171737fbf5dbf7bfc9eff7fb894a52b,0x49862a1d7d78ae5431b45a2ba9f68b4ed41ab83007a86603769dad75aeb3e70dc003b5f0fa87e1c320a4fc8790d4d4d4d4d4d4d10d6b128d6a76d9a98946b4bd,0x95727d6bad7466e01503b5f4eba2bfe574e0c01ea1980f4403201ebc32839a9a9a9ad6b5a2b350aea6a68cd399bb1eb19576f55f52d16b5f49d3e8afef5bfc7a,0x980fc57afe030ec780e77df01c3f8b055e1c0638bc5075cc3e7a1ed3a62b87e278d0c8076880c983201d7ae1fc58f163c07bf6f89eb7c580ccdda9506a9ccdda,0x4631bd6b98debe0b6bdebbfeb451b5ef528c5e31783bc1980cc07783bc1980cc079f3861ef5e28c6a87315c55457ae1e78d0c38cb631d9e7438655ebc518d5d5,0x3bdef5d5fcdbdef5498498d4c18d75ce627bd31aecc6cc2c965cf55d97aeab5ebb5ed7bdac9660cd3ef7bd4f29def7ad7debbd44c96f5dea435deb19d77aef7b,0x14a53fad6b5a7dd87f67ed9f3776379ff539ff69fe4ef76def76def763eef7bb5b77bdef7bcfbdef3ef7b88bc45f7b24eb62d53aa75d6daebcf5def7bd4b7b,0x8eaeb6ba73b407667ae706ece1f7c2eb32945970feb5ad6fdf8aa529fd6b5ac9def7bdef76def7bdc67bbdef7fbf7efd4ff53fd4f3fea0369fedef7bfdbfd7c7,0x171455775728a767da40a714ede7756d29c53870507f160a28a7025160a28a759ce7385c2e73b6edc770b93b86ceb39cedb9ce72772729c53acd9dedd61770e1,0x1714514538a28a29cf6eb9c53970ed57274e9ca6fc9450729c1f543ea8728394e8d343b8a71560a758d5d5b0514514eb161d406d80e1ec5828a75728a7626557,0x681dceedef7b4b92552eb5ad67580221dbdef7bde7b0cf609f6edb8f29dbb6eafbdb8b7b71076dc66edbb7bd8dbdbabef6ef05bdeddc0682237bdb9d8994514e,0x3cdce725ce7393baf14ebceb36529758bb8708eae06ba73b42e00e3738370031b3645d6b5ace7157392eb3ace7277bdef6edef7b771cef7b7392975ad6b3b3e7,0x1def7bdef7bd96f7bdef64445446ecb7bdef7e365b2222222222a1f765bdef7bd8d5c6afd47b1b64444343bb5c61abef7bd91116baeb422e739241c2e4ee1e6e,0xa7656cb75f71aeee89d2891c8888bc1782a1b7c6f7e086ae357ae455c6f15f57d1ab8dbdd72ae316f69def656c924445b2da5294cb9bbdef7ba2b764445ccb7b,0x484d457a2f4ab948e8e55722afb]) (by decide +kernel)) (A (f8 n46d8_1 (Y n46h 480 1024 [0x1a37664c5a7769cda5b677ddf0ac7ef9638b4f6ac7a6b5638a9a3f4a8a5691d48bceab0b6ab98a6e68dd8ef2ef34668936758fdf0931778fe299d58f9c5c9e4c5,0x26e6b8d37337ad0f9909ed54aed534eca536551727cd1a4f46a7eb4698da434664c697df158fdf2c7efaaef963d5163f7d4deac783df2c71a3b45a4b45a85a85,0x14cbc39d4fabb4baf6d5aeaf9c58f46ec26264e6fdcd17dd6dbfe213673736cfc4de3f8ae74dce79566cabf62e2e7bcc41b37ad946ecb676cfcdcdb337337bd,0x359eae6ad9596c5c5c9f77eb1df5bf7bf5bed5dbf238d8df636dfadb7eadd86e6d99b9b66bb666e570dcdb3aeb4dccfb666e7eaad4d51b54e95973e95ad36b0d,0x3616d3fd4ff53fc94fee69b7eb253fa9fd4a7f5bda94fe4a77fb694fecff93fbc7e4fe4e1ca5294fee7cf9f3ab3621db0368ed4d84cc3f53b0769fe4954c29ab,0x8a44a8ac56356ec1b1360f7ddf0f81c98930ac71a8a338dfbb5140fee694a7f7e7bb5294fee7cf9f3fc94a53f93cd294a531cea5294fefdfbf53fd4ff53987e,0xd9765a6158b8b9b1d8adfcd1b1b763b9931b1777e949512a5523cd761b2f98ef732793c98a73954aed65cfe3e7c337f8f077b112624dfc7cf9f78f85ef8fe3e7,0x114f8ef7bbc39a5361bb36c9b244afa44afa45291fdfbf7ea7fa9fef987ec3b69f8fedeff0a473fef1f9229fc25523cc6c3e3e29b02912a25452330fc37f6d31,0xfe5fea6b930fd87ed38984c9cffb78e9f1f933ff53f4fe9676a62e2e4922661ccb5f62626c7cc3f4bff69cb7e4dadf93fbcaa7f9fdbf7b48a77bdf314ec7e3ad,0x69dda73696d86ccd9f87c9b3980687cc4fe5f34ad3f931367ea5717129fd78734aed2eddb2569855313fbd29f5f3f4a7e477be9f9b92bea53f79ea77e99fbf7e,0x1367e3f45ed36fc9a4c9e4f27f69bec4d81f26cc3e4d9acd987cafc4260f9ce6cf1bdc477c07ce7903e4d9e21a1f33cd987cfd81b2d9d8b8b9bd69b99bd6cc9c,0xfe7fdef7bcfe9f4fdbede9cdb4e6fffffd9b3fcf9ff01dcff0aeaeddd5a62cd2b0adb9a99cd76965f3935ecb6f62e2e64f2727edfb6b7d6feefde5b6c6fee78,0x6a5d4ba888b472d5816e8eab5ad6ded3fbda7f7bb7ef76f4fa7edf6fde4ff7b4fef69fdeedfbddbf7bfdfe4f27bfb1777e94a536b5ad9ff7bdef3ffe7cf89ee7,0xcb7b559765d97b55565aef0aad6b5b75782b15e05b2b5552a32b1115aa5c79b6b597ce5912f8aac562cf5544552f472e29ba35da5b4bcea9155b9d56aad55af0,0x3436ef3ef7bdec9b79f72914b9f3cb8aee7973ef7bdee5da5294ec51b58a376b1173b55db116db1b486ecb79e5cf81ee796c456ab126a2d8f558aab5aae6b90b,0x56bb2d7782d6b5ac88b472af04dd1af7b4ef7b4ec936b15b76da5294cbbbbdef7bb37776b1173b6f69def69def7bded5196f7785b7bdee3dddef7636ed32a65,0x36b2f9ae42edcd765d976bc176b5adb5aa32b15eba5b2b2d6ff695888acb5c7db6b597ce5912f85d8ac59d6b225af472e2dba35da5b4bcd72175feaecbb2ea2d,0x5739c8fc11e75ca48c8d24722411eabaaae717dd557255295ca5294a4a91a7254248e44823abf623db67692db0b0b0d5573aae0bbaaae6c4557624acb63aec4b,0x1dd86f3e7cf836e7ce54a91d88f991d88f991a4a9191954cdfa54a919523b434aa4a9191d9da92391208f69f047b4952a92a94954a6448909234c7fa54aa4af8,0xef7bdda5bb4954a529b5ad6def7bdef69def76def7bdc81bbdef79f7bdef79f694a536b5ad9f3e7c6373e7cfbdef7b9f6e7db4954a529b5ad6ac7624db6b693d,0x644823d57555ce33baaae4aa52b9b0f4a95232a47526954952323c55092391208eb2d8976dbda536c2c2c3555ceab83eeaab9da776def7bddb76b5ad6b4e1bb,0x1c237472952a47623e647623e64692a464655294a5292a469b3f524722411ed2548f692a55255292a94c8912124699074a95495f0b9ce47e08f3ae524646923,0x36b5ad6b5ad6b115efa562b5a42db5ad6f12d8ac59e54ca472f394ac52e8f472e35ba396d2da5e76b158b9d92548c8f9a79d8ac56acf626db77695d222d1cba3,0x1b67cfbde7d17d17cf8e6e8be74952a9e76b73df3539abddadb72769a97d9f3679f3613b3e6cf6e76b58ac56b26d6e76b158b9d92548c8f9a79d8ac56ddac5b2,0x252af1d78f2e3babc79532242762858a2bede6a8c8af0e75bec4fb796d31b12acb12ae15b12acb6e764ed3b4ee0edb5ebbbb24a954f3b5b9e4f27934e72a9e76,0x3d08146faee05a28f7bdae3628dc0369eda6b7c78f04c4c4db4ed257848bdf492a8d519264484cbfb2f6eef5ddde1bce06d22bc39a65912d0fb2ef6bc79652,0x451c0fb8268a39ff5e8dc1b6fed147006bffb856e07a28e75d913643dc27701dbf77c3c9be2fcdf0fbef8147e22ed8b771bdf17de893127e25e6c1d78b705d,0xebe9df7c78c37676d91b645dc73713dc336c2d78f717d1f37799f6dc537bcd5e6d77be31bdf1506d75b14ee21b4def8f1e216d1478468a39b35efdc1f6ffd,0x7fffff7fbff9f36ed37e7cff926e7f85f75f635bafbc3e5be312df105ef8d7d36ebe1b8cee1fbafa08dc5b75f131313501af4ee31b876ebe80b601dc77715d,0x57f39d7f392eafe73dad6b6f69fded3fbddbf7bb7a7d3f6fb7ef27fbfdfeff7fbdfeff7f91eefd294a6d6b5b3fef7bde7ffcf9f26dcfffbdfa7d3f6fb7f8d9b3,0x12222222def7bdde1b2d91115b9d9292a553ced6e7b4ed3bb6edbc9ef22d4e72a9e76b675fcafe73e4fabf9cf9f7bce92a553ced6e66cf2769ad378367bd935a6,0x8dbda77bda76492222d96d294a660ddef7bde53bb2222e65bdef7bdef7bdecb7bdef7b186186a237636f7bdec711b1b6444430c3655a30dbdef64445e365b222,0x390ef8b0dec9b0e6c2422c3392392528e8e9e645cf69da765bb6e47dde51a9191c6188861c40e206caf4710367dec62472491111455a5906f82dec9af026392,0x444a88a71173843ea04538a7284a11111111111b63b2538f1a71dad8f69da776ddb7246ef2dd4e3c69c76b6319866cf9768cd9f3ef79d38f1a71dad8ec22bdb0,0x39cefe7ff0f61fe7fce5aa3f3fe45bf646cf7de3646c8d8bbf352655fd7fffbace708b8445c2e19a6d44731db0895d089570888a770895708e31b0b8445388e3,0x1d752d4486a3aeb6d750cc07aeba8da98d377531ad91b2366caedaad7ab80076bfbd53e9fb7dbc45c003b5fdebad6f5e19f14fa7edf6f0cfffffff87b0ff3fe7,0x4b9d71def6ccd44eef387befb61e7ce373eeb8d9c6d4a336dae3651bbb2367bed8d9b3636ed6bdc8aa522a93b506ba80475d6bad6b51d888ebaeb6e7aa3eb5f5,0xd8e55d71ebcf5d752d75a90d75aeb6d750cc07aeb9d6ea6351b531baa3531ad91b2322edaad7ab800726c2330eeb7affd75d4751db336f694a53e67741ed7221,0x1176a0d75d5da76b5a7080445ce7253b9cec6e120e1c6e47739c55ce0c01b9cec5dd7b4ed75e7591b2366c952aeb04d50e76a0d7506b5aebaeb5d6a3b1fd75d75,0x2364642a55d60e143846da8350581a06800739c2e10001ba134000630081201b02c000360bc1803002f5e06705e9d500bc0cb741646cf7c01b3677b05808aa01,0x6f00001817b1305e0591b22b05ac02f0a01ad3b506baeae73b4ed5ea87384020739ce4a5ce763769c66ed63723b9ce2ae70600dcecef5d79d8bbaf1ea875e759,0x8d91b236477646cec763b11995764e044446c8d91d75739dabb50681ad75003620105ad600016e6001004800e60106306a03306b8eb8004400001605e0c01de,0x10f53535353591ecd499575a271ad10d10d6ab546b535356b5adbfdfeff7fb1d8ec763bdfa452361b0867619fd8645294a6d6b5bf7bfce3bdec473e7cdf738d9,0x46c8d91b236452222919f090a4486c8d9176a0d5c003b5fdeaed3b5aeb5d06487bb4ed6bad74190c90fdef4e0c01ea1980fc3d86434403cf34836a80f5a20190,0x7535349c004e00001cc1cc09d388138a452200c8a7c538123b0271ae92124d71d8318a404053a71bc005e2af1578130bd9eede014378a286b88d7abde186c8d9,0x75fbfd27763d63727d57d4b45ad7d6f7ad0fdeb7e434e0c01ea1980cad100f3ed20507af0f61d7d1310183f042b8636a6a6a6a6b5ad6ac7d9a93ed10d16a7da2,0x9571b7e31b7e312214e327186221bf171b41d2bc46286b88c3572861b23646c8d91b23646c22361c62436121b23645da8354eed393eb9ebad79e9c003b5fdebb,0x1221bf463685ba3f11ac35c461abd861b23646c8d91b23646c8db76502361b0f6502436121b23644ac49d3fa7ede5e9d38d938d884887c7c53a748eed5c776212,0x8c3646c8d91b23646c8d8446c236a0486c243646c8958adcfd1fc4cdbec5f61b0dac425621b78f9014f6c636b271ddac422f8ac55c6dfa03bfae2443cc647186,0x11d8a444a88d91b225a96bcf547d75d75d6c361d48488750c8dbc53db18dac9c77a9096b5c77ad71b6a4048879984731a9831aeba331a1e98d44c586b88c62b98,0x257dda3f47db7bdef738eeff7bfb7dbf7bdec763e3e3b8fb4effcd64d86d6b095f1f48ed23bdef6527293fe74fa2695e3bd88a74e3bb236763646c8d91b23b11,0x53bb1b91ddb77ed2e4fa7ddfeea0b4a99b8b7d8ccf1b8cd1f1b8ab9ce33763c7ee4e538a4e52770cc9f45d29de9caf7274ee77e8768fd1eeff715fff2be66ef,0x48aa3d7133fd01dfa71c78c538f1a71a3a3e3f19b17d1b466f14a46b88d8bd72a30d91b23646c8d91b2364e955ca044a89515ca0484a890d91b236763b63727,0x8c3646c8d91b23646c8951112a376a0484a890d91b225538cae348394f95c7f8fd1ff71d38c719548a51c51d2257c7c80ef71d38c4f38cae34e319ae571908be,0xeff7fa3f47bb1e3739ce763723b9d8c71a45229170644af8edd8c71b938d7c64248f5c76e4e266e2038f18bb1e37634747c6e19b17d1f46670a5235c46c5eb95,0x14ffbd97ef75ff7fa1fbf33fda7f7bfddbf7bfdfff90fdefd294a6d6b5bf3e7d2373fd7fdef7b1bff7bfd1fa3f47e8fffffc7b773947eff7fe365f776ee728ff,0x12fdeff7ffe43f7bf48c9186221bf38da4ee7faffbdef637fef7fa3f47e8fd1fffff8feedb28fdfeffc6cbeefddb651ffbfdfe8fd1f6b5ac9f4fdbedfbda7f7b,0x4862b38da5694357def7bd8dbdef7b4a72c69222229f14f8b0e773edef7bdf8d96f7bdef7b188a22b1593e9fb797ef69fded3fef65fbdd7fdfe87efc87eff7fb,0xcfac27b1613d95b3edee7d6139452724dad62b274f8d294a7b115b7b4ef7bd99a7def7b2def75f7bdcb5bbdec86f7bdef69f7bd96f7bdef7bdef7b4e3271862,0x12a04f6b5ac0b13e061cee7dbd8360f1b2def7bdef778a2af73b5b999a7b27334e669f76ddb619d90da769ca4e527298d427d2f4a4e9d3a74e56f69f9dad60858,0x801c80090581606c09d8360334fb06c05bd82bef603c8360200def60027def7bdec1dcdbdec1bdeef00178abc55e067bda66de057bdb06c035e2b77b7bbc94e0,0x4b5afa22d380076be5ae8aff95d6f457f7f8f4e0c01ea1980f58b86403d57d1363183f18eb8636bc32839a9a9a9ad6b5ac7a2d4fb45a2b350aea6a693d800b27,0x7f7f5f4e0c01ea1980f4403201eabe89b98c1f8e75c31b5e1d839a9a9a9ad6b5ae7a2d59a8d16b9cd4e7a9a9a76a0d53bb4e4fad4b45ae93bb1eb1babeabea5a,0x1ae30c36a51a7ed71b29ddcd41a8f7ad1a0888af0ddad7b76a0d5da76b9ea5a221ae93bb1eb1b93eabf3d77a1325cf5afa22d3800773d7f996bae7ffcf5bd73,0xcd4d4d4d6b5ad10d1686a3d16acdd9a8351ea6a69c003925fe94cc5bbdeb7bd91797a5294f99dcc5a445e5ccbf7bd75d7f5fdef7bdee8add8c1ee4d46c31b50d,0x747e8f76a0d5c8fa4776b52d16ba4eec7ac6e4faafa968b5afadef4e001dafef5debf7fadeb43f7e434e0c01ea1980f4403201eabe89880c1f8215c31b5e1ec3,0x12f904e9a9483fcd8d29024be520c690274f6e6dcfdb9f07f8009ff482f00178abc55e04c2f6a3b78004de4de07deb73e9d00027f47e8f07f8120f9f7813ffe9f,0x1c78f497012076be9d75ffad4b1bfe67a70600f50cc07a201900f5a330ccc3d78650735353535ad6b467ad4fb5ab3f66a4fb53535ccbe409017cce5a002400c60,0x74e0c01ea1980f5300c807aafa2648c1f84d70c6d78690e6a6a6a6b5ad693a2d55a8d16933513a9a9a8cbb58c8354e9ddaeb5d0390720e5c5bec667ae8cf5c7a,0xcd4d6b5ad10d16ab28d16ad2d9a95946a6a692ed798354b93a49076b5d6ba4e976f4794a5c9f519ae9d4b426493ad7d634e92e0240ed7d3ae93fe9d6f49fdfa7,0x3fa3dda835763d6376b5d6ba4eec7ac6e4faafa968b5afadef4e001dafef5debf7fadeb43f7e434e0c01ea1980f4403201eabe89880c1f8215c31b5e1ec39a9a,0x124d70012048018c08e04e302400f4fa7f604ffbf48009ff482f0017b1de47bd5c035eaf786002617b52dbc0fbc9fd0007e8fd1e56a005e9f2003fc09fff4fe8,0xfd7fdff3ffe7ffcff98c8e30c44357f186afcc6ff2ca06d4f4b28ff1adfa3f47e8fd1f994797f3f2fffffbc779e651ffcff9fe8fd1e900129c0906c09c15d240,0xd770c35728673b171b54d29c50c50c66e2c78dc44453e71163c64e714f9c54a958a90c451123923a7e78ff1a3a7fafccbf655ff9fa3ff32f22f22fb7dbede5fb,0x6d5d9f2533eb09ca293bb1e3c78cb1babbb1e3763719a7c6eaf8c9c455dc9dd8dce4e66ec64e2271139d8d36337588adb763c7bb15738a95b1573864ee18886,0x49ceb13e75adb3edee7d61394527334e669f9c6633cd3839334e9e69e69d294e90ca432527293a74e9d39406a13eaba527293949f9d88cd84f62c279f589f58,0x1e7cdd6e6ededcedc74eccddbb6edb7687736f641db77736f6e7274ee293949ebb864f5ca19c539ad427de7756d28a715bda7337589f58773b5ac4f9c5627d3e,0x7f7bdec6ffce9f61d2bff7bfd1fa3f47e8fc39dcfbf7fbff1b2fffffbcf773effdfeff47e8f7464cec66e4eec60e5d8dc669ccdd5f9938ad5dc9dc0e5ce4e66e,0x3e9caf77e8768fd1f3e71795f273bfdc57ffcafe8fd1e9ed64fbda7f7b4ffbd97ef75fd3fa7edf6fd0fdfefc87ef7fb4ffbfdfef7fbfff21e9d3a74e527293d7,0x2e333376dd8dd8dc9dd5f99388ad7727739c9ddcdc55c9d3b9de9727d3fb763fdf95738aff957393a77149ca4f5dc327ae50ce705a84fb1694e]) (by decide +kernel)) (f8 n46d8_2 (Y n46h 480 1024 [0x957224911111125294e322222c6444458cad6b5b6445b2b1111158ad6b5861861ab911110c4444430c36c9a30c30c30c44444444444444444444456222222222,0xe3d752d75c7adad6b6f522d95b5d488adaeb6b6a31818c57d48c1181b5d4c18d7518c6cba63518c0c6164b22d4964b2d4b5592f5d56bd6cb25912c96608925b,0x1b5ac30c30de0ab911111310c43111110c430c36cda30c30c30c4444444444444444444444457a6d8888888888888b1ea455f52c7a916a45ae3d71eb5f52d4b5,0x15b5036cfa50c50c50c9c91c88888814f8adfd9f15a7c431144458c88939112391123911123a3a3a3f99222d95727d5044445e64ad6b5b6445b2b1588888ac56,0x1304606d46d48c1181b5d4631b4698d4631b30b25916a4b2596a5a92c965aeab5eb65ed644b259824724e9d1d1d3f322e69d364f622b5a49db104e3271862218a,0x491c8888a7c53e2b8367c569f10c4511163d4893ea448fa91275def54ea8fad7d4b52d79ebcf52d4b5e7aeedbb6f522deebebbd48b7bb6badb7a8c606315f52,0x8c636bd31a8c60630b25916a4b2596a5aac97aeab5eb6592c8964b3048e49d3a3a3a7e645cd3a6c9ec456b495b6cbf538c9c61888629cd40db5694314314327,0x4888888af5dd96f7bdef64444458f5224fa923ea45a916a8faa3eb5f5dea5a90d752d7521adad6b6f522d95b5d488adaeb6b6a31818c57d48c1181b5d4c18d75,0x96f69def69f6492222d96d294a77e6764445ccb7bdef7bdef7bdef7bdef630c30de375f7bdef7d47b1b6444430c36dba30dbdef64445966ecb7bdef7e365b222,0x46263922c658cf38f19e7fcd8cb35d2c76c76e62fac42f8ad692f6d986e2e3631862218661986dbb4661b463586b02c644444b8825c415c5ab882b2e20862639,0x12c45862f612116058cb1839c78c8099c64264b1db1d8a96fac59a695ad266d8862e363186221880cc36dfa330da31ac358163222222043d995c7a3d99587b32,0x6c31e3c78cf38f19e71a3a3e3dc7c78cae34747c6543254338be3c78be34747c6330cd8bee1a3362e3362e5717b0c78ec31a3a3e32c4581622c2e5d2c45815,0x77f25bf9b6fe48626392b63b2538f1a71dad8f69da776ddb619d904e3c69c76b63203367dc7466cf9f7bce9c78d38ed6c642c2e1161736dc237bb845867b0908,0x138410c4c72448e48f376a3a3e65b32e91799b23db63d88ad60cd8322103238d42e8c459881b3119881b72dcc40da31ac3373123911116fe4b7f257b6dd3bbf9,0x94327247222229f14f8aecd9f15a7c43114448e494a3a3a799173da769d96edb0cec824647186221887a5036e7be940d9f7b19248e44444408e1057569c237b,0x8c36eba30c318e638c444444444444446398e4444457bed888c7231c88888891c93a747474fcc8b9a74d93d88ad69376d98ea71938c3110c545a81b74d286286,0x33e2b4f88622889244639118e664444639118e9c88888b99251d294a666d231c8c72231c88c72b118f6b18f6b158c731ec63d8888861861a8bd2188c7231c886,0x100d786bc440201110080444440220588888af115e24724e9d1d1d3f322e69d364f622b5a4edb104e3271862218adb5036eda50c50c50c9c91c88888814f8aedd,0x8e17a222a940901b02a940d8124701110006644444400272220100044000470023202c64440058ad6002d6b1111102d605e002f5e002f0c5788af006bdbbede,0xeaed3b5aeb5d383007a86603d100c807a7080751cdb448688090cdf7c31ea04a7101d3b5c50d7d480e9bbad71204344ddf100d49901b23646c8d91b23646c8d9,0xb80076bf9c6ea1ff50190d10fcf348673be53886870e2b55f521adaf75afa5442a20806408694990f9a9a9a9a9a9ad6b5ac3366a12a8d10d58d4851ab1a76a0,0x1ae60df07b6698ae1f89e34320193064c1900ebd7fd1fa3f47e8f0ff4061ff8786effff8ff01d8ff1f60376a0d5c1803d43301b886b3bd76b521aceb75d77c403,0x3a3f47e8f77fbb0edfffb1e53ac7d8f29c518bc62f07783f0603301880ef07783301980fc77c195f7bcc7e7fbf3c6875febf8ae1a93fd037c32af0e031c5e283,0x5ce28a714514514e768bae72e1d89b93a74e538af2b44d2827e13f2bcaf77fb8a29d24eb94514edd371328aaee28aaeeae514e20e29db16b8a70e0af77e8768f,0x14e19453a49d72b52b5bb6e2656b5f4331450640ad14e06a3a076be13d43f283d7fe8ad4b3bfb0ef95a9a9a9a9a9a9ad6b5a2b563563456b0fd9a9634538ac4ca,0x43af5c328386b4ad8f4a2830e4fd0986ebd79c62c58301d7ae1941d82ac145061d8b01e25b602613b160a76b8983570600f50cc06538ad1441dae27ac4f5d27,0x8d37f8d378d3794e3189de7577141955ef180cc075ebba49d728c141ef1b899462b86514194e0f5ed706603301a74e1941900c98328329d7b5ddbce30b80998,0x427e97f5c7eafa93527f9f3e70fe1fc3f87f2043e79d0fe1f40df21ea4ff3cd219cefe8fd1fa3f47e4fb9368d37d8f1a6ff034d63f47e8f1a6ff1a6ffc73713d,0x2de49b76f5ccddbd4aadebb7ae66f5ccdf1ddc576b9ab983d7307ae66faab8d509941c71e380e57d70f07efedba1ebf84d2eaf826afb5755715fed101eb8726f,0x8f87c139a3667d201f6dd0e4350daf04eb76f24eb8c30c1c261c275eb87ae1cdf37af24eb87ae1f3fd0f28687ce3426dc7cdf2bdcab6b99bd80f5cc1fc57358,0x8fe57aadbacc0fe7558fe57ae2dab6eb1fcb72838e026380e504dbc93afbaeb7ae6f8df37ae3eae13f10eed7aef9e87ae1f5cdd6f75add676bc19addbc93ae13,0x3ae2789ea3ec4f5af5f5afa90d6b90d4618c6a8fb57139ef7537cdf6dd6fa1eebac07addbc93d4c57ae635957651dd5ceb755b75b71fceb6163f95d8d649eab,0x10781c58371aaa0a00e0051c7d5d538f78a2af00dc17e418c697e43872fc9b829b8e351c372b56f24f5ddf5bea4086b5cc57315f526315cc136bac1ba60c493,0x1af78700ae0d836f5e1c001aeede2af157a73d01000e0040001c001a8e80e3835419f3de28a0e5071c00ad134a0faa1f56f141ef0252d0e0cbb4705f937160038,0x9455e74adb29ea5f3bd74fe5d60038058706a870070071c71f0f8e3de28abd3f971b89fccfe5d8cecfe4dc25e7f26e070380431bab5c038057d528700077e4a,0x12041d0cebab80700aee70e0003f33abb89815c04ce70e000d7b5c55e2af14538a71071441c71dc3e762f8bdea075c3800e01a3eb9c3800345d71c71f0f8e3de,0x1ddf5b8061af627aa3800e0189ea9438003132b13aedf75d6f5ef57af7812a6ea83136f600380586f899401c01bb76eddbde6f5ef01b8caa0c6b46556faa32ab7,0x4a954f3b5b990b669cc409939b7bf16cf3f623b119ebd701453729bd70155ebd7bd8982b8313bd7b1300313bc557bc537bd8980800700c4c001c001898313ae0,0x1b73b25254aa79dadcf69da776ddb6190c86764139caa79dad9c876233efbbd88cf9f7bce9]) (by decide +kernel))))
  have e8 : 159 = n46d8.length := by decide +kernel
  have f9 := S n46cfg (nx := n46x8) q8 e8 rfl
  have q9 : L n46T 9 n46d9 := (f9 n46d9 (U 1024 51 [0x9771497791c505014714974dc976409707c1f0501c0501f042600501c042570501f042590501f040160581403c1405c100381403c100381407c107141403810,0x140401f040140416e5b810601800501f05016050145b81404014788147941404010050105b96e0416158537799614dc4b050144dc1404010050105b96e041c5,0x19025c1f07c100701007c1098410070100581605a4a1f41f0424c1f41f0400f03c1f4dc0e0416d0381f4dc0f0400e25c1f041d925c0e041e10501007c10051e3,0x160401f040160416e5b8101f5e81f4124dc10041370416e5b810049614ddeb58537585371f53725c10040970416e5b81004897764977a9d925c7d764974dc97,0x16e0580d0741e036521ec1e0365a1ec1e0341c0707c03c0605c0d0380603c0d0380d0780d6d00d0380d79c100401f04010615856141f04016058105b96e041e9,0x65b8060180d034066edbb019f36ec0611c061f0061ec0d5b80d0340d0340d6d00d6d00d7c1ef6d1b4035b41f1b40340603589036650581e5b81f0366807c1e,0xd03c0f080060380d5b40e0800603c0d0380d0800d7380d0380d0356e0356e1ed6e5b87b0747b035f20347b1f16e1f07b0701e1f01e0341c1f07c7b87c7c47b,0x470187c0198b0356e0340d0340d03412035ce035f57380d1f1ce034060358903663058205b81f0366907c205b8160341d0800d0701c04a461f0200364d1f01e,0xe03416034c0034160340d5b80d5b81c5b96e0481c0801c0800d070121f16e1f0a60747c035f60347c1f1f41f012634065b8060180d03406049d3019f774c06,0xc00400d0340d0340d3000d3000d7ecc00347c3000d0180d4b80d058160441c0580d944100580d96c100580d9147c0580d9387c0580d03c060580d038060580d,0x1df04016034160441179c1004016044100340d04011784141f0160447c0340d1f07c7e87c7f01101811018060340d0192e778067f52e0192e0192e018160440d,0x1304c1304e5c0581b06c1f06e6a07c1b06c1606c1d0701b06c1e06e6c9881b06c1c06c1a06c1b0641b06c0f04c1706c0e06c0f04c0e04c1b06c7906c0e04ddf,0x2055e5ee81d7906c1b06c1b06c1b06d9404d9404d7904d9404d94650138319404d9404d9404d9304c7904d7904c7904c7904c7904e0480c791e4131e4791e413,0x110701605811070160581107c1605a430501604650050160440f044160440e044160440e0e016044c00e016045fa5e60b5e6017a20a819797d2085e60278a09,0x7b0507b052010521104411044114b8114b8114b9dc046124b8114b8114b811058110e0c00e0111ec38070383003830038840c005014300380452e4b81105816,0x1a06c0303c0f06c31038035b40e06c3105c0303c0e06c3f06c039f8b706c1b038030441c05816058116158561416058160447b0701c1ec1178c140501604414,0x30c4141f47d0507b1f07c1ec120fcb704a142dc0300cb70fc310fc3f0c64f0581b0501f00e6b07c1b0501600c1d0701b1f02000e6d9901b1f01c00c1906c12,0x1600d27300160e01600c7c1ec7c050141f47d0507b1f07c1ec0305003050031f0031f01b06c1b06c0306c12050311f4141ec7c1f0310492d0c6154b4310c403,0x7c1f0383003830038864c000c03300380452e4b811058160441c1f01600c1c1f01600e440581600e5d0581600c1f0580303c11058030381105c0303c0e05838,0x11045e905816058111ec7c1f07b601800501600c16044031f0031f0038080386811044110452e0452e0452e7241186d2e0452e00c030441604438300380447b,0xa78520480e2f89e230540f0540f29c0f0540f0541503e320540f0540f0540f889e08aca929ded8a0a78860089a2003c0f03c1503c158c41503c11070161f016,0x16a09ca509d6909ca509c1209ca504a2329427294a509ca50480e09ca52940e0482709c2709dfb29e2e29e107aa2d894a77d62a29e197922c890a77c1ef8c229,0x21d07c1207e3d05812071690781299a3a0701206c1b0481b06c1b06427064275a427064270481909e7306412064270642705c1203c1903c275b6720381903c12,0x383003830038890c00501430038058110383830038058110452e4b8117f16990169844128fc125a4128f012869e58fa385a5f18ed6906c1206c1b90a418e416,0x119b81c0581605811858160581197c160581107c1605011044110452e0452e0452e6f0119d52e0452e0452e044170440f0440e04416044110e0380447b0e0a6,0x160462530014050c00e0114b92e0441604416070160441604416924160447b298a61ec160441605016920140507b0507b0520505238058160441d0701605816,0x140581104411044114b8114b8114b965046764b8110581103c1603c115b41603811058114b8114b811044380e0111ec38070380483830038058110383830038,0x1c05811058110581605a560587b0481c1ec16058110741c05816058119c01c058160581107c16058160441495414044141ec141ec1481814048160460d0525e,0x310681a0c678068310c40300c310507d1f4141ec7c1f07b8d23326499038032640303c990383526435264358be272649900c9900c990d4310d4350c41604416,0x37e47c99c030707c0507d1f4141ec7c1f07b06c1b06c0305003050031f0031f01b06c0306c0306c1b90a418e4140c47d0507b1f07c0c40e0c41700c0e00c0f,0xd5b80d8da3568c0d0380368c0303da30380d0740d035a30340d68c0d68c0d8c22968da300da300da303406035890347c1ec7c0501600c1f0501f00c160501c,0x1d1ec03050030501c07003070030780d0701d1f00381c038ec140196e01a1f8780e0181700c0e00c0f6940f018060340d019a5694069e5a50183100c0301814,0xd7280d035ca035ca0362a7280d1f1ca03406035890341600c1f0501f00c160500d0756e9bc0d0501e0780d0516e5b81483e0e0800399c03952531edf60340d,0x7c1f1f20340d0747c1f2081f23c634065b8060380603c0d0380d03c060180d0340672dcb01a7a72c0611c061f00662c0d5b80d7280d0380d7280d0380d0740d,0x12400c03490970c497640970580d07d6e07c0d0596e0341d5ba710356e080200341c5b96e0701c0701c0701c0800d0701d0707c5b87c29a181f01e0366703647,0x1700c0e00c0f0c41404010050101f07c04161584319ed610c43100c030c63707d2425c0e00c1f00c0f07c0e25dc10501007c10050101f07c0412425d2425e2c,0x7c0700307c030707c1f01f0407c6e41484c1f07c0307c039601f0501f04010954140407c1f0100581600c1600c1f050169201400c7c00c7c00e0900e3e03831,0x1370416e5b810585614de7c58537585371f537754970381007c1003897758970401f040970416e5b81075497754978b5d525c7d754974dc976409707c1f051fe,0x10041c004016058160581607c1005a56058105b96e0421c1f41f0401f0424b1f41607c1004249058105b96e0407d8287d8fc0e4dc0f0400e0400f4dd3704010,0x140018470187c0181c0340e0341f0340e0341c25c0d07c100340d0340d035dd035dd0362e7740d1f1dd03406035890341f07c107fc100701007c10070100401f,0x1003671034100707c07c0d07c0d0707c1f01f0407c070160707c0366f0347c1f20b1f2400380603c0d0380d03c064dc06040060700603561034065016101a7d,0x2734a80e4a00e4a40e4a00e0380e0380e4a00e4a00e8c928039284a00e0701c040160580d0580d070100581c0401c1ec1f0341f0341c1ec1607c100401c0581c,0x7f5299f529039ec03a77039f803929849eb9f2764a5f79e92903c0f03e1b79a7b9d5297ce794a6170380e9d21583278]) (by decide +kernel))
  have e9 : 20 = n46d9.length := by decide +kernel
  have f10 := S n46cfg (nx := n46x9) q9 e9 rfl
  have q10 : L n46T 10 n46d10 := (f10 n46d10 (U 512 56 [0xef8fde1df4783e1eb0ef8bdc1df3f97dbea0c03c300f0e83c300f0c0601ff30c03c300f0c03e4e0f1083c3a0f1083c420f1083fd22107884420f0783c1e0f,0xf2077e41df3787e3ec]) (by decide +kernel))
  exact lowSearch n46B q10 (by decide +kernel)
def U0 := 0x4c004fa04ca040a0
theorem B0 : baseOK U0 n46R [(0,4,5),(1,12,14),(2,1,5),(3,5,13),(4,10,26),(5,8,40)] = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem L0 : LowN true n46R U0 11 :=
  lowerOfSlice (show SliceProp true n46R U0 (0xffffffffffffffff,11,[0,1,2,3,4,5],true) from mkMap (m := 0xda9653) n46B n46L (by decide +kernel))

def raw : Nat := 5476464696781455520
def wit : Circuit := ⟨[⟨.and,[2,0]⟩,⟨.not,[1]⟩,⟨.or,[4,2]⟩,⟨.or,[6,3]⟩,⟨.or,[7,6]⟩,⟨.or,[8,5]⟩,⟨.and,[4,5]⟩,⟨.or,[12,3]⟩,⟨.and,[10,8]⟩,⟨.and,[14,13]⟩,⟨.and,[11,9]⟩,⟨.not,[15]⟩,⟨.and,[17,16]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := U0) (V := 13) (p0 := 40) (p1 := 44) (p2 := 46) (p3 := 47)
    (by decide +kernel) (by decide +kernel) B0 L0 h hlt
end PEqualNP.Outside.V_meta_127647__k13

theorem PEqualNP.Outside.V_meta_127647__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5476464696781455520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5476464696781455520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127647__k13.upper, PEqualNP.Outside.V_meta_127647__k13.lower⟩
