import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_130519__k13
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
theorem levelStep_index {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms} {nx : Index (List Nat)}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx.flatten = next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB,ht,e0,e1,_eM,_eN,epow,eblk,erep,eall,ePM,eQM,ecuts,ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ekwms hnl
  exact levelLoop_ok hB ht ecuts hnx hI Wpart hs h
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

def Wd : Index Nat := (.branch 295 (.branch 147 (.branch 73 (.branch 36 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xff00ff00ff00ff00]) (.leaf [0xcccccccccccccccc,0xffffffff00000000,0xeeeeeeeeeeeeeeee,0xfffff0f0fffff0f0,0xee00ee00ee00ee00])) (.branch 4 (.leaf [0x4444444444444444,0xffaaffaaffaaffaa,0xfafafafafafafafa,0xffffaaaaffffaaaa]) (.leaf [0xeeeeeeee00000000,0xfcfcfcfcfcfcfcfc,0xf0f00000f0f0,0xe0e0e0e0e0e0e0e0,0xe0e0e0e0e0e0e0e]))) (.branch 9 (.branch 4 (.leaf [0xffccffccffccffcc,0xfff0fff0fff0fff0,0x5050505050505050,0xa0a0a0a0a0a0a0a0]) (.leaf [0xffff0f0f00000000,0xeeeeeeee,0xf000f000f000f000,0x3030303030303030,0x5454545454545454])) (.branch 4 (.leaf [0xc0c0c0c0c0c0c0c,0xf4f4f4f4f4f4f4f4,0xff000000ff0000,0xf000f000f000f00]) (.leaf [0x5555505055555050,0x3333303033333030,0xffffccccffffcccc,0xeeee0000eeee,0xf0f0f0f000000000])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xbabababababababa,0xf0f0f0f00000000,0xecececececececec,0xfffffafafffffafa]) (.leaf [0xcccc0000cccc,0xa0a0a0a0a0a0a0a,0xaf00af00af00af00,0xeeeee0e0eeeee0e0,0xaaaa0000aaaa])) (.branch 4 (.leaf [0xfc00fc00fc00fc,0x2222222222222222,0x5555555500000000,0xc0c0c0c0c0c0c0c0]) (.leaf [0xf400f400f400f400,0xcc00cc00cc00cc,0xf0a0f0a0f0a0f0a,0xffaa0000ffaa,0x3232323232323232]))) (.branch 9 (.branch 4 (.leaf [0xb0b0b0b0b0b0b0b0,0x5500550055005500,0xcccccccc00000000,0xffff00000000]) (.leaf [0xf0a0f0a0f0a0f0a0,0xfffcfffcfffcfffc,0x3333000033330000,0xbbbbbababbbbbaba,0xfc00fc00fc00fc00])) (.branch 5 (.leaf [0xffaa0000ffaa0000,0xfafa0000fafa,0x3300330033003300,0xaa00af00aa00af00,0xfcfc0000fcfc]) (.leaf [0xee00ee00ee00ee,0xffeeccccffeecccc,0xf0c0f0c0f0c0f0c,0x3322332233223322,0xe000e000e000e000]))))) (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xffff1010ffff1010,0xaa00aa00aa00aa,0x5550555055505550,0xaaaafafaaaaafafa]) (.leaf [0xffffff00ffffff00,0xe0e0eeeeeeee,0xf000f000f000f0,0x3330333033303330,0xf500f500f500f500])) (.branch 4 (.leaf [0xffff000000000000,0xff000000ff00,0xff00cc00ff00cc,0xe000e000e000e00]) (.leaf [0x5544554455445544,0xaa00aa00aa00aa00,0xaeaeaeaeaeaeaeae,0xcececececececece,0xf0f00000f0f0000]))) (.branch 9 (.branch 4 (.leaf [0xcc00cc00cc00cc00,0xdcdcdcdcdcdcdcdc,0xffff0e00ffff0e00,0xffff5050ffff5050]) (.leaf [0xe0e0e0eeeeeeeee,0xf0f0c0c0f0f0c0c,0xae00ae00ae00ae00,0xe0e0e0e0eeeeeeee,0xfe00fe00f000f000])) (.branch 5 (.leaf [0xfc00fc00f000f000,0xf4f4f4f4,0xe0e00000e0e,0x5555444455554444,0x8888888888888888]) (.leaf [0xafafafafaaaaaaaa,0xee00ee00aa00aa00,0xffeeffeeffeeffee,0xffff3030ffff3030,0xffffe0e0ffffe0e0])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xffffee00ffffee00,0xc0c00000c0c,0xfff00000fff0,0x10f010f010f010f0]) (.leaf [0xeeeeececeeeeecec,0xf4f4f4f400000000,0xfefefefefefefefe,0xff00f000ff00f000,0xffff0c0cffff0c0c])) (.branch 4 (.leaf [0xccccfcfcccccfcfc,0xeaeaeaeaeaeaeaea,0xeeeeeeeeaaaaaaaa,0xff00ff0000000000]) (.leaf [0x10101010f0f0f0f0,0x1111101011111010,0x3333222233332222,0xfff00000fff00000,0xff00f000ff00f0]))) (.branch 9 (.branch 4 (.leaf [0x3333202033332020,0x4c4c4c4c4c4c4c4c,0x5555000055550000,0xaf00af00aa00aa00]) (.leaf [0xbbbbb0b0bbbbb0b0,0xccccc0c0ccccc0c0,0xf0f0fafaf0f0fafa,0xf100f100f100f100,0xfafafafaaaaaaaaa])) (.branch 5 (.leaf [0xffff0c0c00000000,0xffff4444ffff4444,0xee000000ee00,0xf0f0a0a0f0f0a0a,0x1f001f001f001f00]) (.leaf [0x5554555455545554,0xd0d0d0d0d0d0d0d0,0xee00ee0000000000,0xf0c0f0c0f0c0f0c0,0xf0f05050f0f05050])))))) (.branch 74 (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xf0f0c0c0f0f0c0c0,0xfefefefef0f0f0f0,0xffff050500000000,0xffff0e0effff0e0e]) (.leaf [0xffffc0c0ffffc0c0,0xecec0000ecec,0xeeeeeeeeeeee,0xbbbbbbbb00000000,0xcfcccfcccfcccfcc])) (.branch 4 (.leaf [0xf3f0f3f0f3f0f3f0,0xfcfcdcdcfcfcdcdc,0xff33ff00ff33ff00,0xfffffcfcfffffcfc]) (.leaf [0xf4f40000f4f4,0x55000000550000,0xff00aa00ff00aa,0x3f3f3f3f00000000,0x50f050f050f050f0]))) (.branch 9 (.branch 4 (.leaf [0x5400540054005400,0xaa00ee00aa00ee00,0xccc0ccc0ccc0ccc0,0xec00ec00a000a000]) (.leaf [0xec00ec00ec00ec00,0xeeaaeeaaaaaaaaaa,0xeeee0e0eeeee0e0e,0xf0f0fcfcf0f0fcfc,0xf3f3f3f300000000])) (.branch 5 (.leaf [0xf500f500f000f000,0xf5f0f5f0f5f0f5f0,0xfe00fe00fe00fe00,0xffffafafaaaaaaaa,0xffffee0000000000]) (.leaf [0xffffeeeeffffeeee,0xecececec,0xaeae0000aeae,0xeeee00000000,0xfefe0000fefe])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0x33000000330000,0x300030003000300,0x404040404040404,0x505050500000000]) (.leaf [0xeee0eee0eee0eee,0x1010101010101010,0x11ff11ff00000000,0x1f1f1f1f00000000,0x3300300033003000])) (.branch 4 (.leaf [0x3333330033333300,0x3333332233333322,0x4400440044004400,0x5454545450505050]) (.leaf [0x8a8a8a8a8a8a8a8a,0xaaa0aaa0aaa0aaa0,0xaaaaa0a0aaaaa0a0,0xaaaaaaaa00000000,0xab00ab00ab00ab00]))) (.branch 9 (.branch 4 (.leaf [0xbbaabbaabbaabbaa,0xc4c4c4c4c4c4c4c4,0xc8c8c8c8c8c8c8c8,0xcccc8888cccc8888]) (.leaf [0xccffccccccffcccc,0xddccddccddccddcc,0xe0e0e0e000000000,0xe0eee0eee0eee0ee,0xecececec00000000])) (.branch 5 (.leaf [0xececececa0a0a0a0,0xeecceecceecceecc,0xf0f00000f0f00000,0xf0fcf0fcf0fcf0fc,0xf2f2f2f2f2f2f2f2]) (.leaf [0xf5f5f5f500000000,0xfafafafa00000000,0xfcfcfcfcf0f0f0f0,0xfef0fef0fef0fef0,0xff00cc00ff00cc00]))))) (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xff00fc00ff00fc00,0xffff000011110000,0xffff1010fffff0f0,0xfffff4f4fffff4f4]) (.leaf [0xffffffaaffffffaa,0xffff0000,0xffcc0000ffcc,0x44cccc0044cccc,0xec00ec00ec00ec])) (.branch 4 (.leaf [0xfa00fa00fa00fa,0xff00a000ff00a0,0xe0e0e0e00000000,0xf0a3f2a0f0a3f2a]) (.leaf [0x1100110011001100,0x3333323233333232,0x4444444400000000,0x4444545444445454,0x4444f4f44444f4f4]))) (.branch 9 (.branch 4 (.leaf [0x50ff50ff00000000,0x5540554055405540,0x5555550055555500,0x7070707070707070]) (.leaf [0xaa00ae00aa00ae00,0xaa88aa88aa88aa88,0xaaaaaeaeaaaaaeae,0xaaaaeeeeaaaaeeee,0xaaeeaaeeaaeeaaee])) (.branch 5 (.leaf [0xaaffaaaaaaffaaaa,0xafaaafaaafaaafaa,0xbbbbaaaabbbbaaaa,0xcc88ffaacc88ffaa,0xcccc0000cccc0000]) (.leaf [0xccfcccfcccfcccfc,0xcfcfcfcf00000000,0xddddd0d0ddddd0d0,0xdddddcdcdddddcdc,0xecece0e0ecece0e0])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xeeaaeeaaeeaaeeaa,0xeeee0000eeee0000,0xeeeefefe0000f0f0,0xef00ef00ef00ef00]) (.leaf [0xf000fc00f000fc00,0xf0f0a0a0f0f0a0a0,0xf0f0fefef0f0fefe,0xf0fff0f0f0fff0f0,0xf1f1f1f100000000])) (.branch 4 (.leaf [0xfcfcf0f0fcfcf0f0,0xff00af00aa00aa00,0xff0cff0cff0cff0c,0xff30ff30ff30ff30]) (.leaf [0xff55ff00ff55ff00,0xffc0ffc0ffc0ffc0,0xfff0ff50fff0ff50,0xffff0a0affff0a0a,0xffff0e0000000000]))) (.branch 9 (.branch 4 (.leaf [0xffff0e0e00000000,0xffff0f00ffff0f00,0xffff3232ffff3232,0xffff444400000000]) (.leaf [0xffffa0a0ffffa0a0,0xffffaf0000000000,0xffffaf00ffffaf00,0xffffb0b0ffffb0b0,0xffffbabaffffbaba])) (.branch 5 (.leaf [0xffffe0e0ffffeeee,0xffffeaeaffffeaea,0xeeeeecec,0xffff0e00,0x444400004444]) (.leaf [0x545400005454,0xa0a0aaaaaaaa,0xe0eeeeeeeeee,0xeaeaeeeeeeee,0xef000000ef00]))))))) (.branch 148 (.branch 74 (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xf5f00000f5f0,0xfef00000fef0,0x32003200320032,0x33003000330030]) (.leaf [0x504050405040504,0xa000f000a000f00,0xe0e0e0e0a0a0a0a,0xf0f0e000f0f0e00,0xf0f0e0e0f0f0e0e])) (.branch 4 (.leaf [0x10f010f0f0f0f0f0,0x1110111011101110,0x2a2a2a2a2a2a2a2a,0x30303030f0f0f0f0]) (.leaf [0x3032303230323032,0x3033303030333030,0x3200320032003200,0x3333300033333000,0x4544454445444544]))) (.branch 9 (.branch 4 (.leaf [0x4545454500000000,0x50505050f0f0f0f0,0x5150515051505150,0x5450545054505450]) (.leaf [0x5454545400000000,0x5555545455555454,0x5f4c5f4c5f4c5f4c,0x7777707077777070,0xa2a2a2a2a2a2a2a2])) (.branch 5 (.leaf [0xaa22aa22aa22aa22,0xafa0afa0afa0afa0,0xafafafaf00000000,0xbafabafabafabafa,0xcc44cc44cc44cc44]) (.leaf [0xcceecceecceeccee,0xcfcfcccccfcfcccc,0xdcdcdcdc50505050,0xddddccccddddcccc,0xe0e0e0e0a0a0a0a0])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xee00ec00ee00ec00,0xeeee000000000000,0xeeee0e0e00000000,0xeeeeecec00000000]) (.leaf [0xf000f500f000f500,0xf0f01010f0f01010,0xf0f010f0f0f010f0,0xf0f03030f0f03030,0xf0f0e000f0f0e000])) (.branch 4 (.leaf [0xf0f0fef0f0f0fef0,0xf0f5c0c4f0f5c0c4,0xf0faf0faf0faf0fa,0xf555f444f555f444]) (.leaf [0xf5f5f5f5f0f0f0f0,0xfa00fa00fa00fa00,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xfcf0fcf0fcf0fcf0]))) (.branch 9 (.branch 4 (.leaf [0xfcfcccccfcfccccc,0xfcfcf8f8fcfcf8f8,0xff00ee00ff00ee00,0xff00ffccff00ffcc]) (.leaf [0xff00fff0ff00fff0,0xff22ff22ff22ff22,0xffa0ffa0ffa0ffa0,0xffaacc88ffaacc88,0xffaaffaaaaaaaaaa])) (.branch 5 (.leaf [0xffccff00ffccff00,0xffee0000ffee0000,0xffff10f0ffff10f0,0xffffcc00ffffcc00,0xffffe000ffffe000]) (.leaf [0xfffff000fffff000,0xcccccccc,0xeeeeeeeeee,0xa0a00000a0a,0x2e2e00002e2e]))))) (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0x505000005050,0x555000005550,0xaaa00000aaa0,0xaaee0000aaee]) (.leaf [0xaf000000af00,0xcece0000cece,0xdcdc0000dcdc,0xe0e00000e0e0,0xeaea0000eaea])) (.branch 4 (.leaf [0xeecceecceecc,0xefef00000000,0xf0f0f0f0f0f0,0xfc000000fc00]) (.leaf [0xfefe0000f0f0,0xc000c000c000c,0x30003000300030,0x33002000330020,0x33002200330022]))) (.branch 9 (.branch 4 (.leaf [0xaaffaa00aaffaa,0xbb00aa00bb00aa,0x303000003030000,0x303020203030202]) (.leaf [0xa0a0e0e0a0a0e0e,0xa0aaaaa0a0aaaaa,0xa0acece0a0acece,0xa2a0a2a0a2a0a2a,0xc0c0c0cecececec])) (.branch 5 (.leaf [0xccc0ccc0ccc0ccc,0xd0c0d0c0d0c0d0c,0xe0e0c0c0e0e0c0c,0xe0e0e0eaaaaaaaa,0xf003f000f003f00]) (.leaf [0xf005f000f005f00,0xf030f000f030f00,0xf0e0c0c0f0e0c0c,0xf0ff0f00f0ff0f0,0xf5f00000f5f0000])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xf5f0c4c0f5f0c4c,0xfaa0faa0aaa0aaa,0x10f010f050f050f0,0x11ff000011ff0000]) (.leaf [0x1fff1fff00000000,0x2222f2f22222f2f2,0x22aa22aa22aa22aa,0x2300230023002300,0x2323202023232020])) (.branch 4 (.leaf [0x2e2e2e2e2e2e2e2e,0x2f2f2f2f00000000,0x2f2f2f2f22222222,0x30f030f030f030f0]) (.leaf [0x32323232fafafafa,0x3322000033220000,0x3333302033333020,0x3a3a3a3a3a3a3a3a,0x44444444cccccccc]))) (.branch 9 (.branch 4 (.leaf [0x44444c4c44444c4c,0x44cc44cc44cc44cc,0x4500450045004500,0x5050545450505454]) (.leaf [0x5050dcdc5050dcdc,0x5050f0f05050f0f0,0x50f010f050f010f0,0x54545454fcfcfcfc,0x5555440055554400])) (.branch 5 (.leaf [0x55ff50f055ff50f0,0x5c5c5c5c5c5c5c5c,0x5e5e5e5e5e5e5e5e,0x5f005f000f000f00,0x5f5f5c5c5f5f5c5c]) (.leaf [0x5f5f5f5f00000000,0x7474747474747474,0x7575757530303030,0x7777777700000000,0x88888c8c88888c8c])))))) (.branch 74 (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0x8888f8f88888f8f8,0x88aa88aa88aa88aa,0x88cc88cc88cc88cc,0xa000ac00a000ac00]) (.leaf [0xa000ec00a000ec00,0xa0a0a0a0f0f0f0f0,0xa0a0aaaaa0a0aaaa,0xa0a0acaca0a0acac,0xa0a0ececa0a0ecec])) (.branch 4 (.leaf [0xa8a8a8a8a8a8a8a8,0xaa00aa22aa00aa22,0xaaa8aaa8aaa8aaa8,0xaaaa0000aaaa0000]) (.leaf [0xaaaa0a0aaaaa0a0a,0xaaaa2222aaaa2222,0xaaaaffaaaaaaffaa,0xaaaeaaaeaaaeaaae,0xaabaaabaaabaaaba]))) (.branch 9 (.branch 4 (.leaf [0xaaffaaeeaaffaaee,0xabababab00000000,0xac00ac00ac00ac00,0xacacacacacacacac]) (.leaf [0xae00ae00aa00aa00,0xaeaeaeaeaaaaaaaa,0xaf00af0000000000,0xaf0fae0caf0fae0c,0xb0b0b0b0f0f0f0f0])) (.branch 5 (.leaf [0xb0f0b0f0b0f0b0f0,0xbabababa30303030,0xbabababafafafafa,0xbbbb1010bbbb1010,0xbbffbbff00000000]) (.leaf [0xbbffbbffaaaaaaaa,0xc0c0d0d0c0c0d0d0,0xcacacacacacacaca,0xcc88cc88cc88cc88,0xcccc4444cccc4444])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xccccc8c8ccccc8c8,0xcccccececccccece,0xccccececeeeeeeee,0xccccffccccccffcc]) (.leaf [0xccccffeeccccffee,0xccdd0000ccdd0000,0xccddccccccddcccc,0xccffcceeccffccee,0xcd00cd00cd00cd00])) (.branch 4 (.leaf [0xcececece00000000,0xcececece0a0a0a0a,0xcfcf0000cfcf0000,0xcfcfcacacfcfcaca]) (.leaf [0xcfcfcececfcfcece,0xdcfcdcfcdcfcdcfc,0xdd00dd00dd00dd00,0xdddcdddcdddcdddc,0xe0e0e0e0ecececec]))) (.branch 9 (.branch 4 (.leaf [0xe2e2e2e2e2e2e2e2,0xeaaaeaaaeaaaeaaa,0xeaeaeaeaaaaaaaaa,0xecec0000ecececec]) (.leaf [0xee00ef00ee00ef00,0xeee0eee0eee0eee0,0xeeeeaaaaeeeeaaaa,0xeeeeeaeaeeeeeaea,0xeeffeeff00000000])) (.branch 5 (.leaf [0xef00ef000f000f00,0xefccefccefccefcc,0xefeeefeeefeeefee,0xf000f300f000f300,0xf000fe00f000f000]) (.leaf [0xf000fe00f000fe00,0xf000ff00f000ff00,0xf0e0c0c0f0e0c0c0,0xf0f00050f0f00050,0xf0f01010f0f0f0f0]))))) (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.leaf [0xf0f0e0e0f0f0e0e0,0xf0f0f000f0f0f000,0xf0f0f0f010101010,0xf0f0f0f0fefefefe]) (.leaf [0xf0f0fefef0f0f0f0,0xf0f0fffaf0f0fffa,0xf0f0fffff0f0f0f0,0xf0fff0a0f0fff0a0,0xf1fff1ff00000000])) (.branch 4 (.leaf [0xf1fff1fff0f0f0f0,0xf2f2f2f222222222,0xf3f3f0f0f3f3f0f0,0xf400f400f000f000]) (.leaf [0xf4f0f4f0f4f0f4f0,0xf4f4f4f4f0f0f0f0,0xf5f4f5f4f5f4f5f4,0xf5f5f0f0f5f5f0f0,0xf8f8f8f8f8f8f8f8]))) (.branch 9 (.branch 4 (.leaf [0xfaf0fef0faf0fef0,0xfafa3232fafa3232,0xfafaf0f0fafaf0f0,0xfafafafaf0f0f0f0]) (.leaf [0xfc00fc0000000000,0xfc0cfc0cfc0cfc0c,0xfc30fc30fc30fc30,0xfcfca8a8fcfca8a8,0xfeaafeaafaaafaaa])) (.branch 5 (.leaf [0xfeaafeaafeaafeaa,0xfef0fef000000000,0xfef0fef0f0f0f0f0,0xfef0fef0faf0faf0,0xff000000ff000000]) (.leaf [0xff000f00ff000f00,0xff00aa00ff00aa00,0xff00af00ff00af00,0xff00f400ff00f400,0xff00fe00ff00fe00])))) (.branch 18 (.branch 9 (.branch 4 (.leaf [0xff00ff00aa00aa00,0xff00ff00ba00ba00,0xff00ff00f000f000,0xff0aff0aff0aff0a]) (.leaf [0xff0eff0eff0eff0e,0xff32ff32ff32ff32,0xff33aa22ff33aa22,0xff88ff88ff88ff88,0xffaa0f0affaa0f0a])) (.branch 4 (.leaf [0xffccaa88ffccaa88,0xffccff88ffccff88,0xffeecfceffeecfce,0xfff0f0f0fff0f0f0]) (.leaf [0xfff0ff00fff0ff00,0xfffcffdcfffcffdc,0xffff0000ffffeeee,0xffff00ccffff00cc,0xffff0e0011110000]))) (.branch 9 (.branch 4 (.leaf [0xffff3300ffff3300,0xffff440000000000,0xffff4400ffff4400,0xffff7070ffff7070]) (.leaf [0xffffaaaabbbbaaaa,0xffffae00ffffae00,0xffffcccc00000000,0xffffd0d0ffffd0d0,0xffffe2e2ffffe2e2])) (.branch 5 (.leaf [0xffffeeeeffff0000,0xfffff0a0fffff0a0,0xfffff400fffff400,0xfffffefefffffefe,0xffffff0000000000]) (.leaf [0xffffffff0000f0f0,0xffffffff30303030,0xffffffffaaaaaaaa,0xffffffffbabababa,0xfffffffff0f0f0f0]))))))))
theorem zM {R T R' E' G d k vs m fl ss} (b : baseOK G R' E' = true) (lo : LowN true R' G k)
    (h : mapSliceChk R T R' G d vs m fl = true) (hs : GoodSlices R T ss) : GoodSlices R T ((d,k,vs,fl) :: ss) :=
  zCons (mkMap b lo h) hs
def Hw : Code := (J (J (J (V 607) (J (J (V 594) (J (J (J (J (V 36) (V 48)) (V 9)) (J (V 24) (J (V 26) (V 46)))) (J (V 14) (J (V 22) (J (J (V 31) (V 15)) (V 20)))))) (V 0))) (J (V 1) (V 3))) (J (J (J (V 4) (J (V 6) (J (V 595) (J (J (J (J (V 53) (V 56)) (J (V 60) (V 65))) (J (V 38) (J (V 82) (V 30)))) (V 11))))) (V 2)) (J (J (J (V 593) (V 592)) (J (J (V 7) (J (V 12) (J (J (J (V 61) (V 29)) (J (V 40) (V 50))) (J (V 21) (J (V 77) (V 49)))))) (J (J (V 10) (J (V 19) (J (V 39) (J (V 55) (V 73))))) (J (J (V 18) (J (V 35) (J (V 41) (V 58)))) (V 596))))) (J (V 5) (J (V 591) (J (J (V 8) (J (J (J (V 69) (V 17)) (J (V 32) (V 62))) (J (V 28) (J (V 63) (V 27))))) (J (J (J (V 16) (V 33)) (J (J (V 42) (V 43)) (J (V 25) (V 59)))) (J (V 597) (V 13)))))))))
def n0T := 0x8e8e8e8e8e8e8e8e
def n0R : List Nat := [0,1,2]
def n0E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n0B : Bp n0T n0R n0E := by decide +kernel
def n0Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n0Z_ok : GoodSlices n0R n0T n0Z :=
  zNil
def n0C := (BC [])
def n0X := cutIndex n0Z n0C
def n0t : Tabs := (n0C.flatten.map (mkCut true n0Z),[],[],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem n0tp : TabsP true n0R n0T n0t :=
  mkTabsP (cutsGood n0Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n0cfg : Cf n0R n0T n0E n0t 0 4 4 n0X := mkDagCfgOf n0B n0tp (cutIndex_flat _ _) (by decide +kernel)
def n0d3 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n0L : Lo n0R n0T 4 := by
  have f3 := S n0cfg (nx := B []) (nl := 0) (Z n0T 2) rfl rfl
  have q3 : L n0T 3 n0d3 := (f3 n0d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n0B q3 (by decide +kernel)
def n1T := 0x6666666666666666
def n1R : List Nat := [0,1]
def n1E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n1B : Bp n1T n1R n1E := by decide +kernel
def n1Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n1Z_ok : GoodSlices n1R n1T n1Z :=
  zNil
def n1C := (BC [])
def n1X := cutIndex n1Z n1C
def n1t : Tabs := (n1C.flatten.map (mkCut true n1Z),[],[],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem n1tp : TabsP true n1R n1T n1t :=
  mkTabsP (cutsGood n1Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n1cfg : Cf n1R n1T n1E n1t 0 2 2 n1X := mkDagCfgOf n1B n1tp (cutIndex_flat _ _) (by decide +kernel)
def n1d2 := F Wd 591 (Y Hw 607 1024 [0x11c])
set_option maxHeartbeats 0 in
theorem n1L : Lo n1R n1T 3 := by
  have f2 := S n1cfg (nx := B []) (nl := 0) (Z n1T 1) rfl rfl
  have q2 : L n1T 2 n1d2 := (f2 n1d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n1B q2 (by decide +kernel)
def n2T := 0x606060606060606
def n2R : List Nat := [0,1,2]
def n2E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
theorem n2B : Bp n2T n2R n2E := by decide +kernel
def n2z0 : List SliceD := [(0xf,3,[0,1],false)]
def n2Z : List SliceD := n2z0
set_option maxHeartbeats 0 in
theorem n2Z_ok : GoodSlices n2R n2T n2Z :=
  (show GoodSlices n2R n2T n2z0 from zM (m := 0x42) n1B n1L (by decide +kernel) (zNil))
def n2C := (BC (C 1 2 512 [0x0]))
def n2X := cutIndex n2Z n2C
def n2t : Tabs := (n2C.flatten.map (mkCut true n2Z),[],[],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem n2tp : TabsP true n2R n2T n2t :=
  mkTabsP (cutsGood n2Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n2cfg : Cf n2R n2T n2E n2t 1 2 6 n2X := mkDagCfgOf n2B n2tp (cutIndex_flat _ _) (by decide +kernel)
def n2d3 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n2L : Lo n2R n2T 4 := by
  have f3 := S n2cfg (nx := B []) (nl := 0) (Z n2T 2) rfl rfl
  have q3 : L n2T 3 n2d3 := (f3 n2d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n2B q3 (by decide +kernel)
def n3T := 0x1a1a1a1a1a1a1a1a
def n3R : List Nat := [0,1,2]
def n3E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n3B : Bp n3T n3R n3E := by decide +kernel
def n3z0 : List SliceD := [(0x33,3,[0,2],false)]
def n3Z : List SliceD := n3z0
set_option maxHeartbeats 0 in
theorem n3Z_ok : GoodSlices n3R n3T n3Z :=
  (show GoodSlices n3R n3T n3z0 from zM (m := 0x402) n1B n1L (by decide +kernel) (zNil))
def n3C := (BC (C 1 2 512 [0x0]))
def n3X := cutIndex n3Z n3C
def n3t : Tabs := (n3C.flatten.map (mkCut true n3Z),[],[],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem n3tp : TabsP true n3R n3T n3t :=
  mkTabsP (cutsGood n3Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n3cfg : Cf n3R n3T n3E n3t 1 3 5 n3X := mkDagCfgOf n3B n3tp (cutIndex_flat _ _) (by decide +kernel)
def n3d3 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n3L : Lo n3R n3T 4 := by
  have f3 := S n3cfg (nx := B []) (nl := 0) (Z n3T 2) rfl rfl
  have q3 : L n3T 3 n3d3 := (f3 n3d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n3B q3 (by decide +kernel)
def n4T := 0x2e2e2e2e2e2e2e2e
def n4R : List Nat := [0,1,2]
def n4E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n4B : Bp n4T n4R n4E := by decide +kernel
def n4Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n4Z_ok : GoodSlices n4R n4T n4Z :=
  zNil
def n4C := (BC [])
def n4X := cutIndex n4Z n4C
def n4t : Tabs := (n4C.flatten.map (mkCut true n4Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem n4tp : TabsP true n4R n4T n4t :=
  mkTabsP (cutsGood n4Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n4cfg : Cf n4R n4T n4E n4t 0 4 4 n4X := mkDagCfgOf n4B n4tp (cutIndex_flat _ _) (by decide +kernel)
def n4d2 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n4L : Lo n4R n4T 3 := by
  have f2 := S n4cfg (nx := B []) (nl := 0) (Z n4T 1) rfl rfl
  have q2 : L n4T 2 n4d2 := (f2 n4d2 (U 2 512 []) (by decide +kernel))
  exact lowSearch n4B q2 (by decide +kernel)
def n5T := 0x26e026e026e026e
def n5R : List Nat := [0,1,2,3]
def n5E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
theorem n5B : Bp n5T n5R n5E := by decide +kernel
def n5z0 : List SliceD := [(0xaaaa,4,[1,2,3],false),(0xaa55,4,[1,2,3],false),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0xf0f,3,[0,1,3],false),(0xa05,3,[1,3],false),(0xa5,3,[1,2],false),(0xf0,3,[0,1],false)]
def n5Z : List SliceD := n5z0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5Z_ok : GoodSlices n5R n5T n5Z :=
  (show GoodSlices n5R n5T n5z0 from zM (m := 0x6531) n0B n0L (by decide +kernel) (zM (m := 0x6426) n3B n3L (by decide +kernel) (zM (m := 0x6142) n2B n2L (by decide +kernel) (zM (m := 0x563) n3B n3L (by decide +kernel) (zM (m := 0x6042) n4B n4L (by decide +kernel) (zM (m := 0x4024) n1B n1L (by decide +kernel) (zM (m := 0x424) n1B n1L (by decide +kernel) (zM (m := 0x142) n1B n1L (by decide +kernel) (zNil)))))))))
def n5C := (BC (C 8 33554432 20 [0xe0000060000028000010000006000002000000800000000000]))
def n5X := cutIndex n5Z n5C
def n5t : Tabs := (n5C.flatten.map (mkCut true n5Z),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5tp : TabsP true n5R n5T n5t :=
  mkTabsP (cutsGood n5Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5cfg : Cf n5R n5T n5E n5t 8 6 10 n5X := mkDagCfgOf n5B n5tp (cutIndex_flat _ _) (by decide +kernel)
def n5h : Code := (J (J (V 2) (J (V 3) (V 4))) (J (V 0) (V 35)))
def n5d2 := F Wd 591 (Y Hw 607 1024 [0x393f1d47bafa8728])
def n5x2 := (B n5d2)
def n5d3 := F Wd 591 (Y Hw 607 1024 [0x70e27e1e7787972eb9e43ceb204751f8718a0f43931c759ca1e4881c9e75f536b7aea6d6250])
def n5x3 := (B n5d3)
def n5d4 := F Wd 591 (Y Hw 607 1024 [0x179db2b20c4cb91c75bf21c3143cef2c1a03f21c9e1c759021f90e2641e77964f132175cf211a0751e768727871d73cb06813cb3a9b5bf21ea4d0e6d6250,0x31886563190ced9c4881e4b91e4a3819e42a30c7e4387a07e438a10])
def n5x4 := (B n5d4)
def n5d5 := F Wd 591 (Y Hw 607 1024 [0x4ef219e4314c7e26438eb7e4383407e438dfbf21cea3f0e376fc8736b7e438250])
def n5x5 := (B n5d5)
def n5d6 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5L : Lo n5R n5T 7 := by
  have f2 := S n5cfg (nx := B []) (nl := 0) (Z n5T 1) rfl rfl
  have q2 : L n5T 2 n5d2 := (f2 n5d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n5d2.length := by decide +kernel
  have f3 := S n5cfg (nx := n5x2) q2 e2 rfl
  have q3 : L n5T 3 n5d3 := (f3 n5d3 (U 64 85 [0x249208]) (by decide +kernel))
  have e3 : 11 = n5d3.length := by decide +kernel
  have f4 := S n5cfg (nx := n5x3) q3 e3 rfl
  have q4 : L n5T 4 n5d4 := (f4 n5d4 (Y n5h 35 64 [0x4c56158fec6f8cd39c230ba3a5ec365e36287b27e8763947513a39da1a81f8256938baa464e4686c8d]) (by decide +kernel))
  have e4 : 27 = n5d4.length := by decide +kernel
  have f5 := S n5cfg (nx := n5x4) q4 e4 rfl
  have q5 : L n5T 5 n5d5 := (f5 n5d5 (Y n5h 35 64 [0xaa778031961f4605b5c568e4eaa19faa9da07875832a76363636368daaaa8000223e923743e3e4686cccacbd1be0c935a8391a550d8daa4eae0ce60eee0ea,0x26e81f30ff079246e90f8fa0eb78db3a3ab9b00b0fa30194b70d99b38daaa86aa3798f27e5fc898d8320a9fab0fa553cf790bd5d53b540f16b06]) (by decide +kernel))
  have e5 : 10 = n5d5.length := by decide +kernel
  have f6 := S n5cfg (nx := n5x5) q5 e5 rfl
  have q6 : L n5T 6 n5d6 := (f6 n5d6 (Y n5h 35 64 [0x41f12274746608691a92b13f3b4bd37]) (by decide +kernel))
  exact lowSearch n5B q6 (by decide +kernel)
def n6T := 0x1616161616161616
def n6R : List Nat := [0,1,2]
def n6E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n6B : Bp n6T n6R n6E := by decide +kernel
def n6z0 : List SliceD := [(0x55,3,[1,2],false),(0x33,3,[0,2],false),(0xf,3,[0,1],false)]
def n6Z : List SliceD := n6z0
set_option maxHeartbeats 0 in
theorem n6Z_ok : GoodSlices n6R n6T n6Z :=
  (show GoodSlices n6R n6T n6z0 from zM (m := 0x420) n1B n1L (by decide +kernel) (zM (m := 0x402) n1B n1L (by decide +kernel) (zM (m := 0x42) n1B n1L (by decide +kernel) (zNil))))
def n6C := (BC (C 3 16777216 21 [0x800000400000000000]))
def n6X := cutIndex n6Z n6C
def n6t : Tabs := (n6C.flatten.map (mkCut true n6Z),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxHeartbeats 0 in
theorem n6tp : TabsP true n6R n6T n6t :=
  mkTabsP (cutsGood n6Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n6cfg : Cf n6R n6T n6E n6t 3 3 5 n6X := mkDagCfgOf n6B n6tp (cutIndex_flat _ _) (by decide +kernel)
def n6h : Code := (J (V 10) (J (V 1) (V 0)))
def n6d2 := F Wd 591 (Y Hw 607 1024 [0xb4f29])
def n6x2 := (B n6d2)
def n6d3 := F Wd 591 (Y Hw 607 1024 [0x1f2922f6893369e463a0438f438d47a1c0e5e8725f])
def n6x3 := (B n6d3)
def n6d4 := F Wd 591 (Y Hw 607 1024 [0xb427943491c])
def n6x4 := (B n6d4)
def n6d5 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n6L : Lo n6R n6T 6 := by
  have f2 := S n6cfg (nx := B []) (nl := 0) (Z n6T 1) rfl rfl
  have q2 : L n6T 2 n6d2 := (f2 n6d2 (U 16 128 [0x1]) (by decide +kernel))
  have e2 : 1 = n6d2.length := by decide +kernel
  have f3 := S n6cfg (nx := n6x2) q2 e2 rfl
  have q3 : L n6T 3 n6d3 := (f3 n6d3 (U 16 128 [0x121302030103]) (by decide +kernel))
  have e3 : 7 = n6d3.length := by decide +kernel
  have f4 := S n6cfg (nx := n6x3) q3 e3 rfl
  have q4 : L n6T 4 n6d4 := (f4 n6d4 (Y n6h 10 16 [0x54891555b323987a162471327ff22198461fc9dff]) (by decide +kernel))
  have e4 : 3 = n6d4.length := by decide +kernel
  have f5 := S n6cfg (nx := n6x4) q4 e4 rfl
  have q5 : L n6T 5 n6d5 := (f5 n6d5 (U 16 128 [0x215120401030]) (by decide +kernel))
  exact lowSearch n6B q5 (by decide +kernel)
def n7T := 0x1818181818181818
def n7R : List Nat := [0,1,2]
def n7E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
theorem n7B : Bp n7T n7R n7E := by decide +kernel
def n7Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n7Z_ok : GoodSlices n7R n7T n7Z :=
  zNil
def n7C := (BC [])
def n7X := cutIndex n7Z n7C
def n7t : Tabs := (n7C.flatten.map (mkCut true n7Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxHeartbeats 0 in
theorem n7tp : TabsP true n7R n7T n7t :=
  mkTabsP (cutsGood n7Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n7cfg : Cf n7R n7T n7E n7t 0 2 6 n7X := mkDagCfgOf n7B n7tp (cutIndex_flat _ _) (by decide +kernel)
def n7d2 := F Wd 591 (Y Hw 607 1024 [0xa1e00bd2e66df19ae0647819a3304c43618f42e207a48d01e85a8f584087ac0e5e85320fc6ffdf78fd1bb])
def n7x2 := (B n7d2)
def n7d3 := F Wd 591 (Y Hw 607 1024 [0x5a13ca1a48cd0c531e871d6f4383407a1cfa3d0e4a3d0e37ef439d47a1cf7de871bb])
def n7x3 := (B n7d3)
def n7d4 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n7L : Lo n7R n7T 5 := by
  have f2 := S n7cfg (nx := B []) (nl := 0) (Z n7T 1) rfl rfl
  have q2 : L n7T 2 n7d2 := (f2 n7d2 (U 2 512 []) (by decide +kernel))
  have e2 : 15 = n7d2.length := by decide +kernel
  have f3 := S n7cfg (nx := n7x2) q2 e2 rfl
  have q3 : L n7T 3 n7d3 := (f3 n7d3 (U 16 128 [0x573962e4d608c1ab10]) (by decide +kernel))
  have e3 : 12 = n7d3.length := by decide +kernel
  have f4 := S n7cfg (nx := n7x3) q3 e3 rfl
  have q4 : L n7T 4 n7d4 := (f4 n7d4 (U 16 128 [0x31b850a74296]) (by decide +kernel))
  exact lowSearch n7B q4 (by decide +kernel)
def n8T := 0x1e1e1e1e1e1e1e1e
def n8R : List Nat := [0,1,2]
def n8E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n8B : Bp n8T n8R n8E := by decide +kernel
def n8z0 : List SliceD := [(0x55,3,[1,2],false)]
def n8Z : List SliceD := n8z0
set_option maxHeartbeats 0 in
theorem n8Z_ok : GoodSlices n8R n8T n8Z :=
  (show GoodSlices n8R n8T n8z0 from zM (m := 0x420) n1B n1L (by decide +kernel) (zNil))
def n8C := (BC (C 1 2 512 [0x0]))
def n8X := cutIndex n8Z n8C
def n8t : Tabs := (n8C.flatten.map (mkCut true n8Z),[],[],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem n8tp : TabsP true n8R n8T n8t :=
  mkTabsP (cutsGood n8Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n8cfg : Cf n8R n8T n8E n8t 1 4 4 n8X := mkDagCfgOf n8B n8tp (cutIndex_flat _ _) (by decide +kernel)
def n8d3 := F Wd 591 (Y Hw 607 1024 [0xa1c])
set_option maxHeartbeats 0 in
theorem n8L : Lo n8R n8T 4 := by
  have f3 := S n8cfg (nx := B []) (nl := 0) (Z n8T 2) rfl rfl
  have q3 : L n8T 3 n8d3 := (f3 n8d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n8B q3 (by decide +kernel)
def n9T := 0x1bc01bc01bc01bc
def n9R : List Nat := [0,1,2,3]
def n9E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,0,8)]
theorem n9B : Bp n9T n9R n9E := by decide +kernel
def n9z0 : List SliceD := [(0x5555,6,[1,2,3],false),(0xc3c3,5,[0,2,3],false),(0x3333,4,[2,0,3],false),(0xf0f,4,[1,0,3],false),(0xff,4,[1,0,2],true),(0x1111,3,[2,3],false),(0x2121,3,[2,3],false),(0x1122,3,[2,3],false)]
def n9z1 : List SliceD := [(0x505,3,[1,3],false),(0x909,3,[1,3],false),(0x50a,3,[1,3],false),(0x55,3,[1,2],false),(0x66,3,[1,2],false),(0x5a,3,[1,2],false),(0x3c0,3,[0,3],false)]
def n9Z : List SliceD := (n9z0 ++ n9z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9Z_ok : GoodSlices n9R n9T n9Z :=
  (zAppend (show GoodSlices n9R n9T n9z0 from zM (m := 0x6420) n6B n6L (by decide +kernel) (zM (m := 0x6442) n7B n7L (by decide +kernel) (zM (m := 0x6204) n3B n3L (by decide +kernel) (zM (m := 0x6024) n3B n3L (by decide +kernel) (zM (m := 0x634) n3B n3L (by decide +kernel) (zM (m := 0x4200) n1B n1L (by decide +kernel) (zM (m := 0x4202) n1B n1L (by decide +kernel) (zM (m := 0x4205) n1B n1L (by decide +kernel) (zNil))))))))) (show GoodSlices n9R n9T n9z1 from zM (m := 0x4020) n1B n1L (by decide +kernel) (zM (m := 0x4022) n1B n1L (by decide +kernel) (zM (m := 0x4025) n1B n1L (by decide +kernel) (zM (m := 0x420) n1B n1L (by decide +kernel) (zM (m := 0x423) n1B n1L (by decide +kernel) (zM (m := 0x425) n1B n1L (by decide +kernel) (zM (m := 0x4552) n1B n1L (by decide +kernel) (zNil)))))))))
def n9C := (IC 16 (BC (C 16 67108864 19 [0x140011f800000d000003000000b00000280000090000020000007000001800000500000100000030000008000001000000000000])) (BC (C 5 67108864 19 [0x10004504001042045210810484100021])))
def n9X := cutIndex n9Z n9C
def n9t : Tabs := (n9C.flatten.map (mkCut true n9Z),[],[[]],[2,3,4,5,7,8],[0,1,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9tp : TabsP true n9R n9T n9t :=
  mkTabsP (cutsGood n9Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9cfg : Cf n9R n9T n9E n9t 21 6 10 n9X := mkDagCfgOf n9B n9tp (cutIndex_flat _ _) (by decide +kernel)
def n9h : Code := (J (J (V 123) (V 2)) (J (J (V 4) (J (J (V 14) (J (V 16) (V 7))) (V 5))) (J (V 3) (J (J (J (V 19) (V 20)) (J (V 11) (J (V 10) (V 103)))) (J (V 0) (V 8))))))
def n9d3 := F Wd 591 (Y Hw 607 1024 [0x651f9a0960500fcd04b09887e682b01183f341582561e6d2666fc8cd091c26d08844b136886845613c918bb7f49ef234edca4d60a026382309c530b90168,0x1cd0f00feff27e8feff79])
def n9x3 := (B n9d3)
def n9d4_0 := F Wd 591 (Y Hw 607 1024 [0x49bc93bf656d93b64db3908f348a64d0e3b73c39f49e592934399ccd0e77334385c80b43cef341e3580e4f0e08c04f0f5bcd0791fa327960a0279a609e36b,0x39cbf08961bf7e422584c43cef341e491f7ecade26684c8727909e827908ac27964a08c1e868439dcbf21587befc845609587e6914c2e43ceda21e491adb4,0x39a13428108ac1e88067213c03f1313810a761fdfe1cfa3f21e44d814e03fbfcb251eb79a0fbf64ef133443de4990e4f213184f2112c4f0e7d0500f43821c,0xe688793e0044b0f3b673453efd95bc4])
def n9d4_1 := F Wd 591 (Y Hw 607 1024 [0x56d0d04eff21f7f8910335bcd07dfe45389f7f9a0f34d7e298feff217183fbfc84c60feff213d03fbf656d93b671334433c8708e0f5b67341f7ec9de42258,0x17ade19de421479de535bc84580f3bc85cc0f5bc85cb0f4406693cd21d0a6779a12227dfe499e6889b133bc8fd13cd21c03eff791e684e01ade3580ced0e04,0x74401a21])
def n9d4 := (n9d4_0 ++ n9d4_1)
def n9x4 := (I 64 (B n9d4_0) (B n9d4_1))
def n9d5 := F Wd 591 (Y Hw 607 1024 [0x13bf790e08c1f9a21cee5f963181e7790d6f21c9e439dcfbefcd10e1721f99cd10e05a1f9a10ef21c13c3f34435bc872790e09e36b79de438c007ade438bf8,0x1cd35f26270131ac10cef22440f226c0f23f40cd6f2129c4f348a63d6d9c844b0f3b67211583d6fde4382807e68873397e1c6883d6f10ef21c9e4399cb7ef,0x72b614f24080bf210a3f211603cef341e57029ade683cae81f7ecf7eb6cf7fed6ced944032870650d189dffb5bf6779a132ba0995c04])
def n9x5 := (B n9d5)
def n9d6 := F Wd 591 (Y Hw 607 1024 [0xadb277899a21e4a833c845b13c86298fc873397e438dfbf21cee5f90e7befc8704f0fc8736b])
def n9x6 := (B n9d6)
def n9d7 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9L : Lo n9R n9T 8 := by
  have f3 := S n9cfg (nx := B []) (nl := 0) (Z n9T 2) rfl rfl
  have q3 : L n9T 3 n9d3 := (f3 n9d3 (U 128 73 [0x70e0a14000]) (by decide +kernel))
  have e3 : 21 = n9d3.length := by decide +kernel
  have f4 := S n9cfg (nx := n9x3) q3 e3 rfl
  have q4 : L n9T 4 n9d4 := (A (f4 n9d4_0 (Y n9h 123 128 [0x12b77bd38988b945ca7a63ef247fff4a241bcb1458a486bc89bba8c2a14e888361f108642c17101170f1160e121110f2a14091a0c06836180c8542b6f5ac6,0x4f05ffd748373a15b977518dce1f2ff4e05dd2bf7549fddd5ca5d5ef502e5]) (by decide +kernel)) (f4 n9d4_1 (Y n9h 123 128 [0x57fd177757d1df3be80804295485ddddd848dfef50537737830f4e56b5ad6af1e6ba3c1e6ba5809a18d756e807be778e802eaba6353e1752ffe94d4f1a5dd,0x861b2ffff]) (by decide +kernel)))
  have e4 : 102 = n9d4.length := by decide +kernel
  have f5 := S n9cfg (nx := n9x4) q4 e4 rfl
  have q5 : L n9T 5 n9d5 := (f5 n9d5 (Y n9h 123 128 [0x14419b892a1b1bfffff243da39d37f3233637fcfbd6e092a182b7774897227556962306baeef3d412548b8cd0e4643c6dffdf49b81fa83cb5defa0d44fd0,0x5b6c925b6eaaaaaa9b5c17774b1889577361e5ae9bbc740489fb0e295e7c686664702b0efacde1d130784a2112080501f151dd38e9cdcfd460f3827148ac,0x6a8926a9b6ea9b6dba7417fff9596486df93ec78dbe97dd9d21107f04ca5d9a302df8c78d87031190cc646a0f1a0c06e3a7ddb1133c68dde742e3de245bc,0x3ac46f406ebaebe974b4878e3ae3aede78bafa3eb75c6d1271a3e8e3b75a4d1b8eb8e38f219107a3e22cb1081e411e1009ba26ef0c78c3579e0ccf76f5844,0x5b6dffeffbfffb21947e33aeac1118cc455cca0256eeeeeeed5b5ffaebaff2fde9ad6352d81f3cebcebfe7fafad517747f5ae543f3fe79e75e79f5725335d,0xfc9518571678857d13712492fcbbc5d64a248bbd77aef5d768ceecd1a8aaaad7ebf76d798667122dfe4ba7333bc497784c7230bbd77aef5d7919de74cb9b8,0x1ef3b348dfdff7bfd331f76bcd055556bf5f694e15a104c65a153779305c126ea0a97dda50b41d53854b64926a35555afd7eeee9a2cce6492db6dfdff7ffff,0x14e231b0cc863f2d978b23f57e11f20d845381261a90cc85d27ac601a51b198845c07a05f1dde6a38445aa0f3c9e9b6dbaaaae63a5930d7ebf5fbadb9cdbf2,0xeed5516cb2ac257037c466c2d512904422110884422110925b65b6db249fffff6db6cd18a9096215948c056eb960241209048241209049351aaa249ddddaa,0x12496d96db6c927ffffdb6c9249277776a355554dbf23630df06b6db7ffffedb7bffe8d3fd8fd5dcaaaadddddd]) (by decide +kernel))
  have e5 : 56 = n9d5.length := by decide +kernel
  have f6 := S n9cfg (nx := n9x5) q5 e5 rfl
  have q6 : L n9T 6 n9d6 := (f6 n9d6 (Y n9h 123 128 [0x1aaadddd7baeada353e2a56aa7beaa49b545b6db25c3416d9b1b3ff96dfdbfffff9db6dcdb6639bdb7f6d92e1809aaaa8c94774eeeed5b43d3a9b1554fab6a,0xb70b2392f24ae496da81b4c49c9d375fdfeb6feddbb16dbf1b752adbdedb728fb6d96c96c9259f118c925ffed7faff6dce4c496818bc92b924f8d00ea4253,0x16db6dedee60fedbfffff249aa35546948eaa28e8aaa89277776aa9f3e965b536dd555311d1aa0153aab7775b6eaa9f6d4492689a4c4a889257d5f6ddaa649,0x8e471c71c7871c789e0e870883d0b81186c718783a95064a40ec9b6dd311d2aaaaaaaabd55557aaab55555ab2aaab36d96cb6db2496db6d10e71c6e473249,0x3152210c9904c1042a06808c3c1af1813cef9e79df3be733ce6773cf3b9e79e7a9209465888421b509a2084924d1a4e212903b25a2e071de38e3bc778e47,0x2db2492d96d58b0]) (by decide +kernel))
  have e6 : 12 = n9d6.length := by decide +kernel
  have f7 := S n9cfg (nx := n9x6) q6 e6 rfl
  have q7 : L n9T 7 n9d7 := (f7 n9d7 (U 128 73 [0x305901d3454f9c325cf1b000000000000000000000]) (by decide +kernel))
  exact lowSearch n9B q7 (by decide +kernel)
def n10T := 0x36e036e036e036e
def n10R : List Nat := [0,1,2,3]
def n10E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,0,8)]
theorem n10B : Bp n10T n10R n10E := by decide +kernel
def n10z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0xf0f,4,[1,0,3],true),(0xf0f0,4,[0,1,3],false),(0xff,4,[0,2,1],true),(0x3333,3,[0,3,2],false),(0x505,3,[1,3],false),(0xc3,3,[0,2],false)]
def n10z1 : List SliceD := [(0xf0,3,[0,1],false)]
def n10Z : List SliceD := (n10z0 ++ n10z1)
set_option maxHeartbeats 0 in
theorem n10Z_ok : GoodSlices n10R n10T n10Z :=
  (zAppend (show GoodSlices n10R n10T n10z0 from zM (m := 0x6420) n3B n3L (by decide +kernel) (zM (m := 0x6531) n0B n0L (by decide +kernel) (zM (m := 0x7024) n3B n3L (by decide +kernel) (zM (m := 0x6142) n2B n2L (by decide +kernel) (zM (m := 0x563) n3B n3L (by decide +kernel) (zM (m := 0x4602) n4B n4L (by decide +kernel) (zM (m := 0x4020) n1B n1L (by decide +kernel) (zM (m := 0x442) n1B n1L (by decide +kernel) (zNil))))))))) (show GoodSlices n10R n10T n10z1 from zM (m := 0x142) n1B n1L (by decide +kernel) (zNil)))
def n10C := (BC (C 9 67108864 19 [0x20000007000001800000500000100000030000008000001000000000000]))
def n10X := cutIndex n10Z n10C
def n10t : Tabs := (n10C.flatten.map (mkCut true n10Z),[],[[]],[1,2,3,5,6,8,9],[0,4,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n10tp : TabsP true n10R n10T n10t :=
  mkTabsP (cutsGood n10Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n10cfg : Cf n10R n10T n10E n10t 9 7 9 n10X := mkDagCfgOf n10B n10tp (cutIndex_flat _ _) (by decide +kernel)
def n10h : Code := (J (V 4) (J (J (V 0) (V 1)) (V 13)))
def n10d4 := F Wd 591 (Y Hw 607 1024 [0x13bc4881c])
def n10x4 := (B n10d4)
def n10d5 := F Wd 591 (Y Hw 607 1024 [0x26f2179de438fc8736b7e42250])
def n10x5 := (B n10d5)
def n10d6 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n10L : Lo n10R n10T 7 := by
  have f4 := S n10cfg (nx := B []) (nl := 0) (Z n10T 3) rfl rfl
  have q4 : L n10T 4 n10d4 := (f4 n10d4 (U 16 128 [0x3]) (by decide +kernel))
  have e4 : 1 = n10d4.length := by decide +kernel
  have f5 := S n10cfg (nx := n10x4) q4 e4 rfl
  have q5 : L n10T 5 n10d5 := (f5 n10d5 (Y n10h 13 16 [0x125b6da16da0dbf1b6b8f7cf2cf2e72c2e3f1d3482e5e30b9679e586d200db6db62249249]) (by decide +kernel))
  have e5 : 4 = n10d5.length := by decide +kernel
  have f6 := S n10cfg (nx := n10x5) q5 e5 rfl
  have q6 : L n10T 6 n10d6 := (f6 n10d6 (U 16 128 [0x42344ab42332490c1410101010]) (by decide +kernel))
  exact lowSearch n10B q6 (by decide +kernel)
def n11T := 0x3da03da03da03da
def n11R : List Nat := [0,1,2,3]
def n11E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
theorem n11B : Bp n11T n11R n11E := by decide +kernel
def n11z0 : List SliceD := [(0xa5a5,5,[1,2,3],false),(0x5555,4,[2,1,3],false),(0xc3c3,4,[2,0,3],true),(0xff0,4,[1,0,3],true),(0xff,4,[0,1,2],true),(0xaaaa,3,[2,1,3],false),(0x1111,3,[2,3],false),(0x33,3,[0,2],false)]
def n11Z : List SliceD := n11z0
set_option maxHeartbeats 0 in
theorem n11Z_ok : GoodSlices n11R n11T n11Z :=
  (show GoodSlices n11R n11T n11z0 from zM (m := 0x6424) n7B n7L (by decide +kernel) (zM (m := 0x6240) n3B n3L (by decide +kernel) (zM (m := 0x7224) n3B n3L (by decide +kernel) (zM (m := 0x7625) n3B n3L (by decide +kernel) (zM (m := 0x643) n3B n3L (by decide +kernel) (zM (m := 0x6341) n4B n4L (by decide +kernel) (zM (m := 0x4200) n1B n1L (by decide +kernel) (zM (m := 0x402) n1B n1L (by decide +kernel) (zNil)))))))))
def n11C := (BC (C 8 33554432 20 [0xe0000060000028000010000006000002000000800000000000]))
def n11X := cutIndex n11Z n11C
def n11t : Tabs := (n11C.flatten.map (mkCut true n11Z),[],[[]],[1,3,4,6,7,8,9],[0,2,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n11tp : TabsP true n11R n11T n11t :=
  mkTabsP (cutsGood n11Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n11cfg : Cf n11R n11T n11E n11t 8 7 9 n11X := mkDagCfgOf n11B n11tp (cutIndex_flat _ _) (by decide +kernel)
def n11h : Code := (J (J (J (V 5) (V 16)) (V 4)) (J (J (V 7) (V 1)) (V 6)))
def n11d3 := F Wd 591 (Y Hw 607 1024 [0x26d6308470fc8470198])
def n11x3 := (B n11d3)
def n11d4 := F Wd 591 (Y Hw 607 1024 [0x9bcbbb17e5828079bca79608e1e6f219e4381987e438730])
def n11x4 := (B n11d4)
def n11d5 := F Wd 591 (Y Hw 607 1024 [0x13790bd6d937899a1379438fc871bf7e4382787e42250])
def n11x5 := (B n11d5)
def n11d6 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n11L : Lo n11R n11T 7 := by
  have f3 := S n11cfg (nx := B []) (nl := 0) (Z n11T 2) rfl rfl
  have q3 : L n11T 3 n11d3 := (f3 n11d3 (U 32 102 [0x6]) (by decide +kernel))
  have e3 : 2 = n11d3.length := by decide +kernel
  have f4 := S n11cfg (nx := n11x3) q3 e3 rfl
  have q4 : L n11T 4 n11d4 := (f4 n11d4 (Y n11h 16 32 [0x104fa20fd3338fca242]) (by decide +kernel))
  have e4 : 7 = n11d4.length := by decide +kernel
  have f5 := S n11cfg (nx := n11x4) q4 e4 rfl
  have q5 : L n11T 5 n11d5 := (f5 n11d5 (Y n11h 16 32 [0xe71caa1ca6c1c39ce48a2d59300045c1fffd55ad0a2f7b1313f914c53fcf7bff220adfffa0516db927f14f3f137e297ed0e44d439593d02d5557fd6b6db6d,0x36950074aa64393dd51]) (by decide +kernel))
  have e5 : 8 = n11d5.length := by decide +kernel
  have f6 := S n11cfg (nx := n11x5) q5 e5 rfl
  have q6 : L n11T 6 n11d6 := (f6 n11d6 (U 32 102 [0x897108639146618880bda400561304c1]) (by decide +kernel))
  exact lowSearch n11B q6 (by decide +kernel)
def n12T := 0x8fe08fe08fe08fe
def n12R : List Nat := [0,1,2,3]
def n12E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n12B : Bp n12T n12R n12E := by decide +kernel
def n12z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n12Z : List SliceD := n12z0
set_option maxHeartbeats 0 in
theorem n12Z_ok : GoodSlices n12R n12T n12Z :=
  (show GoodSlices n12R n12T n12z0 from zM (m := 0x6042) n0B n0L (by decide +kernel) (zNil))
def n12C := (BC (C 1 2 512 [0x0]))
def n12X := cutIndex n12Z n12C
def n12t : Tabs := (n12C.flatten.map (mkCut true n12Z),[],[[]],[1,2,3,4,5,6,7,11],[0,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n12tp : TabsP true n12R n12T n12t :=
  mkTabsP (cutsGood n12Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n12cfg : Cf n12R n12T n12E n12t 1 8 8 n12X := mkDagCfgOf n12B n12tp (cutIndex_flat _ _) (by decide +kernel)
def n12h : Code := (J (V 0) (V 16))
def n12d3 := F Wd 591 (Y Hw 607 1024 [0x7213283f213dc3f233c4f251c4f15e079be3c4e01e35c0f1ac07957033c94618fc85420fcb1bd0fc85bc0fc92340])
def n12x3 := (B n12d3)
def n12d4 := F Wd 591 (Y Hw 607 1024 [0x276c9bc8792467908b631f90e0ae1f90e0d01f90e3b6fc87251f90e672fc873a8fc8736b7e438250])
def n12x4 := (B n12d4)
def n12d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n12L : Lo n12R n12T 6 := by
  have f3 := S n12cfg (nx := B []) (nl := 0) (Z n12T 2) rfl rfl
  have q3 : L n12T 3 n12d3 := (f3 n12d3 (U 2 512 []) (by decide +kernel))
  have e3 : 15 = n12d3.length := by decide +kernel
  have f4 := S n12cfg (nx := n12x3) q3 e3 rfl
  have q4 : L n12T 4 n12d4 := (f4 n12d4 (U 32 102 [0x2102c6d0280913c0801c8e018ac]) (by decide +kernel))
  have e4 : 12 = n12d4.length := by decide +kernel
  have f5 := S n12cfg (nx := n12x4) q4 e4 rfl
  have q5 : L n12T 5 n12d5 := (f5 n12d5 (Y n12h 16 32 [0x1024565300d0d74402c754f]) (by decide +kernel))
  exact lowSearch n12B q5 (by decide +kernel)
def n14T := 0x1aa01aa01aa01aa
def n14R : List Nat := [0,1,2,3]
def n14E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
theorem n14B : Bp n14T n14R n14E := by decide +kernel
def n14z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n14Z : List SliceD := n14z0
set_option maxHeartbeats 0 in
theorem n14Z_ok : GoodSlices n14R n14T n14Z :=
  (show GoodSlices n14R n14T n14z0 from zM (m := 0x6402) n3B n3L (by decide +kernel) (zNil))
def n14C := (BC (C 1 2 512 [0x0]))
def n14X := cutIndex n14Z n14C
def n14t : Tabs := (n14C.flatten.map (mkCut true n14Z),[],[],[1,3,5,7,8],[0,2,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n14tp : TabsP true n14R n14T n14t :=
  mkTabsP (cutsGood n14Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n14cfg : Cf n14R n14T n14E n14t 1 5 11 n14X := mkDagCfgOf n14B n14tp (cutIndex_flat _ _) (by decide +kernel)
def n14d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n14L : Lo n14R n14T 5 := by
  have f4 := S n14cfg (nx := B []) (nl := 0) (Z n14T 3) rfl rfl
  have q4 : L n14T 4 n14d4 := (f4 n14d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n14B q4 (by decide +kernel)
def n17T := 0x3e003e003e003e
def n17R : List Nat := [0,1,2,3]
def n17E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n17B : Bp n17T n17R n17E := by decide +kernel
def n17z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n17Z : List SliceD := n17z0
set_option maxHeartbeats 0 in
theorem n17Z_ok : GoodSlices n17R n17T n17Z :=
  (show GoodSlices n17R n17T n17z0 from zM (m := 0x6420) n2B n2L (by decide +kernel) (zNil))
def n17C := (BC (C 1 2 512 [0x0]))
def n17X := cutIndex n17Z n17C
def n17t : Tabs := (n17C.flatten.map (mkCut true n17Z),[],[],[1,2,3,4,5],[0,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n17tp : TabsP true n17R n17T n17t :=
  mkTabsP (cutsGood n17Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n17cfg : Cf n17R n17T n17E n17t 1 5 11 n17X := mkDagCfgOf n17B n17tp (cutIndex_flat _ _) (by decide +kernel)
def n17d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n17L : Lo n17R n17T 5 := by
  have f4 := S n17cfg (nx := B []) (nl := 0) (Z n17T 3) rfl rfl
  have q4 : L n17T 4 n17d4 := (f4 n17d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n17B q4 (by decide +kernel)
def n18T := 0x2ce02ce02ce02ce
def n18R : List Nat := [0,1,2,3]
def n18E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n18B : Bp n18T n18R n18E := by decide +kernel
def n18z0 : List SliceD := [(0xaaaa,3,[2,1,3],false)]
def n18Z : List SliceD := n18z0
set_option maxHeartbeats 0 in
theorem n18Z_ok : GoodSlices n18R n18T n18Z :=
  (show GoodSlices n18R n18T n18z0 from zM (m := 0x6341) n4B n4L (by decide +kernel) (zNil))
def n18C := (BC (C 1 2 512 [0x0]))
def n18X := cutIndex n18Z n18C
def n18t : Tabs := (n18C.flatten.map (mkCut true n18Z),[],[],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n18tp : TabsP true n18R n18T n18t :=
  mkTabsP (cutsGood n18Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n18cfg : Cf n18R n18T n18E n18t 1 6 10 n18X := mkDagCfgOf n18B n18tp (cutIndex_flat _ _) (by decide +kernel)
def n18d3 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n18L : Lo n18R n18T 4 := by
  have f3 := S n18cfg (nx := B []) (nl := 0) (Z n18T 2) rfl rfl
  have q3 : L n18T 3 n18d3 := (f3 n18d3 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n18B q3 (by decide +kernel)
def n19T := 0x2ee02ee02ee02ee
def n19R : List Nat := [0,1,2,3]
def n19E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n19B : Bp n19T n19R n19E := by decide +kernel
def n19Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n19Z_ok : GoodSlices n19R n19T n19Z :=
  zNil
def n19C := (BC [])
def n19X := cutIndex n19Z n19C
def n19t : Tabs := (n19C.flatten.map (mkCut true n19Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n19tp : TabsP true n19R n19T n19t :=
  mkTabsP (cutsGood n19Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n19cfg : Cf n19R n19T n19E n19t 0 7 9 n19X := mkDagCfgOf n19B n19tp (cutIndex_flat _ _) (by decide +kernel)
def n19d3 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n19L : Lo n19R n19T 4 := by
  have f3 := S n19cfg (nx := B []) (nl := 0) (Z n19T 2) rfl rfl
  have q3 : L n19T 3 n19d3 := (f3 n19d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n19B q3 (by decide +kernel)
def n20T := 0x3dafa0003dafa
def n20R : List Nat := [0,1,2,3,4]
def n20E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,5,13),(4,0,16)]
theorem n20B : Bp n20T n20R n20E := by decide +kernel
def n20z0 : List SliceD := [(0xaa55aa55,8,[1,2,3,4],false),(0x33333333,7,[0,2,3,4],false),(0xf00ff00f,7,[0,1,3,4],false),(0xffff00,7,[0,1,2,4],false),(0xaaaaaaaa,6,[2,3,1,4],false),(0x22112211,6,[2,3,4],false),(0xffff,5,[0,1,3,2],true),(0xa5a500,5,[1,2,4],false)]
def n20z1 : List SliceD := [(0xf0f0f0f,4,[1,4,3,0],false),(0xf0ff0f0,4,[3,1,0,4],true),(0x11111111,4,[2,3,4],false),(0x41414141,4,[2,3,4],false),(0x11114444,4,[2,3,4],false),(0x88118811,4,[2,3,4],false),(0x50055005,4,[3,1,4],false),(0x550055,4,[2,1,4],false)]
def n20z2 : List SliceD := [(0x555500,4,[2,1,4],false),(0x66006600,4,[1,2,4],false),(0x6666,4,[1,3,2],true),(0x330033,4,[2,0,4],true),(0x33003300,4,[0,2,4],false),(0x3c003c00,4,[0,2,4],false),(0x3300cc,4,[2,0,4],true),(0x3333,4,[0,3,2],true)]
def n20z3 : List SliceD := [(0xff00,4,[0,1,2],true),(0xa0aa0a0,3,[3,1,4],false),(0x3030303,3,[0,4,3],false),(0xf000f,3,[0,4,1],false)]
def n20Z : List SliceD := ((n20z0 ++ n20z1) ++ (n20z2 ++ n20z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20Z_ok : GoodSlices n20R n20T n20Z :=
  (zAppend (zAppend (show GoodSlices n20R n20T n20z0 from zM (m := 0x86426) n9B n9L (by decide +kernel) (zM (m := 0x86402) n10B n10L (by decide +kernel) (zM (m := 0x86642) n11B n11L (by decide +kernel) (zM (m := 0x89642) n11B n11L (by decide +kernel) (zM (m := 0x85361) n12B n12L (by decide +kernel) (zM (m := 0x64204) n6B n6L (by decide +kernel) (zM (m := 0x7843) n14B n14L (by decide +kernel) (zM (m := 0x67424) n7B n7L (by decide +kernel) (zNil))))))))) (show GoodSlices n20R n20T n20z1 from zM (m := 0x56039) n18B n18L (by decide +kernel) (zM (m := 0x92847) n19B n19L (by decide +kernel) (zM (m := 0x64200) n3B n3L (by decide +kernel) (zM (m := 0x64220) n3B n3L (by decide +kernel) (zM (m := 0x64270) n3B n3L (by decide +kernel) (zM (m := 0x64244) n8B n8L (by decide +kernel) (zM (m := 0x62240) n3B n3L (by decide +kernel) (zM (m := 0x60240) n3B n3L (by decide +kernel) (zNil)))))))))) (zAppend (show GoodSlices n20R n20T n20z2 from zM (m := 0x67240) n3B n3L (by decide +kernel) (zM (m := 0x61432) n2B n2L (by decide +kernel) (zM (m := 0x5623) n3B n3L (by decide +kernel) (zM (m := 0x70204) n3B n3L (by decide +kernel) (zM (m := 0x61402) n2B n2L (by decide +kernel) (zM (m := 0x61452) n2B n2L (by decide +kernel) (zM (m := 0x70264) n3B n3L (by decide +kernel) (zM (m := 0x5603) n3B n3L (by decide +kernel) (zNil))))))))) (show GoodSlices n20R n20T n20z3 from zM (m := 0x1643) n3B n3L (by decide +kernel) (zM (m := 0x63741) n4B n4L (by decide +kernel) (zM (m := 0x46002) n4B n4L (by decide +kernel) (zM (m := 0x40062) n4B n4L (by decide +kernel) (zNil)))))))
def n20C := (IC 32 (IC 16 (BC (C 16 134217728 18 [0x8000000f000001c0000034000006000000b000001400000240000040000007000000c000001000000180000020000002000000000000])) (BC (C 16 134217728 18 [0x22000ca4400088880031110006322000c3b0000034000006400000c0000017000002c000005400000a00000130000024000004400000]))) (IC 16 (BC (C 16 134217728 18 [0xa000ca1400198880010e1000479a0008c5808519c8001091000609a0008a440008030223089000610a000c214001888800338900069])) (BC (C 3 134217728 18 [0xc40011c3044328608b65]))))
def n20X := cutIndex n20Z n20C
def n20t : Tabs := (n20C.flatten.map (mkCut true n20Z),[],[[]],[1,3,4,5,6,7,9,11,12,14,15,16,17],[0,2,8,10,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20tp : TabsP true n20R n20T n20t :=
  mkTabsP (cutsGood n20Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20cfg : Cf n20R n20T n20E n20t 51 13 19 n20X := mkDagCfgOf n20B n20tp (cutIndex_flat _ _) (by decide +kernel)
def n20h : Code := (J (J (J (V 4) (V 23)) (V 14)) (J (J (J (J (J (V 46) (V 7)) (V 22)) (J (J (V 21) (J (V 28) (V 38))) (V 44))) (J (J (J (V 29) (V 27)) (J (J (V 11) (V 49)) (V 47))) (V 9))) (J (V 109) (V 5))))
def n20d3 := F Wd 591 (Y Hw 607 1024 [0x1c8800200])
def n20x3 := (B n20d3)
def n20d4 := F Wd 591 (Y Hw 607 1024 [0xd898257deaee1dde54ee47d02003d5d4af9801f72c6783eac2001ce1f561001810fcb15f9a1c1fc0801f63804a88827429d1d4257e752be6009e4afde8160,0x3713a08609e5dcf70c7aba3a81ab])
def n20x4 := (B n20d4)
def n20d5 := F Wd 591 (Y Hw 607 1024 [0xbcb5790cee2180e4cbf772c57e78705a0ddccb4383f8bd1f713a14ee27422484cbb886032e8ea10cbb8951108920332fddc95f9dc430217912e2480de8160,0x1b961001e5fbab15f3003ee25c848589a87dcb15f1f03f21c6503d12190e0b41edba872750e1e932fdd58af8fe1e8c0a870e70fa870a4135bcbf7562be950,0x1c46dd1d421c7d42421c15c3ee438d887d1d421c3d1e5dc38520797ed5dca6dbf6aee217ee8ea0977943b90d793b961e93b967d15f7ad83ddcb1370f4607b,0x25aba3a853b886089202fb89d03b95e1e54cbb93c2265dc430196890])
def n20x5 := (B n20d5)
def n20d6 := F Wd 591 (Y Hw 607 1024 [0xb76f2ea1c1fc3ea541c9d4382b89adeaee4332fd97721c9dc871c813c8705a13b90e3777a3cbb89710c10ee44901997721c9dc847721cbd02c0f2ee438b78,0x1b9124065e46a819772541c797721c31c3eadb25dc870570fb90b821e5dc871d6fb90e35a1e5fbb962befb90e3ac5a0fb90b101e5dc89723540e4ee4382d0,0x96aee5357725417dcaf0535b07b4607b4485c42eb25dc3a825d0c825c84825c43043])
def n20x6 := (B n20d6)
def n20d7 := F Wd 591 (Y Hw 607 1024 [0xabb90bcbacd5bc87723540ee4a838fb90e38e1f721c75bee4382d07dc871bb7dc8726b7dc870530fb90e5e8fb90cee438160])
def n20x7 := (B n20d7)
def n20d8 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20L : Lo n20R n20T 9 := by
  have f3 := S n20cfg (nx := B []) (nl := 0) (Z n20T 2) rfl rfl
  have q3 : L n20T 3 n20d3 := (f3 n20d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n20d3.length := by decide +kernel
  have f4 := S n20cfg (nx := n20x3) q3 e3 rfl
  have q4 : L n20T 4 n20d4 := (f4 n20d4 (U 128 73 [0x633]) (by decide +kernel))
  have e4 : 18 = n20d4.length := by decide +kernel
  have f5 := S n20cfg (nx := n20x4) q4 e4 rfl
  have q5 : L n20T 5 n20d5 := (f5 n20d5 (Y n20h 109 128 [0xe6ae5db64e5107066c1e6ae739cb07964d93ce6ae7d966e296dd91645917bb11a96d9ec4772b46ad5ba1522e54db366f2d5eb379cb4792a54afa766ff845f,0x125ab84f355cbce49272f1eb9277392739ce4976c9d80f77603d7edd3275f3ab960da37af39cd5249ce739c939ce49c939276321a621c670ca360e60eae739,0x1909a777a2334ccb848bd22f618433b3b72b70cc9aa480ce5130de613d2b9cc17b01e5eb72f24ee492bbb9ab9]) (by decide +kernel))
  have e5 : 58 = n20d5.length := by decide +kernel
  have f6 := S n20cfg (nx := n20x5) q5 e5 rfl
  have q6 : L n20T 6 n20d6 := (f6 n20d6 (Y n20h 109 128 [0xf03d549c3aaddddddd7ade3dd50d43ad6ed6e915d10a512814c3cefcffb47e4f18c8c7b47497fb18ef159b6ac42e2c050c26250286715d96199a0733bd743,0xff0d3ffc060b470df16118fdc30ffff9afc2fd894368fc9293a77fda3fe46cdbb8ec763b1918885e572ddbe07aa6addbaab77777754a9ad6ed6eaad66dcba,0xc95592460e4a4a24e95510340e909a485c85d233a24d0baa64709800859f705e28a28bfc37e41458c8c45005f0dd25fec63af99a7fc905996699970997ff,0x12b39d9656153097fffffeabffeadaddddffffeaa943aa8338ae8bca3fcce1af45380afdc3cc7e51df39247ce490e4b60d8360d8360d8360d8394c3396c7b,0x102c1701c8725e49cdb771939ce60bc8879cd8656f32adde07baeb15d279d739ce7301eb92739272d995beeebc939c935d95b4cae49d724c479cd164eb9d75,0x69212958f715da51249449c96b12d625ae90f3868935ae9427618dc81d85a07ffffff55fff56d6eeefffff54a6aaa1ee2bb053fd5bbbf8a2fffd57fbbba28,0x1d8ec7631fe64621703d54279dd52dbbbbbbb2953291c7ba9534a65309875c0f5528616b777777753877650e50d4350c7ba863c34ff9ac43ffc3c438c67ffc,0x8a28b0b429a669c924869c34e2076ddc756ad5ab56ad5ab56ae276573a7b1ca492726afffd57f5fdbbbbbbbf8944b2cbffffd249a503fe4881ff1941cf71,0x18fffff24918c6308a7a5c353dea9579e432a955d6649e93a4ed042a42c8eeaab8e21869ba8f777776df4be5f2d4b2cb4b4b5438f31e67bbbb6f85e2f1685,0x1128961bf2f925123d8e965fe597c37fc97de071d8a571d9658c8c74da74caa9a40d3e9e8f3b4e9a5a95dffffff19249ffffc924631]) (by decide +kernel))
  have e6 : 43 = n20d6.length := by decide +kernel
  have f7 := S n20cfg (nx := n20x6) q6 e6 rfl
  have q7 : L n20T 7 n20d7 := (f7 n20d7 (Y n20h 109 128 [0x107419e30281687d3f6adcbf497d44fa276a27244f513d00553773876db7afda36cfd57ddf56d6eeef1c003f0200400801002004001555549d54dd5b56d5ff,0xc7d4bd555554affcaa55b54aa842af27eedf7cdebfcd392487820f04180c04104104107b56d1bf62f160a698ae98b08a08a0eaf9bd71a724943ffd041041,0x1ab0ef55550036ada843dffffffe924177ffc692518c63ffffa17242e0390b90b90b90bbff3f04fff51fff7ff1ff8077ff81fffef5ff93d52bc9ea9449c493,0x887fff76ffffc927ffc649246318ffffea6298a61b531da98a98ffeffcffebfeffe3ff98efff03ffeaa1b74e2b88eab7776adadddd100000040000404001e,0x1d35a6d37fffffd57ffd5b5bbbbfffc7000000000ffdffbff29ffeabffefff7fe898feaa3b865b86ab7776adadddd1000000010000007aacbbd555400dab6a,0x18ffafdf6df8fffffff50e28714388d4387f8cfdc71ff50e2a1c60baaa4341caa813bd569deaa544ac99512750a5649a575b127569ab8f4da6d369b4c34d0,0xc9494924924aaa4813a4909b9b24d84dd248d324c9b24d6b945ae0b5d05ae96b92d739cb5cb5cb5cb5dffffffe8bf249ff06efff04e7ff83ffffc64924631,0x19240e404ebbab3f27fffef9bd7e8be81c9250721c97aebbaebaebaeebf5d7ebacd66baebaebaea2599b12d3df72db3bae5f2c966b962b965b975975f2493c,0x422600000f27000efddd7d2392e300003a568df46d1b88dc4ad1b4ad1b4adf305eb06e13]) (by decide +kernel))
  have e7 : 14 = n20d7.length := by decide +kernel
  have f8 := S n20cfg (nx := n20x7) q7 e7 rfl
  have q8 : L n20T 8 n20d8 := (f8 n20d8 (U 128 73 [0x6ed818372d5fbd0409f3c02bc0af020578102bc0af02bc234670023b080020008e023a080422f]) (by decide +kernel))
  exact lowSearch n20B q8 (by decide +kernel)
def n21T := 0x12e012e012e012e
def n21R : List Nat := [0,1,2,3]
def n21E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n21B : Bp n21T n21R n21E := by decide +kernel
def n21z0 : List SliceD := [(0x55aa,4,[1,2,3],false),(0x3333,4,[0,2,3],false),(0xff,3,[0,1,2],false),(0x2121,3,[2,3],false),(0x505,3,[1,3],false),(0x303,3,[0,3],false),(0x330,3,[0,3],false)]
def n21Z : List SliceD := n21z0
set_option maxHeartbeats 0 in
theorem n21Z_ok : GoodSlices n21R n21T n21Z :=
  (show GoodSlices n21R n21T n21z0 from zM (m := 0x6537) n0B n0L (by decide +kernel) (zM (m := 0x6402) n3B n3L (by decide +kernel) (zM (m := 0x642) n4B n4L (by decide +kernel) (zM (m := 0x4202) n1B n1L (by decide +kernel) (zM (m := 0x4020) n1B n1L (by decide +kernel) (zM (m := 0x4002) n1B n1L (by decide +kernel) (zM (m := 0x4502) n1B n1L (by decide +kernel) (zNil))))))))
def n21C := (BC (C 7 33554432 20 [0x60000028000010000006000002000000800000000000]))
def n21X := cutIndex n21Z n21C
def n21t : Tabs := (n21C.flatten.map (mkCut true n21Z),[],[[]],[1,2,3,5,8],[0,4,6,7,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n21tp : TabsP true n21R n21T n21t :=
  mkTabsP (cutsGood n21Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n21cfg : Cf n21R n21T n21E n21t 7 5 11 n21X := mkDagCfgOf n21B n21tp (cutIndex_flat _ _) (by decide +kernel)
def n21h : Code := (J (V 4) (J (V 1) (J (J (V 2) (V 5)) (V 22))))
def n21d3 := F Wd 591 (Y Hw 607 1024 [0x9da49f7e4933c3f2488e1e77922307e1c6343ced26684ea0220])
def n21x3 := (B n21d3)
def n21d4 := F Wd 591 (Y Hw 607 1024 [0x4ef24bc6b0c9bc933c927c5e779267919e0679099431f90e0ac1f9245db7e4382387e4913a83ced9c382307e4919e438220])
def n21x4 := (B n21d4)
def n21d5 := F Wd 591 (Y Hw 607 1024 [0x1c922f5b64ed93790f248e3f21c76df90e672fc87a8fc873b9])
def n21x5 := (B n21d5)
def n21d6 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n21L : Lo n21R n21T 7 := by
  have f3 := S n21cfg (nx := B []) (nl := 0) (Z n21T 2) rfl rfl
  have q3 : L n21T 3 n21d3 := (f3 n21d3 (U 32 102 [0xc84]) (by decide +kernel))
  have e3 : 7 = n21d3.length := by decide +kernel
  have f4 := S n21cfg (nx := n21x3) q3 e3 rfl
  have q4 : L n21T 4 n21d4 := (f4 n21d4 (Y n21h 22 32 [0x15572d7623b79b97d5f0fb7a0c9e3383ab3af8fd9d5d767e8e41d]) (by decide +kernel))
  have e4 : 15 = n21d4.length := by decide +kernel
  have f5 := S n21cfg (nx := n21x4) q4 e4 rfl
  have q5 : L n21T 5 n21d5 := (f5 n21d5 (Y n21h 22 32 [0x15d95af514018c5b6ddac016a9eaf6b5aecd355b770396bd8f019d074c604f99f839831e0de9f024018de0270e8eed4d555d931bf81540001035dd85836ed0,0x6d65f47a797]) (by decide +kernel))
  have e5 : 9 = n21d5.length := by decide +kernel
  have f6 := S n21cfg (nx := n21x5) q5 e5 rfl
  have q6 : L n21T 6 n21d6 := (f6 n21d6 (Y n21h 22 32 [0x13f3b93d6f4d95cce051cfebe]) (by decide +kernel))
  exact lowSearch n21B q6 (by decide +kernel)
def n22T := 0x25e025e025e025e
def n22R : List Nat := [0,1,2,3]
def n22E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
theorem n22B : Bp n22T n22R n22E := by decide +kernel
def n22z0 : List SliceD := [(0x3333,4,[0,3,2],false),(0xff,4,[0,1,2],true),(0xf0f,3,[0,1,3],false),(0x330,3,[0,3],true)]
def n22Z : List SliceD := n22z0
set_option maxHeartbeats 0 in
theorem n22Z_ok : GoodSlices n22R n22T n22Z :=
  (show GoodSlices n22R n22T n22z0 from zM (m := 0x4602) n3B n3L (by decide +kernel) (zM (m := 0x742) n3B n3L (by decide +kernel) (zM (m := 0x6042) n4B n4L (by decide +kernel) (zM (m := 0x4502) n1B n1L (by decide +kernel) (zNil)))))
def n22C := (BC (C 4 16777216 21 [0xc00000800000400000000000]))
def n22X := cutIndex n22Z n22C
def n22t : Tabs := (n22C.flatten.map (mkCut true n22Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n22tp : TabsP true n22R n22T n22t :=
  mkTabsP (cutsGood n22Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n22cfg : Cf n22R n22T n22E n22t 4 6 10 n22X := mkDagCfgOf n22B n22tp (cutIndex_flat _ _) (by decide +kernel)
def n22d3 := F Wd 591 (Y Hw 607 1024 [0x1cd31bb7b458168])
def n22x3 := (B n22d3)
def n22d4 := F Wd 591 (Y Hw 607 1024 [0x1cd14f79438fc871bb])
def n22x4 := (B n22d4)
def n22d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n22L : Lo n22R n22T 6 := by
  have f3 := S n22cfg (nx := B []) (nl := 0) (Z n22T 2) rfl rfl
  have q3 : L n22T 3 n22d3 := (f3 n22d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n22d3.length := by decide +kernel
  have f4 := S n22cfg (nx := n22x3) q3 e3 rfl
  have q4 : L n22T 4 n22d4 := (f4 n22d4 (U 8 170 [0x4698155]) (by decide +kernel))
  have e4 : 3 = n22d4.length := by decide +kernel
  have f5 := S n22cfg (nx := n22x4) q4 e4 rfl
  have q5 : L n22T 5 n22d5 := (f5 n22d5 (U 8 170 [0x924000018024952a000]) (by decide +kernel))
  exact lowSearch n22B q5 (by decide +kernel)
def n23T := 0x188018801880188
def n23R : List Nat := [0,1,2,3]
def n23E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
theorem n23B : Bp n23T n23R n23E := by decide +kernel
def n23z0 : List SliceD := [(0xf0f,5,[0,1,3],false)]
def n23Z : List SliceD := n23z0
set_option maxHeartbeats 0 in
theorem n23Z_ok : GoodSlices n23R n23T n23Z :=
  (show GoodSlices n23R n23T n23z0 from zM (m := 0x6042) n7B n7L (by decide +kernel) (zNil))
def n23C := (BC (C 1 2 512 [0x0]))
def n23X := cutIndex n23Z n23C
def n23t : Tabs := (n23C.flatten.map (mkCut true n23Z),[],[],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n23tp : TabsP true n23R n23T n23t :=
  mkTabsP (cutsGood n23Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n23cfg : Cf n23R n23T n23E n23t 1 3 13 n23X := mkDagCfgOf n23B n23tp (cutIndex_flat _ _) (by decide +kernel)
def n23d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n23L : Lo n23R n23T 6 := by
  have f5 := S n23cfg (nx := B []) (nl := 0) (Z n23T 4) rfl rfl
  have q5 : L n23T 5 n23d5 := (f5 n23d5 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n23B q5 (by decide +kernel)
def n24T := 0x1a001a001a001a
def n24R : List Nat := [0,1,2,3]
def n24E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem n24B : Bp n24T n24R n24E := by decide +kernel
def n24z0 : List SliceD := [(0x3333,4,[0,2,3],false)]
def n24Z : List SliceD := n24z0
set_option maxHeartbeats 0 in
theorem n24Z_ok : GoodSlices n24R n24T n24Z :=
  (show GoodSlices n24R n24T n24z0 from zM (m := 0x6402) n2B n2L (by decide +kernel) (zNil))
def n24C := (BC (C 1 2 512 [0x0]))
def n24X := cutIndex n24Z n24C
def n24t : Tabs := (n24C.flatten.map (mkCut true n24Z),[],[],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n24tp : TabsP true n24R n24T n24t :=
  mkTabsP (cutsGood n24Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n24cfg : Cf n24R n24T n24E n24t 1 3 13 n24X := mkDagCfgOf n24B n24tp (cutIndex_flat _ _) (by decide +kernel)
def n24d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n24L : Lo n24R n24T 5 := by
  have f4 := S n24cfg (nx := B []) (nl := 0) (Z n24T 3) rfl rfl
  have q4 : L n24T 4 n24d4 := (f4 n24d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n24B q4 (by decide +kernel)
def n25T := 0x24e024e024e024e
def n25R : List Nat := [0,1,2,3]
def n25E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n25B : Bp n25T n25R n25E := by decide +kernel
def n25z0 : List SliceD := [(0x5a5a,3,[2,1,3],false),(0x33cc,3,[2,0,3],false)]
def n25Z : List SliceD := n25z0
set_option maxHeartbeats 0 in
theorem n25Z_ok : GoodSlices n25R n25T n25Z :=
  (show GoodSlices n25R n25T n25z0 from zM (m := 0x6342) n4B n4L (by decide +kernel) (zM (m := 0x6375) n4B n4L (by decide +kernel) (zNil)))
def n25C := (BC (C 2 8388608 22 [0x200000000000]))
def n25X := cutIndex n25Z n25C
def n25t : Tabs := (n25C.flatten.map (mkCut true n25Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n25tp : TabsP true n25R n25T n25t :=
  mkTabsP (cutsGood n25Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n25cfg : Cf n25R n25T n25E n25t 2 5 11 n25X := mkDagCfgOf n25B n25tp (cutIndex_flat _ _) (by decide +kernel)
def n25d3 := F Wd 591 (Y Hw 607 1024 [0xe1c6ede8736b])
def n25x3 := (B n25d3)
def n25d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n25L : Lo n25R n25T 5 := by
  have f3 := S n25cfg (nx := B []) (nl := 0) (Z n25T 2) rfl rfl
  have q3 : L n25T 3 n25d3 := (f3 n25d3 (U 2 512 []) (by decide +kernel))
  have e3 : 2 = n25d3.length := by decide +kernel
  have f4 := S n25cfg (nx := n25x3) q3 e3 rfl
  have q4 : L n25T 4 n25d4 := (f4 n25d4 (U 8 170 [0x458]) (by decide +kernel))
  exact lowSearch n25B q4 (by decide +kernel)
def n26T := 0x6000600060006
def n26R : List Nat := [0,1,2,3]
def n26E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
theorem n26B : Bp n26T n26R n26E := by decide +kernel
def n26z0 : List SliceD := [(0xf0f,4,[0,1,3],false)]
def n26Z : List SliceD := n26z0
set_option maxHeartbeats 0 in
theorem n26Z_ok : GoodSlices n26R n26T n26Z :=
  (show GoodSlices n26R n26T n26z0 from zM (m := 0x6042) n2B n2L (by decide +kernel) (zNil))
def n26C := (BC (C 1 2 512 [0x0]))
def n26X := cutIndex n26Z n26C
def n26t : Tabs := (n26C.flatten.map (mkCut true n26Z),[],[],[1,2],[0,3,4,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n26tp : TabsP true n26R n26T n26t :=
  mkTabsP (cutsGood n26Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n26cfg : Cf n26R n26T n26E n26t 1 2 14 n26X := mkDagCfgOf n26B n26tp (cutIndex_flat _ _) (by decide +kernel)
def n26d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n26L : Lo n26R n26T 5 := by
  have f4 := S n26cfg (nx := B []) (nl := 0) (Z n26T 3) rfl rfl
  have q4 : L n26T 4 n26d4 := (f4 n26d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n26B q4 (by decide +kernel)
def n27T := 0x246024602460246
def n27R : List Nat := [0,1,2,3]
def n27E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n27B : Bp n27T n27R n27E := by decide +kernel
def n27z0 : List SliceD := [(0xf0f,4,[0,3,1],false)]
def n27Z : List SliceD := n27z0
set_option maxHeartbeats 0 in
theorem n27Z_ok : GoodSlices n27R n27T n27Z :=
  (show GoodSlices n27R n27T n27z0 from zM (m := 0x4062) n3B n3L (by decide +kernel) (zNil))
def n27C := (BC (C 1 2 512 [0x0]))
def n27X := cutIndex n27Z n27C
def n27t : Tabs := (n27C.flatten.map (mkCut true n27Z),[],[],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n27tp : TabsP true n27R n27T n27t :=
  mkTabsP (cutsGood n27Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n27cfg : Cf n27R n27T n27E n27t 1 4 12 n27X := mkDagCfgOf n27B n27tp (cutIndex_flat _ _) (by decide +kernel)
def n27d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n27L : Lo n27R n27T 5 := by
  have f4 := S n27cfg (nx := B []) (nl := 0) (Z n27T 3) rfl rfl
  have q4 : L n27T 4 n27d4 := (f4 n27d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n27B q4 (by decide +kernel)
def n28T := 0x2e002e002e002e
def n28R : List Nat := [0,1,2,3]
def n28E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem n28B : Bp n28T n28R n28E := by decide +kernel
def n28Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n28Z_ok : GoodSlices n28R n28T n28Z :=
  zNil
def n28C := (BC [])
def n28X := cutIndex n28Z n28C
def n28t : Tabs := (n28C.flatten.map (mkCut true n28Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n28tp : TabsP true n28R n28T n28t :=
  mkTabsP (cutsGood n28Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n28cfg : Cf n28R n28T n28E n28t 0 4 12 n28X := mkDagCfgOf n28B n28tp (cutIndex_flat _ _) (by decide +kernel)
def n28d3 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n28L : Lo n28R n28T 4 := by
  have f3 := S n28cfg (nx := B []) (nl := 0) (Z n28T 2) rfl rfl
  have q3 : L n28T 3 n28d3 := (f3 n28d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n28B q3 (by decide +kernel)
def n29T := 0x2457200024572
def n29R : List Nat := [0,1,2,3,4]
def n29E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
theorem n29B : Bp n29T n29R n29E := by decide +kernel
def n29z0 : List SliceD := [(0x55aa55aa,7,[1,3,2,4],false),(0xaaaa5555,8,[1,2,3,4],false),(0x33333333,7,[0,2,4,3],false),(0xffff,7,[2,1,3,0],false),(0x66666666,6,[1,2,3,4],false),(0x22221111,6,[2,3,4],false),(0x55555555,5,[1,2,3,4],false),(0xf0f0f0f,5,[0,3,1,4],false)]
def n29z1 : List SliceD := [(0xff00ff,5,[0,2,1,4],false),(0x5a5a00,5,[1,2,4],false),(0x3030c0c,5,[0,3,4],false),(0xf00f,5,[0,1,3],false),(0xf0f0f0f0,4,[0,1,3,4],false),(0x11111111,4,[2,3,4],false),(0x14141414,4,[2,3,4],false),(0x22224444,4,[2,3,4],false)]
def n29z2 : List SliceD := [(0x50a050a0,4,[1,3,4],false),(0x500a500a,4,[1,4,3],false),(0x5555,4,[2,1,3],true),(0x3030303,4,[0,4,3],false),(0xc003c003,4,[0,4,3],false),(0x303c0c0,4,[0,3,4],false),(0xc300c3,4,[0,4,2],false),(0xf0f,4,[0,1,3],false)]
def n29z3 : List SliceD := [(0x330033,3,[0,2,4],false),(0xf0f0,3,[0,1,3],false)]
def n29Z : List SliceD := ((n29z0 ++ n29z1) ++ (n29z2 ++ n29z3))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29Z_ok : GoodSlices n29R n29T n29Z :=
  (zAppend (zAppend (show GoodSlices n29R n29T n29z0 from zM (m := 0x84635) n5B n5L (by decide +kernel) (zM (m := 0x86428) n9B n9L (by decide +kernel) (zM (m := 0x68402) n21B n21L (by decide +kernel) (zM (m := 0x6248) n11B n11L (by decide +kernel) (zM (m := 0x86432) n22B n22L (by decide +kernel) (zM (m := 0x64206) n6B n6L (by decide +kernel) (zM (m := 0x87520) n17B n17L (by decide +kernel) (zM (m := 0x84062) n27B n27L (by decide +kernel) (zNil))))))))) (show GoodSlices n29R n29T n29z1 from zM (m := 0x80462) n25B n25L (by decide +kernel) (zM (m := 0x67425) n7B n7L (by decide +kernel) (zM (m := 0x64073) n7B n7L (by decide +kernel) (zM (m := 0x6652) n7B n7L (by decide +kernel) (zM (m := 0x86153) n28B n28L (by decide +kernel) (zM (m := 0x64200) n2B n2L (by decide +kernel) (zM (m := 0x64230) n2B n2L (by decide +kernel) (zM (m := 0x64276) n8B n8L (by decide +kernel) (zNil)))))))))) (zAppend (show GoodSlices n29R n29T n29z2 from zM (m := 0x64135) n2B n2L (by decide +kernel) (zM (m := 0x46637) n3B n3L (by decide +kernel) (zM (m := 0x6340) n3B n3L (by decide +kernel) (zM (m := 0x46002) n3B n3L (by decide +kernel) (zM (m := 0x46662) n3B n3L (by decide +kernel) (zM (m := 0x64773) n3B n3L (by decide +kernel) (zM (m := 0x40662) n3B n3L (by decide +kernel) (zM (m := 0x7043) n3B n3L (by decide +kernel) (zNil))))))))) (show GoodSlices n29R n29T n29z3 from zM (m := 0x60402) n4B n4L (by decide +kernel) (zM (m := 0x6153) n4B n4L (by decide +kernel) (zNil)))))
def n29C := (IC 16 (BC (C 16 134217728 18 [0x88000010000001e0000038000006800000c000001600000240000040000007000000c000001000000180000020000002000000000000])) (IC 16 (BC (C 16 134217728 18 [0xba0004448115045047908a08d212a00083240008948002009000211a000c390000030000005c00000b00000150000026000004800000])) (BC (C 12 134217728 18 [0x12000ce040011c5045b28d0004112000ca840019a8800238d0006a12000c604001105010b2a500046]))))
def n29X := cutIndex n29Z n29C
def n29t : Tabs := (n29C.flatten.map (mkCut true n29Z),[],[[]],[1,4,5,6,8,10,14,17],[0,2,3,7,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29tp : TabsP true n29R n29T n29t :=
  mkTabsP (cutsGood n29Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29cfg : Cf n29R n29T n29E n29t 44 8 24 n29X := mkDagCfgOf n29B n29tp (cutIndex_flat _ _) (by decide +kernel)
def n29h : Code := (J (J (J (J (V 16) (J (J (V 11) (V 22)) (J (V 0) (V 23)))) (J (J (V 9) (V 3)) (J (V 41) (J (V 39) (V 20))))) (J (V 10) (V 70))) (J (J (J (V 17) (J (V 24) (J (V 40) (V 35)))) (J (J (V 2) (J (V 26) (V 43))) (V 7))) (J (V 5) (V 6))))
def n29d4 := F Wd 591 (Y Hw 607 1024 [0x1ab781ca6c1f720a2681f56f0394a43f0a8630700f3b438938])
def n29x4 := (B n29d4)
def n29d5 := F Wd 591 (Y Hw 607 1024 [0x2fb960729b07dcb1340fb960727307dd81c89e1f72c0e5290fc870c613c8704b135bc39f49e4382501c03ee581c8a61f90e24e1f90e0e01730fc870700b90,0xdc9fd04d89d3b2bc219d3b427c89d5bc2a18c78fc321c12c3ee2bc0e7d1eaee53ab7868b0acd8bc625cad043b93d032772c76c39])
def n29x5 := (B n29d5)
def n29d6 := F Wd 591 (Y Hw 607 1024 [0x155c219dc84f918fab790e18c1f56f21c12c3eef2871db7d5bc393b90e3b7f47dc4bbcac0e5f7794387307dde4704f0fab790e4ee4382781283d6fde438380,0x1b91362756f791d5903362d18972b60977956812e2bc12e])
def n29x6 := (B n29d6)
def n29d7 := F Wd 591 (Y Hw 607 1024 [0x356f12ef28772541c7dc871d6fb90e3b6fb90e7d1f721cee5f721c6edf721c13c3ee438250])
def n29x7 := (B n29d7)
def n29d8 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29L : Lo n29R n29T 9 := by
  have f4 := S n29cfg (nx := B []) (nl := 0) (Z n29T 3) rfl rfl
  have q4 : L n29T 4 n29d4 := (f4 n29d4 (U 128 73 [0x64f25]) (by decide +kernel))
  have e4 : 5 = n29d4.length := by decide +kernel
  have f5 := S n29cfg (nx := n29x4) q4 e4 rfl
  have q5 : L n29T 5 n29d5 := (f5 n29d5 (Y n29h 70 128 [0x255b9002aaaa831fca9fd42a7f0dcaa5450868a125d9864390e49fc7321494298654ce14a8aaa8fc955555f909fc7f08a1c9763b9514b70502936598965e2,0x15989e]) (by decide +kernel))
  have e5 : 26 = n29d5.length := by decide +kernel
  have f6 := S n29cfg (nx := n29x5) q5 e5 rfl
  have q6 : L n29T 6 n29d6 := (f6 n29d6 (Y n29h 70 128 [0x86b0fb399f5ad8e3f76773444924d9318c6318c632c933cc72a2648ca651189b318c6318c6318c626cc30ec9b78978c63189b1194d994996318ca166a16e,0xaaab9ca8eca8a4aaa99cf72aeb34cf338c9494a52294a550954db27792a3f24a8a10a4952a529294a49b63bb5ff3cdd6b87e111f3cfc478e8771fbf16d86,0x24a76fb4733284c131484dd4926781a4c74cb41c926bb1ae773d1cdfa063803cf3cfc4445bfe42df7f143bbf036b0bb1d55f846550a5535c2fb2154de55fe,0x14defd7df09876128944be79bbffe2291dcbb7789e4bb112a513fd912d4b626278a8a4f2619cce0640081539dc737403f26dbe4415151484c1b6dbddd87a84,0x4668b8664b8e15147f424da696ea4390e4390e7d921c8721d4509a7fa1c875002800df0ffffc4a25116db6dba0051b005ce6e910520a410c1b6db6e9e794,0xeee93750a1d77756908426ebaebaeab521084dddd1484ae]) (by decide +kernel))
  have e6 : 22 = n29d6.length := by decide +kernel
  have f7 := S n29cfg (nx := n29x6) q6 e6 rfl
  have q7 : L n29T 7 n29d7 := (f7 n29d7 (Y n29h 70 128 [0xfe42109abb2adbff61bf1111a7fc9ff73fff97fe3ff7ff63be01a01a0001abb2fda0001a411a410410db06f5b6db6db6dba36c1b6c37db6eb36cadb21b6db,0x1d75d7583b5dd4babdd4e76b400008382ebae000040903d2edb06db6fb6db62db6e946db0381b6f5b6fb36d2d95b6436db64d26ffc9feffffe2223a23bff1,0x11101111ff8fe0c1b4cd167dbfdb162e9fff3ffbff63fedb2ffc7fe9ff7749babafbfeaff5d75d75d75d75d7ebaf21084dddde97d75d75a6ea26eaffb9a8a5,0x4adb16db6f7775264992649b77779e79e79e79e79e79e79e5266933d6f75b699b6cf97cba6eea4dbbadbfbbaef6fd2f3cf3cf25e58dd0f3c00ffffff6bbf0,0x1694bddddffffffdfe9fff3ffaffff1111ddddffffcbc7fe4f3c26eeeffffefbdddf11110000ff87fffe00002223ffedb6db6db7db6dba36c1b7adb7f9b7db,0xb8dabf0edad775032ec71c671c71c5171c70a9c6a618e616bcdc2eb8e986f032edb4a5294a529679964a4a94a4a92a53d294fe387c70db663b3fffedf6d29,0xd12cccadccb2a94659659d659dffa67b2beeab57fbfb8c718e385638e158e38c71c639d8e39d96596586f9a613]) (by decide +kernel))
  have e7 : 10 = n29d7.length := by decide +kernel
  have f8 := S n29cfg (nx := n29x7) q7 e7 rfl
  have q8 : L n29T 8 n29d8 := (f8 n29d8 (U 128 73 [0x60c183060c1835eb5ab3040810204081020408102060c18362b000060b9a320408102]) (by decide +kernel))
  exact lowSearch n29B q8 (by decide +kernel)
def n30T := 0x25a025a025a025a
def n30R : List Nat := [0,1,2,3]
def n30E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11)]
theorem n30B : Bp n30T n30R n30E := by decide +kernel
def n30z0 : List SliceD := [(0x9999,4,[1,2,3],false),(0x6666,4,[1,3,2],false),(0xaa55,4,[2,1,3],false),(0x3333,4,[0,3,2],false),(0xcccc,4,[0,2,3],false),(0xff0,4,[0,1,3],false),(0x33,3,[0,2],false)]
def n30Z : List SliceD := n30z0
set_option maxHeartbeats 0 in
theorem n30Z_ok : GoodSlices n30R n30T n30Z :=
  (show GoodSlices n30R n30T n30z0 from zM (m := 0x6422) n2B n2L (by decide +kernel) (zM (m := 0x4632) n3B n3L (by decide +kernel) (zM (m := 0x6246) n3B n3L (by decide +kernel) (zM (m := 0x4602) n3B n3L (by decide +kernel) (zM (m := 0x6412) n2B n2L (by decide +kernel) (zM (m := 0x6743) n3B n3L (by decide +kernel) (zM (m := 0x402) n1B n1L (by decide +kernel) (zNil))))))))
def n30C := (BC (C 7 33554432 20 [0x60000028000010000006000002000000800000000000]))
def n30X := cutIndex n30Z n30C
def n30t : Tabs := (n30C.flatten.map (mkCut true n30Z),[],[[]],[1,3,4,6,9],[0,2,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n30tp : TabsP true n30R n30T n30t :=
  mkTabsP (cutsGood n30Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n30cfg : Cf n30R n30T n30E n30t 7 5 11 n30X := mkDagCfgOf n30B n30tp (cutIndex_flat _ _) (by decide +kernel)
def n30h : Code := (J (V 3) (V 11))
def n30d3 := F Wd 591 (Y Hw 607 1024 [0x70fd1bb])
def n30x3 := (B n30d3)
def n30d4 := F Wd 591 (Y Hw 607 1024 [0x779438fc871d6fc873e8fc871bb])
def n30x4 := (B n30d4)
def n30d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n30L : Lo n30R n30T 6 := by
  have f3 := S n30cfg (nx := B []) (nl := 0) (Z n30T 2) rfl rfl
  have q3 : L n30T 3 n30d3 := (f3 n30d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n30d3.length := by decide +kernel
  have f4 := S n30cfg (nx := n30x3) q3 e3 rfl
  have q4 : L n30T 4 n30d4 := (f4 n30d4 (U 16 128 [0x56136230731703]) (by decide +kernel))
  have e4 : 4 = n30d4.length := by decide +kernel
  have f5 := S n30cfg (nx := n30x4) q4 e4 rfl
  have q5 : L n30T 5 n30d5 := (f5 n30d5 (Y n30h 11 16 [0x5ad6b5a0091ad6b62facc10]) (by decide +kernel))
  exact lowSearch n30B q5 (by decide +kernel)
def n31T := 0x676067606760676
def n31R : List Nat := [0,1,2,3]
def n31E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n31B : Bp n31T n31R n31E := by decide +kernel
def n31z0 : List SliceD := [(0xc3c3,4,[0,3,2],false),(0xcc33,4,[0,2,3],false),(0x33cc,4,[0,2,3],false),(0xf00f,4,[0,1,3],false),(0xff0,4,[0,3,1],true),(0x5555,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0xf,3,[0,1],false)]
def n31Z : List SliceD := n31z0
set_option maxHeartbeats 0 in
theorem n31Z_ok : GoodSlices n31R n31T n31Z :=
  (show GoodSlices n31R n31T n31z0 from zM (m := 0x4662) n3B n3L (by decide +kernel) (zM (m := 0x6462) n8B n8L (by decide +kernel) (zM (m := 0x6473) n3B n3L (by decide +kernel) (zM (m := 0x6642) n2B n2L (by decide +kernel) (zM (m := 0x5472) n3B n3L (by decide +kernel) (zM (m := 0x6420) n4B n4L (by decide +kernel) (zM (m := 0x6402) n4B n4L (by decide +kernel) (zM (m := 0x42) n1B n1L (by decide +kernel) (zNil)))))))))
def n31C := (BC (C 8 33554432 20 [0xe0000060000028000010000006000002000000800000000000]))
def n31X := cutIndex n31Z n31C
def n31t : Tabs := (n31C.flatten.map (mkCut true n31Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n31tp : TabsP true n31R n31T n31t :=
  mkTabsP (cutsGood n31Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n31cfg : Cf n31R n31T n31E n31t 8 7 9 n31X := mkDagCfgOf n31B n31tp (cutIndex_flat _ _) (by decide +kernel)
def n31d4 := F Wd 591 (Y Hw 607 1024 [0xe491c])
def n31x4 := (B n31d4)
def n31d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n31L : Lo n31R n31T 6 := by
  have f4 := S n31cfg (nx := B []) (nl := 0) (Z n31T 3) rfl rfl
  have q4 : L n31T 4 n31d4 := (f4 n31d4 (U 16 128 [0x5]) (by decide +kernel))
  have e4 : 1 = n31d4.length := by decide +kernel
  have f5 := S n31cfg (nx := n31x4) q4 e4 rfl
  have q5 : L n31T 5 n31d5 := (f5 n31d5 (U 16 128 [0x33344411220076757575756585]) (by decide +kernel))
  exact lowSearch n31B q5 (by decide +kernel)
def n32T := 0x3dc03dc03dc03dc
def n32R : List Nat := [0,1,2,3]
def n32E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,0,8)]
theorem n32B : Bp n32T n32R n32E := by decide +kernel
def n32z0 : List SliceD := [(0x5555,4,[1,2,3],false),(0xaaaa,4,[1,2,3],false),(0x3333,4,[2,0,3],false),(0xff0,4,[1,0,3],true),(0x505,3,[1,3],false)]
def n32Z : List SliceD := n32z0
set_option maxHeartbeats 0 in
theorem n32Z_ok : GoodSlices n32R n32T n32Z :=
  (show GoodSlices n32R n32T n32z0 from zM (m := 0x6420) n8B n8L (by decide +kernel) (zM (m := 0x6421) n3B n3L (by decide +kernel) (zM (m := 0x7304) n3B n3L (by decide +kernel) (zM (m := 0x7625) n3B n3L (by decide +kernel) (zM (m := 0x4020) n1B n1L (by decide +kernel) (zNil))))))
def n32C := (BC (C 5 33554432 20 [0x10000006000002000000800000000000]))
def n32X := cutIndex n32Z n32C
def n32t : Tabs := (n32C.flatten.map (mkCut true n32Z),[],[],[2,3,4,6,7,8,9],[0,1,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n32tp : TabsP true n32R n32T n32t :=
  mkTabsP (cutsGood n32Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n32cfg : Cf n32R n32T n32E n32t 5 7 9 n32X := mkDagCfgOf n32B n32tp (cutIndex_flat _ _) (by decide +kernel)
def n32d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n32L : Lo n32R n32T 6 := by
  have f5 := S n32cfg (nx := B []) (nl := 0) (Z n32T 4) rfl rfl
  have q5 : L n32T 5 n32d5 := (f5 n32d5 (U 8 170 [0x91b492492480040200000080]) (by decide +kernel))
  exact lowSearch n32B q5 (by decide +kernel)
def n34T := 0x3ae03ae03ae03ae
def n34R : List Nat := [0,1,2,3]
def n34E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n34B : Bp n34T n34R n34E := by decide +kernel
def n34z0 : List SliceD := [(0x5555,4,[1,3,2],false),(0x6666,4,[1,2,3],false),(0xf0f,4,[1,0,3],true),(0x3333,3,[0,3,2],false),(0x505,3,[1,3],false)]
def n34Z : List SliceD := n34z0
set_option maxHeartbeats 0 in
theorem n34Z_ok : GoodSlices n34R n34T n34Z :=
  (show GoodSlices n34R n34T n34z0 from zM (m := 0x4620) n2B n2L (by decide +kernel) (zM (m := 0x6532) n0B n0L (by decide +kernel) (zM (m := 0x7024) n3B n3L (by decide +kernel) (zM (m := 0x4602) n4B n4L (by decide +kernel) (zM (m := 0x4020) n1B n1L (by decide +kernel) (zNil))))))
def n34C := (BC (C 5 33554432 20 [0x10000006000002000000800000000000]))
def n34X := cutIndex n34Z n34C
def n34t : Tabs := (n34C.flatten.map (mkCut true n34Z),[],[[]],[1,2,3,5,7,8,9],[0,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n34tp : TabsP true n34R n34T n34t :=
  mkTabsP (cutsGood n34Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n34cfg : Cf n34R n34T n34E n34t 5 7 9 n34X := mkDagCfgOf n34B n34tp (cutIndex_flat _ _) (by decide +kernel)
def n34h : Code := (J (V 0) (V 8))
def n34d3 := F Wd 591 (Y Hw 607 1024 [0x1c38230])
def n34x3 := (B n34d3)
def n34d4 := F Wd 591 (Y Hw 607 1024 [0x26f2179de438fc87339])
def n34x4 := (B n34d4)
def n34d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n34L : Lo n34R n34T 6 := by
  have f3 := S n34cfg (nx := B []) (nl := 0) (Z n34T 2) rfl rfl
  have q3 : L n34T 3 n34d3 := (f3 n34d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n34d3.length := by decide +kernel
  have f4 := S n34cfg (nx := n34x3) q3 e3 rfl
  have q4 : L n34T 4 n34d4 := (f4 n34d4 (U 16 128 [0x445201]) (by decide +kernel))
  have e4 : 3 = n34d4.length := by decide +kernel
  have f5 := S n34cfg (nx := n34x4) q4 e4 rfl
  have q5 : L n34T 5 n34d5 := (f5 n34d5 (Y n34h 8 16 [0x1294a559da7294a52943c00]) (by decide +kernel))
  exact lowSearch n34B q5 (by decide +kernel)
def n35T := 0x1ae01ae01ae01ae
def n35R : List Nat := [0,1,2,3]
def n35E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8)]
theorem n35B : Bp n35T n35R n35E := by decide +kernel
def n35z0 : List SliceD := [(0x5555,4,[1,3,2],false),(0x3333,4,[0,2,3],false),(0xf0f,4,[0,1,3],false)]
def n35Z : List SliceD := n35z0
set_option maxHeartbeats 0 in
theorem n35Z_ok : GoodSlices n35R n35T n35Z :=
  (show GoodSlices n35R n35T n35z0 from zM (m := 0x4620) n2B n2L (by decide +kernel) (zM (m := 0x6402) n3B n3L (by decide +kernel) (zM (m := 0x6042) n8B n8L (by decide +kernel) (zNil))))
def n35C := (BC (C 3 16777216 21 [0x800000400000000000]))
def n35X := cutIndex n35Z n35C
def n35t : Tabs := (n35C.flatten.map (mkCut true n35Z),[],[],[1,2,3,5,7,8],[0,4,6,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n35tp : TabsP true n35R n35T n35t :=
  mkTabsP (cutsGood n35Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n35cfg : Cf n35R n35T n35E n35t 3 6 10 n35X := mkDagCfgOf n35B n35tp (cutIndex_flat _ _) (by decide +kernel)
def n35d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n35L : Lo n35R n35T 6 := by
  have f5 := S n35cfg (nx := B []) (nl := 0) (Z n35T 4) rfl rfl
  have q5 : L n35T 5 n35d5 := (f5 n35d5 (U 4 256 [0xaa5556500000000]) (by decide +kernel))
  exact lowSearch n35B q5 (by decide +kernel)
def n36T := 0x2ae02ae02ae02ae
def n36R : List Nat := [0,1,2,3]
def n36E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n36B : Bp n36T n36R n36E := by decide +kernel
def n36z0 : List SliceD := [(0xf0f,3,[0,1,3],false)]
def n36Z : List SliceD := n36z0
set_option maxHeartbeats 0 in
theorem n36Z_ok : GoodSlices n36R n36T n36Z :=
  (show GoodSlices n36R n36T n36z0 from zM (m := 0x6042) n4B n4L (by decide +kernel) (zNil))
def n36C := (BC (C 1 2 512 [0x0]))
def n36X := cutIndex n36Z n36C
def n36t : Tabs := (n36C.flatten.map (mkCut true n36Z),[],[],[1,2,3,5,7,9],[0,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n36tp : TabsP true n36R n36T n36t :=
  mkTabsP (cutsGood n36Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n36cfg : Cf n36R n36T n36E n36t 1 6 10 n36X := mkDagCfgOf n36B n36tp (cutIndex_flat _ _) (by decide +kernel)
def n36d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n36L : Lo n36R n36T 5 := by
  have f4 := S n36cfg (nx := B []) (nl := 0) (Z n36T 3) rfl rfl
  have q4 : L n36T 4 n36d4 := (f4 n36d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n36B q4 (by decide +kernel)
def n37T := 0x6ee06ee06ee06ee
def n37R : List Nat := [0,1,2,3]
def n37E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem n37B : Bp n37T n37R n37E := by decide +kernel
def n37z0 : List SliceD := [(0xf0f,4,[0,3,1],true)]
def n37Z : List SliceD := n37z0
set_option maxHeartbeats 0 in
theorem n37Z_ok : GoodSlices n37R n37T n37Z :=
  (show GoodSlices n37R n37T n37z0 from zM (m := 0x5063) n3B n3L (by decide +kernel) (zNil))
def n37C := (BC (C 1 2 512 [0x0]))
def n37X := cutIndex n37Z n37C
def n37t : Tabs := (n37C.flatten.map (mkCut true n37Z),[],[],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n37tp : TabsP true n37R n37T n37t :=
  mkTabsP (cutsGood n37Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n37cfg : Cf n37R n37T n37E n37t 1 8 8 n37X := mkDagCfgOf n37B n37tp (cutIndex_flat _ _) (by decide +kernel)
def n37d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n37L : Lo n37R n37T 5 := by
  have f4 := S n37cfg (nx := B []) (nl := 0) (Z n37T 3) rfl rfl
  have q4 : L n37T 4 n37d4 := (f4 n37d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n37B q4 (by decide +kernel)
def n38T := 0x3ce03ce03ce03ce
def n38R : List Nat := [0,1,2,3]
def n38E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem n38B : Bp n38T n38R n38E := by decide +kernel
def n38z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n38Z : List SliceD := n38z0
set_option maxHeartbeats 0 in
theorem n38Z_ok : GoodSlices n38R n38T n38Z :=
  (show GoodSlices n38R n38T n38z0 from zM (m := 0x6420) n3B n3L (by decide +kernel) (zNil))
def n38C := (BC (C 1 2 512 [0x0]))
def n38X := cutIndex n38Z n38C
def n38t : Tabs := (n38C.flatten.map (mkCut true n38Z),[],[],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n38tp : TabsP true n38R n38T n38t :=
  mkTabsP (cutsGood n38Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n38cfg : Cf n38R n38T n38E n38t 1 7 9 n38X := mkDagCfgOf n38B n38tp (cutIndex_flat _ _) (by decide +kernel)
def n38d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n38L : Lo n38R n38T 5 := by
  have f4 := S n38cfg (nx := B []) (nl := 0) (Z n38T 3) rfl rfl
  have q4 : L n38T 4 n38d4 := (f4 n38d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n38B q4 (by decide +kernel)
def n39T := 0x1e001e001e001e
def n39R : List Nat := [0,1,2,3]
def n39E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
theorem n39B : Bp n39T n39R n39E := by decide +kernel
def n39z0 : List SliceD := [(0x5555,4,[1,2,3],false)]
def n39Z : List SliceD := n39z0
set_option maxHeartbeats 0 in
theorem n39Z_ok : GoodSlices n39R n39T n39Z :=
  (show GoodSlices n39R n39T n39z0 from zM (m := 0x6420) n2B n2L (by decide +kernel) (zNil))
def n39C := (BC (C 1 2 512 [0x0]))
def n39X := cutIndex n39Z n39C
def n39t : Tabs := (n39C.flatten.map (mkCut true n39Z),[],[],[1,2,3,4],[0,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n39tp : TabsP true n39R n39T n39t :=
  mkTabsP (cutsGood n39Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n39cfg : Cf n39R n39T n39E n39t 1 4 12 n39X := mkDagCfgOf n39B n39tp (cutIndex_flat _ _) (by decide +kernel)
def n39d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n39L : Lo n39R n39T 5 := by
  have f4 := S n39cfg (nx := B []) (nl := 0) (Z n39T 3) rfl rfl
  have q4 : L n39T 4 n39d4 := (f4 n39d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n39B q4 (by decide +kernel)
def n40T := 0xaee0aee0aee0aee
def n40R : List Nat := [0,1,2,3]
def n40E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem n40B : Bp n40T n40R n40E := by decide +kernel
def n40Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n40Z_ok : GoodSlices n40R n40T n40Z :=
  zNil
def n40C := (BC [])
def n40X := cutIndex n40Z n40C
def n40t : Tabs := (n40C.flatten.map (mkCut true n40Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n40tp : TabsP true n40R n40T n40t :=
  mkTabsP (cutsGood n40Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n40cfg : Cf n40R n40T n40E n40t 0 8 8 n40X := mkDagCfgOf n40B n40tp (cutIndex_flat _ _) (by decide +kernel)
def n40d3 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n40L : Lo n40R n40T 4 := by
  have f3 := S n40cfg (nx := B []) (nl := 0) (Z n40T 2) rfl rfl
  have q3 : L n40T 3 n40d3 := (f3 n40d3 (U 2 512 []) (by decide +kernel))
  exact lowSearch n40B q3 (by decide +kernel)
def n41T := 0x1b3f2a001b3f2a
def n41R : List Nat := [0,1,2,3,4]
def n41E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
theorem n41B : Bp n41T n41R n41E := by decide +kernel
def n41z0 : List SliceD := [(0xa5a5a5a5,7,[3,2,1,4],false),(0xf0ff0f0,7,[3,4,0,1],false),(0x55555555,6,[3,2,4,1],false),(0xaaaa5555,6,[3,1,4,2],false),(0x33333333,6,[2,3,0,4],true),(0x3333cccc,6,[4,0,3,2],false),(0xff00ff,6,[2,4,1,0],false),(0xaaaaaaaa,4,[2,1,3,4],false)]
def n41z1 : List SliceD := [(0xcccccccc,4,[0,3,4,2],false),(0x44114411,4,[3,2,4],false),(0x11114444,4,[3,2,4],false),(0x88228822,4,[2,3,4],false),(0x22221111,4,[3,2,4],false),(0x88884444,4,[3,4,2],false),(0x5050505,4,[3,1,4],false),(0x50505050,4,[3,4,1],false)]
def n41z2 : List SliceD := [(0x5500550,4,[3,1,4],false),(0xa500a5,4,[2,4,1],false),(0x30303030,4,[0,3,4],false),(0x330033,4,[0,2,4],true),(0xf000f0,4,[0,4,1],false),(0xc0c0c0c,3,[0,3,4],false),(0xff0000,3,[1,0,2],false),(0x1010101,3,[3,4],false)]
def n41Z : List SliceD := (n41z0 ++ (n41z1 ++ n41z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41Z_ok : GoodSlices n41R n41T n41Z :=
  (zAppend (show GoodSlices n41R n41T n41z0 from zM (m := 0x82464) n21B n21L (by decide +kernel) (zM (m := 0x53487) n5B n5L (by decide +kernel) (zM (m := 0x62480) n30B n30L (by decide +kernel) (zM (m := 0x62846) n30B n30L (by decide +kernel) (zM (m := 0x94306) n32B n32L (by decide +kernel) (zM (m := 0x26834) n22B n22L (by decide +kernel) (zM (m := 0x50369) n34B n34L (by decide +kernel) (zM (m := 0x86351) n40B n40L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n41R n41T n41z1 from zM (m := 0x64812) n28B n28L (by decide +kernel) (zM (m := 0x73430) n3B n3L (by decide +kernel) (zM (m := 0x73460) n3B n3L (by decide +kernel) (zM (m := 0x65351) n0B n0L (by decide +kernel) (zM (m := 0x62406) n3B n3L (by decide +kernel) (zM (m := 0x42614) n2B n2L (by decide +kernel) (zM (m := 0x62040) n3B n3L (by decide +kernel) (zM (m := 0x42160) n2B n2L (by decide +kernel) (zNil))))))))) (show GoodSlices n41R n41T n41z2 from zM (m := 0x62340) n3B n3L (by decide +kernel) (zM (m := 0x40262) n2B n2L (by decide +kernel) (zM (m := 0x64102) n8B n8L (by decide +kernel) (zM (m := 0x60503) n3B n3L (by decide +kernel) (zM (m := 0x40162) n2B n2L (by decide +kernel) (zM (m := 0x64012) n4B n4L (by decide +kernel) (zM (m := 0x10634) n4B n4L (by decide +kernel) (zM (m := 0x42000) n1B n1L (by decide +kernel) (zNil)))))))))))
def n41C := (IC 32 (IC 16 (BC (C 16 134217728 18 [0x7800000e000001a0000030000005800000a000001200000200000038000006000000a000001000000180000020000002000000000000])) (BC (C 16 134217728 18 [0x12000806400190480021990006032000cc040018c080030820216302000437000002c000005400000a00000130000024000004000000]))) (IC 16 (BC (C 16 134217728 18 [0x411c4208194845021218208c21340c68c68119822800229a045633408ac06818dae3021231a063698c08a8324000842800208900042])) (BC (C 4 134217728 18 [0xa0004614000844800208602341]))))
def n41X := cutIndex n41Z n41C
def n41t : Tabs := (n41C.flatten.map (mkCut true n41Z),[],[[]],[1,3,5,8,9,10,11,12,13,16,17,19,20],[0,2,4,6,7,14,15,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41tp : TabsP true n41R n41T n41t :=
  mkTabsP (cutsGood n41Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41cfg : Cf n41R n41T n41E n41t 52 13 19 n41X := mkDagCfgOf n41B n41tp (cutIndex_flat _ _) (by decide +kernel)
def n41h : Code := (J (J (V 14) (V 18)) (J (J (J (J (V 19) (J (V 8) (J (V 27) (V 49)))) (V 22)) (J (V 21) (J (J (V 2) (J (V 28) (V 34))) (J (J (V 38) (V 29)) (J (V 17) (V 6)))))) (J (V 139) (J (V 7) (V 15)))))
def n41d3 := F Wd 591 (Y Hw 607 1024 [0x1b1b017cdbe8d632ac1e3f0368c20fa3581d17f1d21f45f4c18])
def n41x3 := (B n41d3)
def n41d4 := F Wd 591 (Y Hw 607 1024 [0x443302a07d37dd89ce1f45f36317cdbbea6b4036866ddfeec6746b0436ef88e888e033135bc7e06d09421e6ddf5359c81e6fbb11f7638336241c0cc4d61a0,0x137060eec5f777627d87d5b368c20fa6f776d287d3785960fa2f9bcc987d3784e90f9fd1ac0e8be6f4e8bfb2772722380cc3e8be6d772f36efa1d37dd8ce9b,0xd5b17cdcec6a0945f37a745f366e09d17cdc4813e8d60de24c3e8be6f4041f45f37bbb7d37956133840fc0da9d])
def n41x4 := (B n41d4)
def n41d5_0 := F Wd 591 (Y Hw 607 1024 [0x2fab66d0ce9b43359421f4dbbf94ebbf961c81f4da19acb80fab66d0e9bddd8ceeeec7266f211e4389cce9bc23b8703313368466fda1c9ac340fab66c6f4,0x1a358364becdbbe874d929b5dd8e9b49199b77d9a8786693c1129beec72750e1e2274da12084e9b429cce9b422389d3685bf9d3623a6c7033135bee438c20,0xd3790b481f46b06f29d2786593a6f24e5bf7d37bbb16543e8d6093fa6c94dbbf8675dfc393a6f0a733acd3784770e08e0330fa6d0ce9b4382a07d3684a20f,0x345f2517cd928beefe53a7789313ab28c875dfddd8cee427d8c7d3794e9bc84c20fa6f211f43cdbbf90e9bddd8a72fa6f77633a6f24e4470f])
def n41d5_1 := F Wd 591 (Y Hw 607 1024 [0x2ef8e9b43c0e9b5880e8becd5a01b2536b28253719024fcdbbf94e9bc4989c8c3dcfe9b2536efeeee74de4a509d3793cc274de4f289d3793c805f4de427d8,0x67f46b04a2f9b1d17cdbbf93e7f4de4979c22ad928fc0d8ead9b])
def n41d5 := (n41d5_0 ++ n41d5_1)
def n41x5 := (I 64 (B n41d5_0) (B n41d5_1))
def n41d6_0 := F Wd 591 (Y Hw 607 1024 [0xb34da25c92393b90e10427721c4e67721c6fe6b7cfee433b90a722507d3790cee439359421f721c9dc8726b2e03e9bc8677dd3790e0681f4de433ab7872f4,0x7dd37ee93c3211dc84fa189cbe9bc8677dd3790e08e1f4de433a7790debb90e4ee589cb7efa6f0ceb34de1c0cc3ee1c97df721c1503ee4385107d36866f5d,0x11d37bbb1bd77248ee4a501dc8ce033b909f4277213e063deb7fb90e1e21f721c19c3e9bc866f5dc870820f7adfee4386087ab7fb90e0fa1f4de4337adfd5d,0x4e1159a3f0668d619574ed99fd36cdf74dbbecd43c3349e0cd5886437aee50301dc498])
def n41d6_1 := F Wd 591 (Y Hw 607 1024 [0xd5b3633847b9ffb5759a358364a6ddfca74de1d3797773a6f248be7f4ef29cfee499dd0a81c])
def n41d6 := (n41d6_0 ++ n41d6_1)
def n41x6 := (I 64 (B n41d6_0) (B n41d6_1))
def n41d7 := F Wd 591 (Y Hw 607 1024 [0xd3790bdebf73ff6aeb356d9a76cd378973425de50ee491c7dc870820fb90e272fb90e37efb90e0b41f721c9adf721c13c3ee422507dc872f4])
def n41x7 := (B n41d7)
def n41d8 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n41L : Lo n41R n41T 9 := by
  have f3 := S n41cfg (nx := B []) (nl := 0) (Z n41T 2) rfl rfl
  have q3 : L n41T 3 n41d3 := (f3 n41d3 (U 256 64 [0x23]) (by decide +kernel))
  have e3 : 6 = n41d3.length := by decide +kernel
  have f4 := S n41cfg (nx := n41x3) q3 e3 rfl
  have q4 : L n41T 4 n41d4 := (f4 n41d4 (U 256 64 [0x1634391636163529380f3737362338161625162d0e]) (by decide +kernel))
  have e4 : 39 = n41d4.length := by decide +kernel
  have f5 := S n41cfg (nx := n41x4) q4 e4 rfl
  have q5 : L n41T 5 n41d5 := (A (f5 n41d5_0 (Y n41h 139 256 [0xed535676ce99e35a1084e9df3c3460f1cb3cf5ba3cc618438732c391a2c6786ed686cc5b39ab3be68dc3a6acdda96b1e6aaa68cd9a96b2d6aabea1e7820ca,0xbc9ddbb4db2f2e74544684d0dd507fa83bbbd57fa9f308c33c6b2ab2031f70aa76cf59c33f6ab46ecf5842b56817b5061ffbaa118725ae8d982c30c211d3,0xc8a35b3baababbaa739e2a69edcec8cdd61cedfaf2f6b4f19237247b525b9d799247b76a133a50d25a93f73b61dda90e51db9d2b68cce99d467b4e9d0e923,0x514425ac347628c25c1ad565655666557c46]) (by decide +kernel)) (f5 n41d5_1 (Y n41h 139 256 [0xa8b2063efd7fe5bef2c7b76fed07d9f2d3770a77ffa00953787ce65865e2c320e883965a23a55004a602acaab55416b4b9a6b9436b49da630f58b654da7b,0x561d2aad25a0356612d5d84b09696d51a435368ad69c7ec25ab387a4f8a2fc4e77f9cb]) (by decide +kernel)))
  have e5 : 87 = n41d5.length := by decide +kernel
  have f6 := S n41cfg (nx := n41x5) q5 e5 rfl
  have q6 : L n41T 6 n41d6 := (A (f6 n41d6_0 (Y n41h 139 256 [0x150d3563fc95d5c6ad5554e9aa90320640c81af179402071fe4a8c103a947736670cf1bb9031f7050aa0a0040346a78fcc728209a9044dea0b20068d4f3caa,0x19a64915ddd09b1bb75dd8a1b1e6eef06d8b8bb1dc3ee4eeee42775c79a731a612a546aa913fc94770fdd2c9ae5775376aaaa40c819cb3d6a7ccedabb8f35a,0x294eeadda18774376baa0ea0baa7f97509a85d08d3506aef32294e4e634c23c57525c9ae96a91da30f54aaaaf5f3c525565aaa452569a6a66969aaa8ff259,0x376edd566b760b8b9fe48ad5d5bb575099bb55536a8c2aa60d1984618549a8b4972c90e55723b83546aa1352eaf87d4c1c7ed6a4b6b551ab5366a9ed15a63,0x1fffffff0efb8e70dd75a2b082cb7797f7f3a74eff8747f7f00ffff3afe1084333333332e38fe05c71cffffffff03ffc77296aa5872bbaaaa53fcaa1dc555,0xa3332ab35ebe8fb9cb75e68cc274213bffeb8f6afbdab6d69bb037da74213a1f0fad084eff87ce843e10f84e84ebd97b2764275c70ef8171fc7ae7fff879d,0x1a7a9d9aab2baaa3fc9e946aa99a7831aaa3547f93d554b2e6799eaa47710486274c8ea8b68a6d1caadb15423557d4d34ab57d535233d14a99962748b1b9ff,0x332d4dde0a442dc7f8ef3bc76da5a4baa9b6ed5c6d0edb4b333989d4e8ddd95d51fe4b5274c35cf651a5b5bba23b9548ca14c794874cb6d69eddaceedacce,0x3c58945778c3f93a3717579797289c29c3f93cceeaeee94d883bb1f0a62c5de98b1836c5e1763b87dc9de1c39031961a5aa5a46a46aaaa3fc94771de55559,0x10001c71d5e4232ca20b68c7f88cca2ef2f0de79deaaaa8ff5f055a96a71c9190a7330522378f72979e65de65dde0abbc63dc9179eedd77ba96f8b896d8f17,0x78c1b63c6aaa4d752379e4b554c6e71cabfe5508805a659000826a0beaaaa000000ae55665665c1ca800000f8c000001cf1bb734c6b43dc0977971c5a2d0,0xf8f6645c72687775c798f322f3c0d61ad1901ce6dc5a30fb1f6a3ee1f643ce07d8f3772069ec975b739c9bbc40fb284e6c5eef9e2323310d7c578dc65e371,0x2e40deeaafbf8e380add19e79f8bf1e2ffe10917affca5f0f5ea3237bdff71cff8561f757036f7bf8e394c8bd3554bd233ceaeded435abba]) (by decide +kernel)) (f6 n41d6_1 (Y n41h 139 256 [0x19aaaa99ea03eee2ec7a1dbd4454b54b52d554aae0d65eacf646aa910926510911999946651249877334108421fffffef65ec86433fffffee38fe05c71c71c,0x605ce7adde5a935ab56ad5a030b1ed810856ad05dad1a1cbd39676ef2b56ad5a4c8a2d68040810838b5680bb5a042c53ca034d2026429941c4f5fddef757,0x10f1c77ff6a73ceaf00e955d2f3c17f1c5db8c0df6bbdb68a6f3d4c8e755762eaaa6d518f31e63cc7d8fb07d91b0f3979bcbf3c1e708da5beb65720ba25c43,0xdf6db6c57d3abb17757566eaabc7885fc7176e3bac336c6ed6e79ea7577f6afad61ad552d54c15f3df1a9b557dbd3b6acb5514e81d8cf3ceeaeacdd679e55,0x3ffff0afd0d9f386708c0f37fcd19fe55fe78bb36db6f]) (by decide +kernel)))
  have e6 : 76 = n41d6.length := by decide +kernel
  have f7 := S n41cfg (nx := n41x6) q6 e6 rfl
  have q7 : L n41T 7 n41d7 := (f7 n41d7 (Y n41h 139 256 [0x1aa8a28020fa40104100207d0aa824a0000fb7dbcf23ec7ae3e75517c6869f4d34020d95554058000068c25565665400000356000001e100d4c80202480000,0x1ff0fb488fed0554cddf7ec80e5aa8fdc1905dd5bbf6fb7515fd437f61a774376ba84eabea23fa2f87d4337474ce5b235a2e81b3b6c4d4bbf6fb0010882a69,0x1935c010498e699a9939d141401027b2002027a03d0281e9557800000421080b0ff0f3c7af65ebd90c864fff7a79e7f81f003cf00bffc3f7fffdffef7ef0ff,0x1036ecac0dce681b3501d2bba7af65ebd9a5ec08e815a355498e6904706b956731eb9586aae9999a66aa8e9a2d6d51d13e8fbd241182b4490368b1b53649fb,0x24cceae6aa0bc8034348d1dd9b069215504482d8aeb63e78c4f035c86b96321ad89fe1a006cd034d1799a001a1a0131036ed8c0dcc401806cf7747e06fc29,0x9f5534d5400515e79781fbfc3fc0023e08421f03c080f20000009999999908f20000000800000012084e66779e47c06de6415bccd4cb8b7a0487f3fee00c9,0x176e6dad0dfdbefd80f3c4a692ffc3dc01b3b0fb1ff655737b945a83a716f5545f2f334d1f19a69551a68442ec340869468eecda0c1bfe7ffe7ea7ffebcf2,0x1a089ecf67bf5ff5f69ed15f5e79fe1fe1f6fa3fbfbff6008f8e9d40aeaaaa83219a2faaa7b553b3aaaaaa4e75506b9707344e2eaaaa9999aa036e6ecd9b9b,0x16f74ccc823a5d5cc023359dcdbcaaaabfe1ee1e79e78b2d69ce0ade9566ab2b2e0d4ff00d9a681b340d034d1f19a001a1a7f80bfff727ff6fb01e68cff2a,0xf15e37de3f7ec32f8878dc599d523b5a056b4b4b402c15fbd17d5a182b25ebd57ab34bd8158234415a3408ea0473b3a9a65f60ac5056a486b5598f9cbeb,0x26ac242d2d845d85e5bc3fb7d7f7f65873eb949cf6eaa4f706a911fdfa88fed7daf08bea34b0aa993befd96dae3a056b4aee5aa935c1981b0b38b9b538aeb,0x9e3386fcde9a2bfb7dfb1a69a1]) (by decide +kernel))
  have e7 : 18 = n41d7.length := by decide +kernel
  have f8 := S n41cfg (nx := n41x7) q7 e7 rfl
  have q8 : L n41T 8 n41d8 := (f8 n41d8 (U 256 64 [0x3706440638340101063641063a0443040604400639043e043b024202063502453f0200023d0204023c02]) (by decide +kernel))
  exact lowSearch n41B q8 (by decide +kernel)
def n45T := 0x6f206f206f206f2
def n45R : List Nat := [0,1,2,3]
def n45E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem n45B : Bp n45T n45R n45E := by decide +kernel
def n45z0 : List SliceD := [(0x5555,4,[2,1,3],false),(0xcccc,4,[2,0,3],false),(0xf0f,4,[0,3,1],false),(0xaaaa,3,[1,2,3],false),(0x3333,3,[0,2,3],false),(0x4444,3,[2,3],false),(0xf00,3,[0,1],false)]
def n45Z : List SliceD := n45z0
set_option maxHeartbeats 0 in
theorem n45Z_ok : GoodSlices n45R n45T n45Z :=
  (show GoodSlices n45R n45T n45z0 from zM (m := 0x6250) n3B n3L (by decide +kernel) (zM (m := 0x6214) n3B n3L (by decide +kernel) (zM (m := 0x5062) n3B n3L (by decide +kernel) (zM (m := 0x6431) n4B n4L (by decide +kernel) (zM (m := 0x6402) n4B n4L (by decide +kernel) (zM (m := 0x4210) n1B n1L (by decide +kernel) (zM (m := 0x1042) n1B n1L (by decide +kernel) (zNil))))))))
def n45C := (BC (C 7 33554432 20 [0x60000028000010000006000002000000800000000000]))
def n45X := cutIndex n45Z n45C
def n45t : Tabs := (n45C.flatten.map (mkCut true n45Z),[],[[]],[1,4,5,6,7,9,10],[0,2,3,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n45tp : TabsP true n45R n45T n45t :=
  mkTabsP (cutsGood n45Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n45cfg : Cf n45R n45T n45E n45t 7 7 9 n45X := mkDagCfgOf n45B n45tp (cutIndex_flat _ _) (by decide +kernel)
def n45h : Code := (J (J (J (V 5) (V 3)) (J (V 6) (J (V 15) (V 4)))) (J (J (V 1) (V 0)) (V 2)))
def n45d4 := F Wd 591 (Y Hw 607 1024 [0x1de509981f90b033df])
def n45x4 := (B n45d4)
def n45d5 := F Wd 591 (Y Hw 607 1024 [0xef285f9a29ef2867908b631f90e3b6fc8790e7befc85bb])
def n45x5 := (B n45d5)
def n45d6 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n45L : Lo n45R n45T 7 := by
  have f4 := S n45cfg (nx := B []) (nl := 0) (Z n45T 3) rfl rfl
  have q4 : L n45T 4 n45d4 := (f4 n45d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n45d4.length := by decide +kernel
  have f5 := S n45cfg (nx := n45x4) q4 e4 rfl
  have q5 : L n45T 5 n45d5 := (f5 n45d5 (Y n45h 15 16 [0x4ff9f000249fff8a2b987be597fbdf96548f13c49f967823d2ca9216cb6596f17c4cb3fd043ffd72ece39db8f1ef39ff89e5cbb3f64bfe001fff6db6f7b6d,0xc517fdf08212437ff9249]) (by decide +kernel))
  have e5 : 8 = n45d5.length := by decide +kernel
  have f6 := S n45cfg (nx := n45x5) q5 e5 rfl
  have q6 : L n45T 6 n45d6 := (f6 n45d6 (U 16 128 [0x6262161b298d12a060270ec25010]) (by decide +kernel))
  exact lowSearch n45B q6 (by decide +kernel)
def n46T := 0x2ee6ee002ee6ee
def n46R : List Nat := [0,1,2,3,4]
def n46E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,3,11),(4,6,22)]
theorem n46B : Bp n46T n46R n46E := by decide +kernel
def n46z0 : List SliceD := [(0x5a5a5a5a,6,[3,1,4,2],false),(0xaa55aa55,6,[3,2,1,4],false),(0xff00ff0,7,[0,1,3,4],false),(0xf0f00f0f,7,[0,1,3,4],false),(0xffff00,7,[2,4,1,0],true),(0xaaaaaaaa,5,[3,2,1,4],true),(0x3c3c3c3c,5,[0,2,4,3],false),(0xf0f0f0f,5,[0,1,4,3],false)]
def n46z1 : List SliceD := [(0xff00ff00,5,[2,0,1,4],false),(0xffff,5,[0,2,3,1],true),(0xcccccccc,4,[3,2,0,4],true),(0xf0f0f0f0,4,[0,1,3,4],false),(0xff00ff,4,[2,1,4,0],true),(0xffff0000,4,[0,1,2,3],false),(0x82824141,4,[2,3,4],false),(0x3c003c00,4,[0,2,4],false)]
def n46z2 : List SliceD := [(0x3c3c,4,[0,3,2],true),(0xff00,4,[0,2,1],true),(0x88888888,3,[3,2,4],false),(0xc300c3,3,[0,2,4],false)]
def n46Z : List SliceD := (n46z0 ++ (n46z1 ++ n46z2))
set_option maxHeartbeats 0 in
theorem n46Z_ok : GoodSlices n46R n46T n46Z :=
  (zAppend (show GoodSlices n46R n46T n46z0 from zM (m := 0x63859) n34B n34L (by decide +kernel) (zM (m := 0x83473) n22B n22L (by decide +kernel) (zM (m := 0x86742) n5B n5L (by decide +kernel) (zM (m := 0x86842) n5B n5L (by decide +kernel) (zM (m := 0x54278) n45B n45L (by decide +kernel) (zM (m := 0x92471) n36B n36L (by decide +kernel) (zM (m := 0x68542) n37B n37L (by decide +kernel) (zM (m := 0x68042) n37B n37L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n46R n46T n46z1 from zM (m := 0x81275) n17B n17L (by decide +kernel) (zM (m := 0x7483) n14B n14L (by decide +kernel) (zM (m := 0x92417) n19B n19L (by decide +kernel) (zM (m := 0x86142) n19B n19L (by decide +kernel) (zM (m := 0x70258) n18B n18L (by decide +kernel) (zM (m := 0x18642) n28B n28L (by decide +kernel) (zM (m := 0x64226) n3B n3L (by decide +kernel) (zM (m := 0x61453) n2B n2L (by decide +kernel) (zNil))))))))) (show GoodSlices n46R n46T n46z2 from zM (m := 0x5763) n3B n3L (by decide +kernel) (zM (m := 0x1463) n3B n3L (by decide +kernel) (zM (m := 0x63411) n4B n4L (by decide +kernel) (zM (m := 0x60442) n4B n4L (by decide +kernel) (zNil)))))))
def n46C := (IC 16 (BC (C 16 134217728 18 [0x7800000e000001a0000030000005800000a000001200000200000038000006000000a000001000000180000020000002000000000000])) (BC (C 4 134217728 18 [0x980000120000022000004000000])))
def n46X := cutIndex n46Z n46C
def n46t : Tabs := (n46C.flatten.map (mkCut true n46Z),[],[[]],[1,2,3,5,6,7,9,10,13,14,15,17,18,19,21],[0,4,8,11,12,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n46tp : TabsP true n46R n46T n46t :=
  mkTabsP (cutsGood n46Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n46cfg : Cf n46R n46T n46E n46t 20 15 17 n46X := mkDagCfgOf n46B n46tp (cutIndex_flat _ _) (by decide +kernel)
def n46h : Code := (J (J (J (V 11) (J (V 15) (V 7))) (V 10)) (J (V 37) (J (J (V 18) (V 6)) (J (V 12) (V 9)))))
def n46d5 := F Wd 591 (Y Hw 607 1024 [0x69b810cee42ef89dc84cb18fb90e3921f721c5043ee438d487dc8719c0fb908ae3a8fb870600f1d87bb872770e2823df7dc87a8ddbee1cf7d6b7dc87a8160,0x1b89c03b8d703])
def n46x5 := (B n46d5)
def n46d6 := F Wd 591 (Y Hw 607 1024 [0x67f712e6886772116c4ee18a63ee4382b87dc870680fb90e672fb90e751f712e439efbee438ddbee438b5bee438160])
def n46x6 := (B n46d6)
def n46d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n46L : Lo n46R n46T 8 := by
  have f5 := S n46cfg (nx := B []) (nl := 0) (Z n46T 4) rfl rfl
  have q5 : L n46T 5 n46d5 := (f5 n46d5 (Y n46h 37 64 [0xd553d473e2b93414169136bbf]) (by decide +kernel))
  have e5 : 17 = n46d5.length := by decide +kernel
  have f6 := S n46cfg (nx := n46x5) q5 e5 rfl
  have q6 : L n46T 6 n46d6 := (f6 n46d6 (Y n46h 37 64 [0x8abbbc033c1afb841576f20040cc030600b22be0d7dc028020686035ffaf4545554135fa7447c02ffdf4ccd4d7ce507fcfd14554457cdc1415f00c85a35ff,0x7cd4fdc1415f00b33a7217aabe359ecca91154702d4a266dab271d7c6b3c0b665468aa39135106559064934ce4d04d1134e8d043284d082eed7418183060c,0x1aae01a32179de4d4f735fac02d1c85ddc415d111241906492eeeeeeeeed86ecd04d051110e8eeeeeec85dc8485d351ddc15b457dcd7ddf00775a7057333a3,0x1bc864a899da61596557c8b51d1c6b7c93b0c2]) (by decide +kernel))
  have e6 : 13 = n46d6.length := by decide +kernel
  have f7 := S n46cfg (nx := n46x6) q6 e6 rfl
  have q7 : L n46T 7 n46d7 := (f7 n46d7 (U 64 85 [0x2442092470c908720725580968821e1d85df74725414904121c1d600715915b]) (by decide +kernel))
  exact lowSearch n46B q7 (by decide +kernel)
def n48T := 0x3c203c203c203c2
def n48R : List Nat := [0,1,2,3]
def n48E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
theorem n48B : Bp n48T n48R n48E := by decide +kernel
def n48z0 : List SliceD := [(0x5555,5,[1,2,3],false)]
def n48Z : List SliceD := n48z0
set_option maxHeartbeats 0 in
theorem n48Z_ok : GoodSlices n48R n48T n48Z :=
  (show GoodSlices n48R n48T n48z0 from zM (m := 0x6420) n7B n7L (by decide +kernel) (zNil))
def n48C := (BC (C 1 2 512 [0x0]))
def n48X := cutIndex n48Z n48C
def n48t : Tabs := (n48C.flatten.map (mkCut true n48Z),[],[],[1,6,7,8,9],[0,2,3,4,5,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n48tp : TabsP true n48R n48T n48t :=
  mkTabsP (cutsGood n48Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n48cfg : Cf n48R n48T n48E n48t 1 5 11 n48X := mkDagCfgOf n48B n48tp (cutIndex_flat _ _) (by decide +kernel)
def n48d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n48L : Lo n48R n48T 6 := by
  have f5 := S n48cfg (nx := B []) (nl := 0) (Z n48T 4) rfl rfl
  have q5 : L n48T 5 n48d5 := (f5 n48d5 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n48B q5 (by decide +kernel)
def n49T := 0x18001800180018
def n49R : List Nat := [0,1,2,3]
def n49E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,3,11)]
theorem n49B : Bp n49T n49R n49E := by decide +kernel
def n49z0 : List SliceD := [(0xff,5,[0,1,2],false)]
def n49Z : List SliceD := n49z0
set_option maxHeartbeats 0 in
theorem n49Z_ok : GoodSlices n49R n49T n49Z :=
  (show GoodSlices n49R n49T n49z0 from zM (m := 0x642) n7B n7L (by decide +kernel) (zNil))
def n49C := (BC (C 1 2 512 [0x0]))
def n49X := cutIndex n49Z n49C
def n49t : Tabs := (n49C.flatten.map (mkCut true n49Z),[],[],[3,4],[0,1,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n49tp : TabsP true n49R n49T n49t :=
  mkTabsP (cutsGood n49Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n49cfg : Cf n49R n49T n49E n49t 1 2 14 n49X := mkDagCfgOf n49B n49tp (cutIndex_flat _ _) (by decide +kernel)
def n49d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n49L : Lo n49R n49T 6 := by
  have f5 := S n49cfg (nx := B []) (nl := 0) (Z n49T 4) rfl rfl
  have q5 : L n49T 5 n49d5 := (f5 n49d5 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n49B q5 (by decide +kernel)
def n50T := 0x666066606660666
def n50R : List Nat := [0,1,2,3]
def n50E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
theorem n50B : Bp n50T n50R n50E := by decide +kernel
def n50z0 : List SliceD := [(0xf0f0,4,[0,1,3],false)]
def n50Z : List SliceD := n50z0
set_option maxHeartbeats 0 in
theorem n50Z_ok : GoodSlices n50R n50T n50Z :=
  (show GoodSlices n50R n50T n50z0 from zM (m := 0x6142) n2B n2L (by decide +kernel) (zNil))
def n50C := (BC (C 1 2 512 [0x0]))
def n50X := cutIndex n50Z n50C
def n50t : Tabs := (n50C.flatten.map (mkCut true n50Z),[],[],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n50tp : TabsP true n50R n50T n50t :=
  mkTabsP (cutsGood n50Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n50cfg : Cf n50R n50T n50E n50t 1 6 10 n50X := mkDagCfgOf n50B n50tp (cutIndex_flat _ _) (by decide +kernel)
def n50d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n50L : Lo n50R n50T 5 := by
  have f4 := S n50cfg (nx := B []) (nl := 0) (Z n50T 3) rfl rfl
  have q4 : L n50T 4 n50d4 := (f4 n50d4 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n50B q4 (by decide +kernel)
def n51T := 0x7703000077030
def n51R : List Nat := [0,1,2,3,4]
def n51E : List (Nat × Nat × Nat) := [(0,14,15),(1,4,6),(2,0,4),(3,6,14),(4,0,16)]
theorem n51B : Bp n51T n51R n51E := by decide +kernel
def n51z0 : List SliceD := [(0x55555555,6,[1,2,4,3],false),(0xcccccccc,6,[2,3,4,0],false),(0xc3c3c3c3,6,[2,3,0,4],false),(0x3333cccc,6,[2,3,0,4],false),(0xff00ff,6,[2,0,4,1],false),(0xaaaaaaaa,5,[2,3,4,1],false),(0xf0ff0f0,5,[3,4,0,1],false),(0x5055050,4,[3,1,4],true)]
def n51z1 : List SliceD := [(0xc0cc0c0,4,[3,4,0],false)]
def n51Z : List SliceD := (n51z0 ++ n51z1)
set_option maxHeartbeats 0 in
theorem n51Z_ok : GoodSlices n51R n51T n51Z :=
  (zAppend (show GoodSlices n51R n51T n51z0 from zM (m := 0x68530) n48B n48L (by decide +kernel) (zM (m := 0x64218) n49B n49L (by decide +kernel) (zM (m := 0x95336) n23B n23L (by decide +kernel) (zM (m := 0x95386) n23B n23L (by decide +kernel) (zM (m := 0x70384) n30B n30L (by decide +kernel) (zM (m := 0x64281) n24B n24L (by decide +kernel) (zM (m := 0x53486) n37B n37L (by decide +kernel) (zM (m := 0x72650) n3B n3L (by decide +kernel) (zNil))))))))) (show GoodSlices n51R n51T n51z1 from zM (m := 0x42516) n2B n2L (by decide +kernel) (zNil)))
def n51C := (IC 16 (BC (C 16 67108864 19 [0x4810d085000424400109100041040011d100040040011a0000007000001800000500000100000030000008000001000000000000])) (BC (C 2 67108864 19 [0x140010d100043])))
def n51X := cutIndex n51Z n51C
def n51t : Tabs := (n51C.flatten.map (mkCut true n51Z),[],[[]],[4,5,12,13,14,16,17,18],[0,1,2,3,6,7,8,9,10,11,15,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n51tp : TabsP true n51R n51T n51t :=
  mkTabsP (cutsGood n51Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n51cfg : Cf n51R n51T n51E n51t 18 8 24 n51X := mkDagCfgOf n51B n51tp (cutIndex_flat _ _) (by decide +kernel)
def n51h : Code := (J (J (V 4) (J (V 1) (V 0))) (J (V 6) (V 23)))
def n51d5 := F Wd 591 (Y Hw 607 1024 [0x1b1b8438fa8707f0fbef3390e0b42f4])
def n51x5 := (B n51d5)
def n51d6 := F Wd 591 (Y Hw 607 1024 [0x25dc87723540e3ee4382d07dc872f4])
def n51x6 := (B n51d6)
def n51d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n51L : Lo n51R n51T 8 := by
  have f5 := S n51cfg (nx := B []) (nl := 0) (Z n51T 4) rfl rfl
  have q5 : L n51T 5 n51d5 := (f5 n51d5 (U 32 102 [0x3190731907320ef798c6]) (by decide +kernel))
  have e5 : 5 = n51d5.length := by decide +kernel
  have f6 := S n51cfg (nx := n51x5) q5 e5 rfl
  have q6 : L n51T 6 n51d6 := (f6 n51d6 (Y n51h 23 32 [0x566a230d559b34a516a32e9f5ce467d5ab558682db56add47a8d29738ba7d467e7d396b1d7a90e18b1d28f97afcddbcfa72d5bb7769d46edc57693bc9d3e,0x15bd7]) (by decide +kernel))
  have e6 : 4 = n51d6.length := by decide +kernel
  have f7 := S n51cfg (nx := n51x6) q6 e6 rfl
  have q7 : L n51T 7 n51d7 := (f7 n51d7 (Y n51h 23 32 [0x4027cbaf4c012480124b6d8036d96db6]) (by decide +kernel))
  exact lowSearch n51B q7 (by decide +kernel)
def n52T := 0x22e022e022e022e
def n52R : List Nat := [0,1,2,3]
def n52E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,2,10)]
theorem n52B : Bp n52T n52R n52E := by decide +kernel
def n52z0 : List SliceD := [(0xaaaa,4,[1,2,3],false),(0x6666,4,[1,2,3],false),(0xf0f,3,[0,1,3],false),(0xff,3,[0,1,2],false)]
def n52Z : List SliceD := n52z0
set_option maxHeartbeats 0 in
theorem n52Z_ok : GoodSlices n52R n52T n52Z :=
  (show GoodSlices n52R n52T n52z0 from zM (m := 0x6531) n0B n0L (by decide +kernel) (zM (m := 0x6532) n0B n0L (by decide +kernel) (zM (m := 0x6042) n4B n4L (by decide +kernel) (zM (m := 0x642) n4B n4L (by decide +kernel) (zNil)))))
def n52C := (BC (C 4 16777216 21 [0xc00000800000400000000000]))
def n52X := cutIndex n52Z n52C
def n52t : Tabs := (n52C.flatten.map (mkCut true n52Z),[],[[]],[1,2,3,5,9],[0,4,6,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n52tp : TabsP true n52R n52T n52t :=
  mkTabsP (cutsGood n52Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n52cfg : Cf n52R n52T n52E n52t 4 5 11 n52X := mkDagCfgOf n52B n52tp (cutIndex_flat _ _) (by decide +kernel)
def n52h : Code := (J (V 0) (V 10))
def n52d2 := F Wd 591 (Y Hw 607 1024 [0xeea08c1eba8168])
def n52x2 := (B n52d2)
def n52d3 := F Wd 591 (Y Hw 607 1024 [0x13bc3cd1751f870460fcba9efbd0e05a1f97536b])
def n52x3 := (B n52d3)
def n52d4 := F Wd 591 (Y Hw 607 1024 [0x2b6c9de2668871f90f51f90e7befc8736b])
def n52x4 := (B n52d4)
def n52d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n52L : Lo n52R n52T 6 := by
  have f2 := S n52cfg (nx := B []) (nl := 0) (Z n52T 1) rfl rfl
  have q2 : L n52T 2 n52d2 := (f2 n52d2 (U 2 512 []) (by decide +kernel))
  have e2 : 2 = n52d2.length := by decide +kernel
  have f3 := S n52cfg (nx := n52x2) q2 e2 rfl
  have q3 : L n52T 3 n52d3 := (f3 n52d3 (U 16 128 [0x5454]) (by decide +kernel))
  have e3 : 6 = n52d3.length := by decide +kernel
  have f4 := S n52cfg (nx := n52x3) q3 e3 rfl
  have q4 : L n52T 4 n52d4 := (f4 n52d4 (U 16 128 [0x2729538496800610410]) (by decide +kernel))
  have e4 : 6 = n52d4.length := by decide +kernel
  have f5 := S n52cfg (nx := n52x4) q4 e4 rfl
  have q5 : L n52T 5 n52d5 := (f5 n52d5 (Y n52h 10 16 [0x4e5994e989cab79400d0]) (by decide +kernel))
  exact lowSearch n52B q5 (by decide +kernel)
def n53T := 0x38ace00038ace
def n53R : List Nat := [0,1,2,3,4]
def n53E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10),(4,0,16)]
theorem n53B : Bp n53T n53R n53E := by decide +kernel
def n53z0 : List SliceD := [(0x66666666,6,[2,1,3,4],false),(0xc3c3c3c3,6,[0,2,3,4],false),(0xf0f0f0f,6,[0,1,3,4],false),(0xf0ff0f0,6,[1,0,4,3],false),(0xffff00,5,[1,4,2,0],false),(0xaaaaaaaa,4,[2,1,3,4],false),(0x33333333,4,[0,4,3,2],false),(0xffff,4,[0,2,3,1],true)]
def n53z1 : List SliceD := [(0x41414141,4,[2,4,3],false),(0x82824141,4,[2,4,3],false),(0x5050505,4,[1,4,3],false),(0x550055,4,[1,2,4],false),(0xc300c3,4,[2,0,4],true),(0xf000f,4,[1,0,4],true),(0xaa00aa,3,[2,1,4],false),(0x3030303,3,[0,4,3],false)]
def n53Z : List SliceD := (n53z0 ++ n53z1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53Z_ok : GoodSlices n53R n53T n53Z :=
  (zAppend (show GoodSlices n53R n53T n53z0 from zM (m := 0x86345) n52B n52L (by decide +kernel) (zM (m := 0x86442) n34B n34L (by decide +kernel) (zM (m := 0x86042) n34B n34L (by decide +kernel) (zM (m := 0x68725) n30B n30L (by decide +kernel) (zM (m := 0x54639) n25B n25L (by decide +kernel) (zM (m := 0x86341) n19B n19L (by decide +kernel) (zM (m := 0x46802) n28B n28L (by decide +kernel) (zM (m := 0x7483) n40B n40L (by decide +kernel) (zNil))))))))) (show GoodSlices n53R n53T n53z1 from zM (m := 0x46220) n2B n2L (by decide +kernel) (zM (m := 0x46224) n2B n2L (by decide +kernel) (zM (m := 0x46020) n2B n2L (by decide +kernel) (zM (m := 0x60420) n3B n3L (by decide +kernel) (zM (m := 0x70224) n3B n3L (by decide +kernel) (zM (m := 0x70024) n3B n3L (by decide +kernel) (zM (m := 0x60341) n4B n4L (by decide +kernel) (zM (m := 0x46002) n4B n4L (by decide +kernel) (zNil))))))))))
def n53C := (IC 16 (BC (C 16 67108864 19 [0xf000003800000d000003000000b00000280000090000020000007000001800000500000100000030000008000001000000000000])) (BC (C 11 67108864 19 [0x90006724001951000671400194d00043b40008460614614001846061452400184100021])))
def n53X := cutIndex n53Z n53C
def n53t : Tabs := (n53C.flatten.map (mkCut true n53Z),[],[[]],[1,2,3,6,7,9,11,15,16,17],[0,4,5,8,10,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53tp : TabsP true n53R n53T n53t :=
  mkTabsP (cutsGood n53Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53cfg : Cf n53R n53T n53E n53t 27 10 22 n53X := mkDagCfgOf n53B n53tp (cutIndex_flat _ _) (by decide +kernel)
def n53h : Code := (J (J (J (V 7) (J (V 21) (V 17))) (J (J (V 2) (J (V 15) (V 5))) (V 6))) (J (V 71) (V 11)))
def n53d4 := F Wd 591 (Y Hw 607 1024 [0xb433863ee13341181eaee16183d5d433a85cd139fd683ad072750b8a27471bf1503ea13dc4d6f57909c61eaee68b5bee42ba07cfee693a845413b9a2d6160,0x33f577347abba1e135763403b180ca6aee7b40bee6827c07cfe9b81a4ee])
def n53x4 := (B n53d4)
def n53d5 := F Wd 591 (Y Hw 607 1024 [0x2fb9a0e272f57709181f7341c6143e7feeb3721c1503ee683935bd5dc8673fb964ea1c9af6b7dc870e30f577219dcd074ef2c5adf7341cfee433b90ad6160,0x2f9fdcd273fa7794debf73ff6aeb37bf669de6837ae9d92ace08450f71d0acd59c3349e0cd584624fe9b810ee46701c7dcd070820fb90e1821eaee423e8,0x2aee6937afdcfd5d22ba7794ee4fc017abb9099a1f7213e03ee427b8])
def n53x5 := (B n53d5)
def n53d6 := F Wd 591 (Y Hw 607 1024 [0x1577217dcd06f5fb9ffb5759a7790cee427e0c7dc870820fb90e4a3ee4389cbee43935bee439b5bee438b5bee42160])
def n53x6 := (B n53d6)
def n53d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n53L : Lo n53R n53T 8 := by
  have f4 := S n53cfg (nx := B []) (nl := 0) (Z n53T 3) rfl rfl
  have q4 : L n53T 4 n53d4 := (f4 n53d4 (U 128 73 [0x447113060c0e]) (by decide +kernel))
  have e4 : 23 = n53d4.length := by decide +kernel
  have f5 := S n53cfg (nx := n53x4) q4 e4 rfl
  have q5 : L n53T 5 n53d5 := (f5 n53d5 (Y n53h 71 128 [0xe632a107429d0e74a5cc50ad5465420a5744a44e29d46a67d2654a2c4a2b9d61372e8c742845027dc26a946d3e9972b0d510da75108871110e39d41b45221,0xa2285827d62e669dd8a81049fd94baf709a2558ffeb485f57b63cebf64aab4894a3ab17448a620a90624924e18f86c0047f411f41156845538838a1]) (by decide +kernel))
  have e5 : 44 = n53d5.length := by decide +kernel
  have f6 := S n53cfg (nx := n53x5) q5 e5 rfl
  have q6 : L n53T 6 n53d6 := (f6 n53d6 (Y n53h 71 128 [0xc071a27d591bfb18ab6da47c668ef116c0556dffefdf6a50db63cec7d5636a04cbbcc5c8b602ab6dbdafffc0a4523fc1b4e23fc4221109d45229cffffffff,0x3b22d80aadb6037b84ed6215cf8fffc80a4b000ecc6debd7ec66aeff22d80aadbfc30c695681b619391a4d24651e000743f1a2718a57f1ffe080d4b05eeff,0x240d230c8d7a994caf932bb75eb38c47ffc1bac2c2c200ed6c748c7ffff9e7af58428446ddd8c486a4797affbc623118b846bc37fffc2b61b634efd9b2cd,0xf99919cc4aa3c514aa2ca914e54569f73e5db933850889727548cba51111148414c8414f18fc6a4112c6ab5c11db7462f1fffe2bec9d50a6708ec1cca465,0x3f8e7d638aea9cccccccccf3358eb505081888d230d]) (by decide +kernel))
  have e6 : 14 = n53d6.length := by decide +kernel
  have f7 := S n53cfg (nx := n53x6) q6 e6 rfl
  have q7 : L n53T 7 n53d7 := (f7 n53d7 (Y n53h 71 128 [0x9e74ce44459167d38a55139d51b911274890a6dd4291ffcb2d03807]) (by decide +kernel))
  exact lowSearch n53B q7 (by decide +kernel)
def n57T := 0x2ea02ea02ea02ea
def n57R : List Nat := [0,1,2,3]
def n57E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,3,11)]
theorem n57B : Bp n57T n57R n57E := by decide +kernel
def n57Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n57Z_ok : GoodSlices n57R n57T n57Z :=
  zNil
def n57C := (BC [])
def n57X := cutIndex n57Z n57C
def n57t : Tabs := (n57C.flatten.map (mkCut true n57Z),[],[],[1,3,5,6,7,9],[0,2,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n57tp : TabsP true n57R n57T n57t :=
  mkTabsP (cutsGood n57Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n57cfg : Cf n57R n57T n57E n57t 0 6 10 n57X := mkDagCfgOf n57B n57tp (cutIndex_flat _ _) (by decide +kernel)
def n57d4 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n57L : Lo n57R n57T 5 := by
  have f4 := S n57cfg (nx := B []) (nl := 0) (Z n57T 3) rfl rfl
  have q4 : L n57T 4 n57d4 := (f4 n57d4 (U 2 512 []) (by decide +kernel))
  exact lowSearch n57B q4 (by decide +kernel)
def n58T := 0x3c4ee0003c4ee
def n58R : List Nat := [0,1,2,3,4]
def n58E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,1,9),(4,0,16)]
theorem n58B : Bp n58T n58R n58E := by decide +kernel
def n58z0 : List SliceD := [(0xcc33cc33,7,[0,2,3,4],false),(0xf0f0f0f,6,[1,0,4,3],false),(0xffff00,6,[0,1,4,2],false),(0x55555555,5,[1,2,3,4],false),(0xaaaaaaaa,5,[3,1,2,4],false),(0xaaaa00,5,[1,2,4],false),(0x33333333,4,[0,4,2,3],false),(0xffff,4,[3,0,2,1],true)]
def n58z1 : List SliceD := [(0x5050505,4,[1,3,4],false),(0x5055050,4,[1,3,4],false),(0x550055,4,[1,2,4],false),(0x33cc00,4,[2,0,4],true),(0xcc33,4,[0,2,3],true),(0xf00f0,4,[1,0,4],true),(0x330033,3,[0,4,2],false),(0xf0f,3,[1,0,3],false)]
def n58Z : List SliceD := (n58z0 ++ n58z1)
set_option maxHeartbeats 0 in
theorem n58Z_ok : GoodSlices n58R n58T n58Z :=
  (zAppend (show GoodSlices n58R n58T n58z0 from zM (m := 0x86462) n11B n11L (by decide +kernel) (zM (m := 0x68024) n22B n22L (by decide +kernel) (zM (m := 0x67853) n48B n48L (by decide +kernel) (zM (m := 0x86420) n14B n14L (by decide +kernel) (zM (m := 0x83641) n57B n57L (by decide +kernel) (zM (m := 0x67421) n7B n7L (by decide +kernel) (zM (m := 0x48602) n28B n28L (by decide +kernel) (zM (m := 0x2685) n19B n19L (by decide +kernel) (zNil))))))))) (show GoodSlices n58R n58T n58z1 from zM (m := 0x64020) n3B n3L (by decide +kernel) (zM (m := 0x64720) n3B n3L (by decide +kernel) (zM (m := 0x60420) n3B n3L (by decide +kernel) (zM (m := 0x76265) n3B n3L (by decide +kernel) (zM (m := 0x6463) n3B n3L (by decide +kernel) (zM (m := 0x70624) n3B n3L (by decide +kernel) (zM (m := 0x40602) n4B n4L (by decide +kernel) (zM (m := 0x6024) n4B n4L (by decide +kernel) (zNil))))))))))
def n58C := (IC 16 (BC (C 16 67108864 19 [0xf000003800000d000003000000b00000280000090000020000007000001800000500000100000030000008000001000000000000])) (BC (C 3 67108864 19 [0x5000421400104500045])))
def n58X := cutIndex n58Z n58C
def n58t : Tabs := (n58C.flatten.map (mkCut true n58Z),[],[[]],[1,2,3,5,6,7,10,14,15,16,17],[0,4,8,9,11,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n58tp : TabsP true n58R n58T n58t :=
  mkTabsP (cutsGood n58Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n58cfg : Cf n58R n58T n58E n58t 19 11 21 n58X := mkDagCfgOf n58B n58tp (cutIndex_flat _ _) (by decide +kernel)
def n58h : Code := (J (J (J (V 1) (V 3)) (J (V 4) (J (V 16) (V 10)))) (J (V 7) (V 30)))
def n58d4 := F Wd 591 (Y Hw 607 1024 [0x55dc23007dc38c90])
def n58x4 := (B n58d4)
def n58d5 := F Wd 591 (Y Hw 607 1024 [0x19faba4574ef217cfe9de53b90b03a4f0c87723380e3e7feee1c1803d5dc856b7cfee433b90ad6160])
def n58x5 := (B n58d5)
def n58d6 := F Wd 591 (Y Hw 607 1024 [0x2aee42f9fdc8677213f063ee4389cbee43935bee438b5bee42160])
def n58x6 := (B n58d6)
def n58d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n58L : Lo n58R n58T 8 := by
  have f4 := S n58cfg (nx := B []) (nl := 0) (Z n58T 3) rfl rfl
  have q4 : L n58T 4 n58d4 := (f4 n58d4 (U 2 512 []) (by decide +kernel))
  have e4 : 2 = n58d4.length := by decide +kernel
  have f5 := S n58cfg (nx := n58x4) q4 e4 rfl
  have q5 : L n58T 5 n58d5 := (f5 n58d5 (U 32 102 [0x29039ce73cc2768429a2507]) (by decide +kernel))
  have e5 : 11 = n58d5.length := by decide +kernel
  have f6 := S n58cfg (nx := n58x5) q5 e5 rfl
  have q6 : L n58T 6 n58d6 := (f6 n58d6 (Y n58h 30 32 [0x14a536aaa0dce85fb1d91525795dabdcbc85fa6dc6c8a92bb769b369b772e5cfaf1cdf1b066c4b9616251ee5468d468d1a367d37bbb91a3468d92924924924,0x54492493c5d4cccccb32cccc924d7eef33e7ccccc6e58b062c1dbbf1c4711c2a6d36bf7c78ea294fbaed536bdca0c1a80badfacb558c]) (by decide +kernel))
  have e6 : 7 = n58d6.length := by decide +kernel
  have f7 := S n58cfg (nx := n58x6) q6 e6 rfl
  have q7 : L n58T 7 n58d7 := (f7 n58d7 (Y n58h 30 32 [0x1afc2f8000002dd3c77c183060c0014f99d4514000514]) (by decide +kernel))
  exact lowSearch n58B q7 (by decide +kernel)
def n59T := 0x388ee000388ee
def n59R : List Nat := [0,1,2,3,4]
def n59E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n59B : Bp n59T n59R n59E := by decide +kernel
def n59z0 : List SliceD := [(0xf0f0f0f,7,[4,1,0,3],false)]
def n59Z : List SliceD := n59z0
set_option maxHeartbeats 0 in
theorem n59Z_ok : GoodSlices n59R n59T n59Z :=
  (show GoodSlices n59R n59T n59z0 from zM (m := 0x38057) n5B n5L (by decide +kernel) (zNil))
def n59C := (BC (C 1 2 512 [0x0]))
def n59X := cutIndex n59Z n59C
def n59t : Tabs := (n59C.flatten.map (mkCut true n59Z),[],[],[1,2,3,5,6,7,11,15,16,17],[0,4,8,9,10,12,13,14,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n59tp : TabsP true n59R n59T n59t :=
  mkTabsP (cutsGood n59Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n59cfg : Cf n59R n59T n59E n59t 1 10 22 n59X := mkDagCfgOf n59B n59tp (cutIndex_flat _ _) (by decide +kernel)
def n59d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n59L : Lo n59R n59T 8 := by
  have f7 := S n59cfg (nx := B []) (nl := 0) (Z n59T 6) rfl rfl
  have q7 : L n59T 7 n59d7 := (f7 n59d7 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n59B q7 (by decide +kernel)
def n60T := 0x7aacc0007aacc
def n60R : List Nat := [0,1,2,3,4]
def n60E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,16,20),(3,1,9),(4,0,16)]
theorem n60B : Bp n60T n60R n60E := by decide +kernel
def n60z0 : List SliceD := [(0xf0f0f0f,7,[1,0,4,3],false)]
def n60Z : List SliceD := n60z0
set_option maxHeartbeats 0 in
theorem n60Z_ok : GoodSlices n60R n60T n60Z :=
  (show GoodSlices n60R n60T n60z0 from zM (m := 0x68025) n11B n11L (by decide +kernel) (zNil))
def n60C := (BC (C 1 2 512 [0x0]))
def n60X := cutIndex n60Z n60C
def n60t : Tabs := (n60C.flatten.map (mkCut true n60Z),[],[],[2,3,6,7,9,11,13,15,16,17,18],[0,1,4,5,8,10,12,14,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n60tp : TabsP true n60R n60T n60t :=
  mkTabsP (cutsGood n60Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n60cfg : Cf n60R n60T n60E n60t 1 11 21 n60X := mkDagCfgOf n60B n60tp (cutIndex_flat _ _) (by decide +kernel)
def n60d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n60L : Lo n60R n60T 8 := by
  have f7 := S n60cfg (nx := B []) (nl := 0) (Z n60T 6) rfl rfl
  have q7 : L n60T 7 n60d7 := (f7 n60d7 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n60B q7 (by decide +kernel)
def n61T := 0x3ea03ea03ea03ea
def n61R : List Nat := [0,1,2,3]
def n61E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,0,8)]
theorem n61B : Bp n61T n61R n61E := by decide +kernel
def n61z0 : List SliceD := [(0x5555,5,[1,2,3],false)]
def n61Z : List SliceD := n61z0
set_option maxHeartbeats 0 in
theorem n61Z_ok : GoodSlices n61R n61T n61Z :=
  (show GoodSlices n61R n61T n61z0 from zM (m := 0x6420) n7B n7L (by decide +kernel) (zNil))
def n61C := (BC (C 1 2 512 [0x0]))
def n61X := cutIndex n61Z n61C
def n61t : Tabs := (n61C.flatten.map (mkCut true n61Z),[],[],[1,3,5,6,7,8,9],[0,2,4,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem n61tp : TabsP true n61R n61T n61t :=
  mkTabsP (cutsGood n61Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n61cfg : Cf n61R n61T n61E n61t 1 7 9 n61X := mkDagCfgOf n61B n61tp (cutIndex_flat _ _) (by decide +kernel)
def n61d5 := F Wd 591 (Y Hw 607 1024 [0x721c])
set_option maxHeartbeats 0 in
theorem n61L : Lo n61R n61T 6 := by
  have f5 := S n61cfg (nx := B []) (nl := 0) (Z n61T 4) rfl rfl
  have q5 : L n61T 5 n61d5 := (f5 n61d5 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n61B q5 (by decide +kernel)
def n64T := 0x3c8ea0003c8ea
def n64R : List Nat := [0,1,2,3,4]
def n64E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9),(4,0,16)]
theorem n64B : Bp n64T n64R n64E := by decide +kernel
def n64z0 : List SliceD := [(0x55555555,6,[1,2,3,4],false),(0xaaaa5555,6,[1,2,3,4],false),(0xcc33cc33,6,[0,2,3,4],false),(0xff00ff,6,[0,1,2,4],false),(0xffff00,6,[0,1,4,2],false),(0xf0f0f0f,5,[1,4,3,0],false),(0x44114411,5,[2,3,4],false),(0x88224411,5,[2,3,4],false)]
def n64z1 : List SliceD := [(0x550055,5,[1,2,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,4,[0,4,2,3],false),(0xffff,4,[0,2,3,1],false),(0x41414141,4,[2,3,4],false),(0x11114444,4,[2,3,4],false),(0x5055050,4,[1,3,4],false),(0xc003c003,4,[3,0,4],true)]
def n64z2 : List SliceD := [(0xc03c030,4,[3,0,4],true),(0x3300cc,4,[2,0,4],true),(0x33cc00,4,[2,0,4],true),(0xf0f00,4,[1,0,4],false),(0xf00f0,4,[1,0,4],true),(0xa0a0a0a,3,[3,1,4],false),(0x330033,3,[0,4,2],false)]
def n64Z : List SliceD := (n64z0 ++ (n64z1 ++ n64z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64Z_ok : GoodSlices n64R n64T n64Z :=
  (zAppend (show GoodSlices n64R n64T n64z0 from zM (m := 0x86420) n23B n23L (by decide +kernel) (zM (m := 0x86428) n23B n23L (by decide +kernel) (zM (m := 0x86462) n61B n61L (by decide +kernel) (zM (m := 0x80642) n61B n61L (by decide +kernel) (zM (m := 0x67852) n48B n48L (by decide +kernel) (zM (m := 0x56039) n25B n25L (by decide +kernel) (zM (m := 0x64240) n7B n7L (by decide +kernel) (zM (m := 0x64246) n7B n7L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n64R n64T n64z1 from zM (m := 0x60420) n7B n7L (by decide +kernel) (zM (m := 0x83641) n19B n19L (by decide +kernel) (zM (m := 0x48602) n28B n28L (by decide +kernel) (zM (m := 0x6492) n40B n40L (by decide +kernel) (zM (m := 0x64220) n3B n3L (by decide +kernel) (zM (m := 0x64270) n3B n3L (by decide +kernel) (zM (m := 0x64720) n3B n3L (by decide +kernel) (zM (m := 0x72224) n3B n3L (by decide +kernel) (zNil))))))))) (show GoodSlices n64R n64T n64z2 from zM (m := 0x72624) n3B n3L (by decide +kernel) (zM (m := 0x70264) n3B n3L (by decide +kernel) (zM (m := 0x76264) n3B n3L (by decide +kernel) (zM (m := 0x76035) n3B n3L (by decide +kernel) (zM (m := 0x70624) n3B n3L (by decide +kernel) (zM (m := 0x63041) n4B n4L (by decide +kernel) (zM (m := 0x40602) n4B n4L (by decide +kernel) (zNil))))))))))
def n64C := (IC 16 (BC (C 16 134217728 18 [0x88000010000001e0000038000006800000c000001600000280000048000008000000e000001800000280000040000002000000000000])) (BC (C 15 134217728 18 [0x240019c0800338d0006702000c408189041030a091000472a000823400114080010d800000a80000140000026000004800000])))
def n64X := cutIndex n64Z n64C
def n64t : Tabs := (n64C.flatten.map (mkCut true n64Z),[],[[]],[1,3,5,6,7,11,14,15,16,17],[0,2,4,8,9,10,12,13,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64tp : TabsP true n64R n64T n64t :=
  mkTabsP (cutsGood n64Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64cfg : Cf n64R n64T n64E n64t 31 10 22 n64X := mkDagCfgOf n64B n64tp (cutIndex_flat _ _) (by decide +kernel)
def n64h : Code := (J (V 64) (J (J (J (V 6) (V 3)) (J (V 4) (V 0))) (J (V 8) (J (V 9) (J (V 25) (V 15))))))
def n64d3 := F Wd 591 (Y Hw 607 1024 [0x355f02510])
def n64x3 := (B n64d3)
def n64d4 := F Wd 591 (Y Hw 607 1024 [0x33f574ed3d5dcaf89abb198535753ce05f4ed29031eaee19d3b1c1803ea13341441eaea16083d5e422187aba7696b])
def n64x4 := (B n64d4)
def n64d5 := F Wd 591 (Y Hw 607 1024 [0x1c948038fb90e2bef577211f43e9da1c4e5f712e4383007d3b4382d07abb90ce7f72c9dc382d0f7deaea12883e9da1c2e03ee4382187abb90ce9d92e68b16b,0x55d3b197ee7eaee1abb9a217abb9099a1f3fa7639fdcd14cbb9a0ee42c0cbf73facdefcec83b0b894eda12e42c12e84012e2b021d])
def n64x5 := (B n64d5)
def n64d6 := F Wd 591 (Y Hw 607 1024 [0x1577217d3b217ee7f712e688677213f063ee4389cbee4382d07dc873df7dc8716b])
def n64x6 := (B n64d6)
def n64d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n64L : Lo n64R n64T 8 := by
  have f3 := S n64cfg (nx := B []) (nl := 0) (Z n64T 2) rfl rfl
  have q3 : L n64T 3 n64d3 := (f3 n64d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n64d3.length := by decide +kernel
  have f4 := S n64cfg (nx := n64x3) q3 e3 rfl
  have q4 : L n64T 4 n64d4 := (f4 n64d4 (U 128 73 [0x3e10f84]) (by decide +kernel))
  have e4 : 11 = n64d4.length := by decide +kernel
  have f5 := S n64cfg (nx := n64x4) q4 e4 rfl
  have q5 : L n64T 5 n64d5 := (f5 n64d5 (Y n64h 64 128 [0x13e525548265240744152650668abffffef5296ddb77462e635f14fa57d095bde15f461648694f0a15920f889307072208a126147de14807c2a51f343e7bfb,0x5ef424e]) (by decide +kernel))
  have e5 : 33 = n64d5.length := by decide +kernel
  have f6 := S n64cfg (nx := n64x5) q5 e5 rfl
  have q6 : L n64T 6 n64d6 := (f6 n64d6 (Y n64h 64 128 [0xbeccbc9e282549d39d1d4c8b913cbb75c7ba74740474fa953250d31b96d8a273b66622daab654dbd61da5050edb6d00a1b3e3642fb116d55b96bcdbd3636d,0x5c83b7fa2cf4e89f752c2c59706cf9c8b192665cb2a782ad2ad2a2a7fb6edb7622daab732db731366cdddebd0261daedd9c2b3bb6ae70b2ec13f7dd77020e,0xb617141734172b203746a6aaa5cd91aabdf95eaf57973d5edeaf9904104173a79999245a7f638d92e01da1da30f8cdbebf554fa94fe7f2eeeddffee9f6a4c,0x1ddd48111117117260e0e267267c71111580e0e767427a75557e11264e782646283028502e]) (by decide +kernel))
  have e6 : 10 = n64d6.length := by decide +kernel
  have f7 := S n64cfg (nx := n64x6) q6 e6 rfl
  have q7 : L n64T 7 n64d7 := (f7 n64d7 (Y n64h 64 128 [0x111114294c91919443e4a465554e11940489ddd50dddddddddddddd]) (by decide +kernel))
  exact lowSearch n64B q7 (by decide +kernel)
def n68T := 0xe33ae000e33ae
def n68R : List Nat := [0,1,2,3,4]
def n68E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,0,8),(4,5,21)]
theorem n68B : Bp n68T n68R n68E := by decide +kernel
def n68z0 : List SliceD := [(0x99999999,6,[1,2,3,4],false),(0xa5a5a5a5,6,[1,2,3,4],false),(0xc3c3c3c3,6,[0,3,2,4],false),(0xf0ff0f0,6,[0,1,4,3],false),(0x55555555,5,[1,3,2,4],false),(0x5055050,5,[1,3,4],false),(0xaaaaaaaa,4,[3,1,2,4],false),(0x33333333,4,[0,3,2,4],false)]
def n68z1 : List SliceD := [(0xf0f0f0f0,4,[0,3,1,4],false),(0xff00ff,4,[0,1,4,2],false),(0x44441111,4,[3,2,4],false),(0x82828282,4,[2,3,4],false),(0x5050505,4,[1,4,3],false),(0x90909090,4,[1,3,4],false),(0x5555,4,[1,2,3],false),(0xc0c3030,4,[3,0,4],true)]
def n68z2 : List SliceD := [(0x3300cc,4,[0,2,4],false),(0xf0f00,4,[1,0,4],true),(0xf0f,4,[1,0,3],true),(0x3030303,3,[0,3,4],false),(0xf0f0,3,[0,3,1],false)]
def n68Z : List SliceD := (n68z0 ++ (n68z1 ++ n68z2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68Z_ok : GoodSlices n68R n68T n68Z :=
  (zAppend (show GoodSlices n68R n68T n68z0 from zM (m := 0x86422) n30B n30L (by decide +kernel) (zM (m := 0x86424) n22B n22L (by decide +kernel) (zM (m := 0x84662) n52B n52L (by decide +kernel) (zM (m := 0x68742) n61B n61L (by decide +kernel) (zM (m := 0x84620) n27B n27L (by decide +kernel) (zM (m := 0x64730) n7B n7L (by decide +kernel) (zM (m := 0x83651) n40B n40L (by decide +kernel) (zM (m := 0x84602) n19B n19L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n68R n68T n68z1 from zM (m := 0x84162) n28B n28L (by decide +kernel) (zM (m := 0x60842) n40B n40L (by decide +kernel) (zM (m := 0x62460) n3B n3L (by decide +kernel) (zM (m := 0x65331) n0B n0L (by decide +kernel) (zM (m := 0x46020) n3B n3L (by decide +kernel) (zM (m := 0x64122) n2B n2L (by decide +kernel) (zM (m := 0x7430) n3B n3L (by decide +kernel) (zM (m := 0x72674) n3B n3L (by decide +kernel) (zNil))))))))) (show GoodSlices n68R n68T n68z2 from zM (m := 0x60572) n0B n0L (by decide +kernel) (zM (m := 0x67024) n3B n3L (by decide +kernel) (zM (m := 0x7024) n3B n3L (by decide +kernel) (zM (m := 0x64002) n4B n4L (by decide +kernel) (zM (m := 0x4162) n4B n4L (by decide +kernel) (zNil))))))))
def n68C := (IC 16 (BC (C 16 134217728 18 [0x88000010000001e0000038000006800000c000001600000280000048000008000000e000001800000280000030000004000000000000])) (BC (C 11 134217728 18 [0x24001180800219500047720008b24001143047a295000462408acd40000026000004800000])))
def n68X := cutIndex n68Z n68C
def n68t : Tabs := (n68C.flatten.map (mkCut true n68Z),[],[[]],[1,2,3,5,7,8,9,12,13,17,18,19],[0,4,6,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68tp : TabsP true n68R n68T n68t :=
  mkTabsP (cutsGood n68Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68cfg : Cf n68R n68T n68E n68t 27 12 20 n68X := mkDagCfgOf n68B n68tp (cutIndex_flat _ _) (by decide +kernel)
def n68h : Code := (J (J (V 84) (V 7)) (J (V 10) (J (J (V 4) (J (V 23) (V 5))) (J (J (V 6) (J (V 14) (V 15))) (V 12)))))
def n68d3 := F Wd 591 (Y Hw 607 1024 [0x28883621a0])
def n68x3 := (B n68d3)
def n68d4 := F Wd 591 (Y Hw 607 1024 [0x1c3b9f70331f86129c63ee16c64eecce65f7d599c8881f56cd8ed6fab67622507ad9bc23807ad9bc337a0a0337a030335bc393c844713c84331337844f01a0,0xbd756cdcd6c7e06c6b66ddfc2fb170])
def n68x4 := (B n68d4)
def n68d5 := F Wd 591 (Y Hw 607 1024 [0x34de19d3bc382787dc870440fa6f219d5bc39b5beade1d3bc867721dac4a0f5bc383807dc870e30fbecde433c870340fab6382987d3790ce9de43ab78716b,0xa1d5bc91dc8cf03b9136077278c0ceade129c4ee4916c63eade1c12c3ee4386087d5bc4b90e0a01f4de433b90e08e1f73443b9273397d37908661f70e4bef,0x2cd3b36436efe1d379a217d3790bbc1f7213283ee427c87dc85ca0f7aead8debf756c8b63f0255b3b255b3787715e07713806b50656a1ee3c159a76cd5846,0xd5b37a6f5fbacd5b])
def n68x5 := (B n68d5)
def n68d6 := F Wd 591 (Y Hw 607 1024 [0xd3790beade1bd7ee7f59ab6cd3b669bc4b9a21dc9233b908b631f721c76df721cce5f721cee5f70e09e1f721cdadf7211283ee4382987dc8716b])
def n68x6 := (B n68d6)
def n68d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n68L : Lo n68R n68T 8 := by
  have f3 := S n68cfg (nx := B []) (nl := 0) (Z n68T 2) rfl rfl
  have q3 : L n68T 3 n68d3 := (f3 n68d3 (U 2 512 []) (by decide +kernel))
  have e3 : 1 = n68d3.length := by decide +kernel
  have f4 := S n68cfg (nx := n68x3) q3 e3 rfl
  have q4 : L n68T 4 n68d4 := (f4 n68d4 (U 128 73 [0x546932c6c98f]) (by decide +kernel))
  have e4 : 19 = n68d4.length := by decide +kernel
  have f5 := S n68cfg (nx := n68x4) q4 e4 rfl
  have q5 : L n68T 5 n68d5 := (f5 n68d5 (Y n68h 84 128 [0xc7494a2613812090984e2699d5099b0b0d2a9433ac904818172da464aa323ee60442d7b923d061f9c0cd8843a19f9f101b9e3cfcfcf7287992164c262edea,0xa216084564b466484b4336a067a7e7e58567fd19d55519d52eeb5af2d6875cb6a3acfbad67502d6b5ad6b58230f0b6a8e7aaaad912b6203a91409c102b]) (by decide +kernel))
  have e5 : 57 = n68d5.length := by decide +kernel
  have f6 := S n68cfg (nx := n68x5) q5 e5 rfl
  have q6 : L n68T 6 n68d6 := (f6 n68d6 (Y n68h 84 128 [0xef724141fb5fde9b76769337ef95654c37fffc904a4aaab44555555fab7fa3c440ffafa968107adce096a487440367feff670d903ce9fffbb6f09d9dff4cd,0x63aa6befa96a10d6e745446ab74685e519171f3e2a5a821e9e92d4b0eade6abedea8c36e724b52868816f10080baf111512acaac655558c2aaaaa91139b5e,0x9ff9aaab0c6019ecd36a56554d37c807f888793ed201017844576acd155761f9fca4395826abfeb86c2a69a9a6ad55bd913fea00fcaa5a021eb756db13200,0x77ebdbdeb82173a757481ebaffffbff5d720100d37ffd7fff04100e7ff3903755a76a56591b3ed39d55680abe88dff7b3a755110382f56ed9a6a527867cf3,0xb4ca05e745fd8867309413c9124d15a309078a2d678a411c9559b175b30e76e49c884b56b513b261a6432162ec6bffef8e9ddf7904737686f7dfae69bf48,0x9a0108738ffa912be9615a26cac]) (by decide +kernel))
  have e6 : 18 = n68d6.length := by decide +kernel
  have f7 := S n68cfg (nx := n68x6) q6 e6 rfl
  have q7 : L n68T 7 n68d7 := (f7 n68d7 (Y n68h 84 128 [0x3e70547fa405007c558a07cd8a4f421e1388c408947df510745609855400a41]) (by decide +kernel))
  exact lowSearch n68B q7 (by decide +kernel)
def n69T := 0xff7aa000ff7aa
def n69R : List Nat := [0,1,2,3,4]
def n69E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,11,15),(3,0,8),(4,0,16)]
theorem n69B : Bp n69T n69R n69E := by decide +kernel
def n69z0 : List SliceD := [(0xcccccccc,7,[0,2,3,4],false)]
def n69Z : List SliceD := n69z0
set_option maxHeartbeats 0 in
theorem n69Z_ok : GoodSlices n69R n69T n69Z :=
  (show GoodSlices n69R n69T n69z0 from zM (m := 0x86412) n11B n11L (by decide +kernel) (zNil))
def n69C := (BC (C 1 2 512 [0x0]))
def n69X := cutIndex n69Z n69C
def n69t : Tabs := (n69C.flatten.map (mkCut true n69Z),[],[],[1,3,5,7,8,9,10,12,13,14,15,16,17,18,19],[0,2,4,6,11,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n69tp : TabsP true n69R n69T n69t :=
  mkTabsP (cutsGood n69Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n69cfg : Cf n69R n69T n69E n69t 1 15 17 n69X := mkDagCfgOf n69B n69tp (cutIndex_flat _ _) (by decide +kernel)
def n69d7 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n69L : Lo n69R n69T 8 := by
  have f7 := S n69cfg (nx := B []) (nl := 0) (Z n69T 6) rfl rfl
  have q7 : L n69T 7 n69d7 := (f7 n69d7 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n69B q7 (by decide +kernel)
def n73T := 0x2446600024466
def n73R : List Nat := [0,1,2,3,4]
def n73E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,17,21),(3,1,9),(4,2,18)]
theorem n73B : Bp n73T n73R n73E := by decide +kernel
def n73z0 : List SliceD := [(0xff00ff,6,[0,2,1,4],false)]
def n73Z : List SliceD := n73z0
set_option maxHeartbeats 0 in
theorem n73Z_ok : GoodSlices n73R n73T n73Z :=
  (show GoodSlices n73R n73T n73z0 from zM (m := 0x80462) n30B n30L (by decide +kernel) (zNil))
def n73C := (BC (C 1 2 512 [0x0]))
def n73X := cutIndex n73Z n73C
def n73t : Tabs := (n73C.flatten.map (mkCut true n73Z),[],[],[1,2,5,6,10,14,17],[0,3,4,7,8,9,11,12,13,15,16,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n73tp : TabsP true n73R n73T n73t :=
  mkTabsP (cutsGood n73Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n73cfg : Cf n73R n73T n73E n73t 1 7 25 n73X := mkDagCfgOf n73B n73tp (cutIndex_flat _ _) (by decide +kernel)
def n73d6 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n73L : Lo n73R n73T 7 := by
  have f6 := S n73cfg (nx := B []) (nl := 0) (Z n73T 5) rfl rfl
  have q6 : L n73T 6 n73d6 := (f6 n73d6 (U 2 512 [0x0]) (by decide +kernel))
  exact lowSearch n73B q6 (by decide +kernel)
def n79T := 0xeeaee000eeaee
def n79R : List Nat := [0,1,2,3,4]
def n79E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,2,10),(4,5,21)]
theorem n79B : Bp n79T n79R n79E := by decide +kernel
def n79z0 : List SliceD := [(0x55555555,4,[3,2,4,1],false),(0xf0f0f0f,4,[0,1,4,3],false)]
def n79Z : List SliceD := n79z0
set_option maxHeartbeats 0 in
theorem n79Z_ok : GoodSlices n79R n79T n79Z :=
  (show GoodSlices n79R n79T n79z0 from zM (m := 0x63490) n28B n28L (by decide +kernel) (zM (m := 0x68042) n40B n40L (by decide +kernel) (zNil)))
def n79C := (BC (C 2 8388608 22 [0x200000000000]))
def n79X := cutIndex n79Z n79C
def n79t : Tabs := (n79C.flatten.map (mkCut true n79Z),[],[],[1,2,3,5,6,7,9,11,13,14,15,17,18,19],[0,4,8,10,12,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n79tp : TabsP true n79R n79T n79t :=
  mkTabsP (cutsGood n79Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n79cfg : Cf n79R n79T n79E n79t 2 14 18 n79X := mkDagCfgOf n79B n79tp (cutIndex_flat _ _) (by decide +kernel)
def n79d5 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n79L : Lo n79R n79T 6 := by
  have f5 := S n79cfg (nx := B []) (nl := 0) (Z n79T 4) rfl rfl
  have q5 : L n79T 5 n79d5 := (f5 n79d5 (U 4 256 [0x50]) (by decide +kernel))
  exact lowSearch n79B q5 (by decide +kernel)
def n89T := 0xaee00000aee
def n89R : List Nat := [0,1,2,3,4]
def n89E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10),(4,1,17)]
theorem n89B : Bp n89T n89R n89E := by decide +kernel
def n89Z : List SliceD := []
set_option maxHeartbeats 0 in
theorem n89Z_ok : GoodSlices n89R n89T n89Z :=
  zNil
def n89C := (BC [])
def n89X := cutIndex n89Z n89C
def n89t : Tabs := (n89C.flatten.map (mkCut true n89Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem n89tp : TabsP true n89R n89T n89t :=
  mkTabsP (cutsGood n89Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxHeartbeats 0 in
theorem n89cfg : Cf n89R n89T n89E n89t 0 8 24 n89X := mkDagCfgOf n89B n89tp (cutIndex_flat _ _) (by decide +kernel)
def n89d4 := F Wd 591 (Y Hw 607 1024 [0x3721c])
set_option maxHeartbeats 0 in
theorem n89L : Lo n89R n89T 5 := by
  have f4 := S n89cfg (nx := B []) (nl := 0) (Z n89T 3) rfl rfl
  have q4 : L n89T 4 n89d4 := (f4 n89d4 (U 2 512 []) (by decide +kernel))
  exact lowSearch n89B q4 (by decide +kernel)
def n91T := 0xffff1eba1bbb1aba
def n91R : List Nat := [0,1,2,3,4,5]
def n91E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13),(4,0,16),(5,10,42)]
theorem n91B : Bp n91T n91R n91E := by decide +kernel
def n91z0 : List SliceD := [(0xaaaa5555aaaa5555,9,[1,3,2,5,4],true),(0xcccccccc33333333,9,[0,3,5,2,4],true),(0xff00ff00ff00ff00,9,[1,4,5,0,2],true),(0xa5a5a5a5a5a5a5a5,8,[3,2,1,5,4],true),(0x3c3c3c3c3c3c3c3c,8,[4,5,0,3,2],true),(0xcc33cc33cc33cc33,8,[5,2,0,4,3],true),(0xf0f00f0ff0f00f0f,8,[1,4,3,5,0],true),(0xf0f0f0f00f0f0f0f,8,[1,5,3,4,0],true)]
def n91z1 : List SliceD := [(0xf0f0f0ff0f0f0f0,8,[3,1,4,0,5],true),(0xff0000ffff0000ff,8,[1,4,2,5,0],true),(0xff00ffff00ff00,8,[1,2,4,0,5],true),(0xffff0000ffff,8,[1,5,3,2,0],true),(0x8888444422221111,8,[3,2,5,4],true),(0x3333333333333333,7,[0,2,5,3,4],true),(0x2121848421218484,7,[3,2,5,4],true),(0x8484848421212121,7,[3,2,5,4],true)]
def n91z2 : List SliceD := [(0xa050a0500a050a05,7,[3,5,1,4],true),(0xa0a0505a0a05050,7,[1,3,5,4],true),(0xaa005500aa005500,7,[1,2,5,4],true),(0xa5a5a5a50000,7,[1,5,2,3],false),(0x55550000aaaa,7,[1,3,2,5],true),(0xcc00cc0033003300,7,[0,5,4,2],true),(0xcccc00003333,7,[5,3,2,0],true),(0xf000f0000f000f00,7,[0,5,1,4],true)]
def n91z3 : List SliceD := [(0xf000f000000f000f,7,[0,5,1,4],true),(0xf0f0000f0f0,7,[1,3,5,0],true),(0xf0ff0f00000,7,[1,3,5,0],true),(0xffff00000000,7,[1,3,2,0],true),(0xcccccccccccccccc,6,[5,4,3,2,0],true),(0x4411441144114411,6,[5,2,4,3],true),(0x2211221122112211,6,[2,5,3,4],true),(0x8844221188442211,6,[2,3,4,5],true)]
def n91z4 : List SliceD := [(0x8888444488884444,6,[2,5,3,4],true),(0x2222444422224444,6,[2,5,3,4],true),(0x1414141428282828,6,[2,3,4,5],true),(0x550055005500550,6,[5,3,4,1],true),(0x9009900990099009,6,[1,5,3,4],true),(0x50500505a0a00a0a,6,[1,4,5,3],true),(0x5500550055005500,6,[5,2,4,1],true),(0x55550000555500,6,[5,2,4,1],true)]
def n91z5 : List SliceD := [(0x9900990099009900,6,[1,5,2,4],true),(0x9900009999000099,6,[1,2,5,4],true),(0xaa00aa0000550055,6,[1,2,4,5],true),(0x55005500aa00aa00,6,[5,1,4,2],true),(0x3003300330033003,6,[0,5,3,4],true),(0xc0c0c0c30303030,6,[0,3,4,5],true),(0x3300330033003300,6,[0,5,2,4],true),(0x3300003333000033,6,[0,2,5,4],true)]
def n91z6 : List SliceD := [(0x3c003c003c003c00,6,[0,4,2,5],true),(0x3c3c00003c3c,6,[5,0,2,3],true),(0x3c3c3c3c00000000,6,[0,2,3,4],true),(0x33cc33cc,6,[4,3,2,0],true),(0xf0000f00f0000f00,6,[4,1,0,5],true),(0xff000000ff00,6,[5,0,1,2],false),(0xff0000ff,6,[1,2,4,0],true),(0xff00ff00ff00ff,5,[1,2,5,4,0],true)]
def n91z7 : List SliceD := [(0x8484848484848484,5,[2,3,4,5],true),(0x2222111122221111,5,[2,3,5,4],true),(0x4444444488888888,5,[3,5,2,4],true),(0x9090090990900909,5,[1,3,5,4],true),(0x6060060660600606,5,[1,3,4,5],true),(0x555500005555,5,[1,3,5,2],false),(0xa5a50000a5a5,5,[2,1,5,3],false),(0x5555555500000000,5,[3,1,2,4],true)]
def n91z8 : List SliceD := [(0x99999999,5,[1,2,3,4],true),(0x9999999900000000,5,[1,3,2,4],true),(0xa5a5a5a500000000,5,[1,2,3,4],true),(0xaa55aa55,5,[4,3,1,2],false),(0xaa55aa5500000000,5,[1,2,3,4],true),(0x3030030330300303,5,[0,3,5,4],true),(0xc0c00c0cc0c00c0c,5,[0,3,4,5],true),(0x30c030c030c030c0,5,[0,3,4,5],true)]
def n91z9 : List SliceD := [(0x3c3c00003c3c0000,5,[0,3,2,5],true),(0x33cc000033cc0000,5,[0,2,3,5],true),(0x33333333,5,[0,2,3,4],true),(0x3333333300000000,5,[0,3,2,4],true),(0xff000000ff0,5,[5,1,3,0],true),(0xff00ff000000000,5,[1,3,0,4],true),(0xff00ff00,5,[4,0,1,2],false),(0xff00ff0000000000,5,[0,1,2,4],true)]
def n91z10 : List SliceD := [(0x505050505050505,4,[5,1,3,4],false),(0x6060606006060606,4,[4,5,3,1],true),(0x606060660606060,4,[1,3,4,5],true),(0x6600660066006600,4,[2,1,4,5],true),(0x666600006666,4,[2,3,5,1],false),(0x6666666600000000,4,[1,3,2,4],true),(0xcc00cc00cc00cc00,4,[2,0,4,5],true),(0xcccc0000cccc,4,[2,3,5,0],false)]
def n91z11 : List SliceD := [(0xcccccccc00000000,4,[0,3,2,4],true),(0xf000f000f000f00,4,[4,1,5,0],true),(0xf0f00000f0f00000,4,[1,0,3,5],true),(0xf0f0f0f000000000,4,[1,0,3,4],true),(0xff000000ff000000,4,[1,0,2,5],true),(0xffff0000,4,[2,0,3,1],true),(0x50005000050005,4,[1,4,5],true),(0x9999,4,[1,3,2],true)]
def n91z12 : List SliceD := [(0xaa55,4,[2,1,3],false),(0x3333,4,[0,3,2],true),(0xf0f0,3,[1,0,3],false),(0xf0f000000000,3,[1,0,3],false)]
def n91Z : List SliceD := (((n91z0 ++ (n91z1 ++ n91z2)) ++ (n91z3 ++ (n91z4 ++ n91z5))) ++ ((n91z6 ++ (n91z7 ++ n91z8)) ++ ((n91z9 ++ n91z10) ++ (n91z11 ++ n91z12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91Z_ok : GoodSlices n91R n91T n91Z :=
  (zAppend (zAppend (zAppend (show GoodSlices n91R n91T n91z0 from zM (m := 0x8a572a) n20B n20L (by decide +kernel) (zM (m := 0x6a5962) n29B n29L (by decide +kernel) (zM (m := 0x641b28) n41B n41L (by decide +kernel) (zM (m := 0x8a2575) n46B n46L (by decide +kernel) (zM (m := 0x429ab7) n51B n51L (by decide +kernel) (zM (m := 0x38b4b6) n53B n53L (by decide +kernel) (zM (m := 0x85752a) n58B n58L (by decide +kernel) (zM (m := 0x58752a) n59B n59L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n91R n91T n91z1 from zM (m := 0xa62b48) n60B n60L (by decide +kernel) (zM (m := 0x85572a) n64B n64L (by decide +kernel) (zM (m := 0xa6b528) n68B n68L (by decide +kernel) (zM (m := 0x40792a) n69B n69L (by decide +kernel) (zM (m := 0x683568) n9B n9L (by decide +kernel) (zM (m := 0x6a9502) n73B n73L (by decide +kernel) (zM (m := 0x682595) n5B n5L (by decide +kernel) (zM (m := 0x682565) n5B n5L (by decide +kernel) (zNil))))))))) (show GoodSlices n91R n91T n91z2 from zM (m := 0x483473) n5B n5L (by decide +kernel) (zM (m := 0x685728) n11B n11L (by decide +kernel) (zM (m := 0x681528) n10B n10L (by decide +kernel) (zM (m := 0x458636) n45B n45L (by decide +kernel) (zM (m := 0x905728) n11B n11L (by decide +kernel) (zM (m := 0x461942) n21B n21L (by decide +kernel) (zM (m := 0x205728) n11B n11L (by decide +kernel) (zM (m := 0x481473) n5B n5L (by decide +kernel) (zNil))))))))))) (zAppend (show GoodSlices n91R n91T n91z3 from zM (m := 0x484473) n5B n5L (by decide +kernel) (zM (m := 0x605728) n11B n11L (by decide +kernel) (zM (m := 0x675728) n11B n11L (by decide +kernel) (zM (m := 0x105728) n11B n11L (by decide +kernel) (zM (m := 0x35791a) n79B n79L (by decide +kernel) (zM (m := 0x369490) n34B n34L (by decide +kernel) (zM (m := 0x487207) n30B n30L (by decide +kernel) (zM (m := 0x864364) n31B n31L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n91R n91T n91z4 from zM (m := 0x587218) n12B n12L (by decide +kernel) (zM (m := 0x587298) n12B n12L (by decide +kernel) (zM (m := 0x864239) n23B n23L (by decide +kernel) (zM (m := 0x365490) n34B n34L (by decide +kernel) (zM (m := 0x487722) n30B n30L (by decide +kernel) (zM (m := 0x749436) n48B n48L (by decide +kernel) (zM (m := 0x361490) n34B n34L (by decide +kernel) (zM (m := 0x367490) n34B n34L (by decide +kernel) (zNil))))))))) (show GoodSlices n91R n91T n91z5 from zM (m := 0x481722) n30B n30L (by decide +kernel) (zM (m := 0x688533) n23B n23L (by decide +kernel) (zM (m := 0x868528) n34B n34L (by decide +kernel) (zM (m := 0x361942) n35B n35L (by decide +kernel) (zM (m := 0x487702) n30B n30L (by decide +kernel) (zM (m := 0x864982) n23B n23L (by decide +kernel) (zM (m := 0x481702) n30B n30L (by decide +kernel) (zM (m := 0x688503) n23B n23L (by decide +kernel) (zNil)))))))))))) (zAppend (zAppend (show GoodSlices n91R n91T n91z6 from zM (m := 0x841762) n30B n30L (by decide +kernel) (zM (m := 0x309674) n48B n48L (by decide +kernel) (zM (m := 0x186543) n49B n49L (by decide +kernel) (zM (m := 0x25748) n32B n32L (by decide +kernel) (zM (m := 0x831346) n22B n22L (by decide +kernel) (zM (m := 0x301864) n32B n32L (by decide +kernel) (zM (m := 0x77528) n61B n61L (by decide +kernel) (zM (m := 0x68052a) n89B n89L (by decide +kernel) (zNil))))))))) (zAppend (show GoodSlices n91R n91T n91z7 from zM (m := 0x864313) n37B n37L (by decide +kernel) (zM (m := 0x685308) n14B n14L (by decide +kernel) (zM (m := 0x482715) n25B n25L (by decide +kernel) (zM (m := 0x685833) n14B n14L (by decide +kernel) (zM (m := 0x864623) n57B n57L (by decide +kernel) (zM (m := 0x705930) n14B n14L (by decide +kernel) (zM (m := 0x708252) n14B n14L (by decide +kernel) (zM (m := 0x183650) n17B n17L (by decide +kernel) (zNil))))))))) (show GoodSlices n91R n91T n91z8 from zM (m := 0x87522) n27B n27L (by decide +kernel) (zM (m := 0x185633) n24B n24L (by decide +kernel) (zM (m := 0x187434) n17B n17L (by decide +kernel) (zM (m := 0x24864) n38B n38L (by decide +kernel) (zM (m := 0x186526) n17B n17L (by decide +kernel) (zM (m := 0x685803) n14B n14L (by decide +kernel) (zM (m := 0x864613) n57B n57L (by decide +kernel) (zM (m := 0x864153) n50B n50L (by decide +kernel) (zNil))))))))))) (zAppend (zAppend (show GoodSlices n91R n91T n91z9 from zM (m := 0x815673) n24B n24L (by decide +kernel) (zM (m := 0x816573) n24B n24L (by decide +kernel) (zM (m := 0x87502) n27B n27L (by decide +kernel) (zM (m := 0x185603) n24B n24L (by decide +kernel) (zM (m := 0x307658) n17B n17L (by decide +kernel) (zM (m := 0x184526) n26B n26L (by decide +kernel) (zM (m := 0x21864) n38B n38L (by decide +kernel) (zM (m := 0x181742) n39B n39L (by decide +kernel) (zNil))))))))) (show GoodSlices n91R n91T n91z10 from zM (m := 0x297050) n19B n19L (by decide +kernel) (zM (m := 0x537598) n19B n19L (by decide +kernel) (zM (m := 0x864923) n19B n19L (by decide +kernel) (zM (m := 0x861245) n40B n40L (by decide +kernel) (zM (m := 0x705389) n19B n19L (by decide +kernel) (zM (m := 0x184723) n28B n28L (by decide +kernel) (zM (m := 0x861215) n40B n40L (by decide +kernel) (zM (m := 0x705319) n19B n19L (by decide +kernel) (zNil)))))))))) (zAppend (show GoodSlices n91R n91T n91z11 from zM (m := 0x184713) n28B n28L (by decide +kernel) (zM (m := 0x631048) n28B n28L (by decide +kernel) (zM (m := 0x817124) n28B n28L (by decide +kernel) (zM (m := 0x187124) n28B n28L (by decide +kernel) (zM (m := 0x811724) n28B n28L (by decide +kernel) (zM (m := 0x17295) n18B n18L (by decide +kernel) (zM (m := 0x650620) n0B n0L (by decide +kernel) (zM (m := 0x5633) n3B n3L (by decide +kernel) (zNil))))))))) (show GoodSlices n91R n91T n91z12 from zM (m := 0x7347) n3B n3L (by decide +kernel) (zM (m := 0x5603) n3B n3L (by decide +kernel) (zM (m := 0x6134) n4B n4L (by decide +kernel) (zM (m := 0x106134) n4B n4L (by decide +kernel) (zNil)))))))))
def n91C := (IC 160 (IC 80 (IC 32 (IC 16 (BC (C 16 536870912 17 [0x280000013000000880000040000001e000000e000000680000030000001200000060000002800000100000006000000200000008000000000000])) (BC (C 16 536870912 17 [0x4e000002600000128000008c0000044000002100000100000007c000003c000001d000000e0000006c00000320000018000000b8000005800000]))) (IC 16 (BC (C 16 536870912 17 [0x740000039000001c000000dc000006c0000035000001a000000c8000006200000300000017800000b8000005a000002c0000015800000a000000])) (IC 16 (BC (C 16 536870912 17 [0x96000004a000002480000120000008e0000046000002280000110000008600000420000020000000fc000007c000003d000001e000000ec00000])) (BC (C 16 536870912 17 [0xb6000005a000002c8000016000000ae0000056000002a8000015000000a60000052000002880000140000009e000004e00000268000013000000]))))) (IC 32 (IC 16 (BC (C 16 536870912 17 [0x48003082818a1d320008a8d0004605031428040022802001120900062c6000006200000308000018000000be000005e000002e8000017000000])) (BC (C 16 536870912 17 [0x80800201e40010c320010502040617a8001000820a287a0008e110008b3a800231d4001140a000860100082068002384400224da000c20500041]))) (IC 16 (BC (C 16 536870912 17 [0x3020b08d40008542000c4a5000604880020394001914200084390006550800200082260932000c699000603c800221b818588f2000d2fd00020])) (IC 16 (BC (C 16 536870912 17 [0x3020c6958238851a000cc990006537030a084400220140c302b9000225c800104b400080dc0c2800d000670680042828186346c042c00500061])) (BC (C 16 536870912 17 [0x1a800110282cd851a000c00a0b0611a800102e400110f200040990006905010b09582348532000cc6e0436105041b09b81850814114c20a06188])))))) (IC 80 (IC 32 (IC 16 (BC (C 16 536870912 17 [0x4c80033a6400190dc0c2d20d000452e8002082821d842a000ca31000662a800348282a184140c30ab10004305053b08282ad84dc108c2060a441])) (BC (C 16 536870912 17 [0x7023911b82298414164c2260af8137045b09b8225851a000c6220a065370443086400205ea000800a0b1617e800213d400198dc0d4c29900046]))) (IC 16 (BC (C 16 536870912 17 [0x9c8002286811e04dc0c28c6e0614437043b0994001841414ac2d9000612f020b20a82cd85ac1008a0a0a4612b01110954000844c14f025606221])) (IC 16 (BC (C 16 536870912 17 [0x6080020b24000858a0008b290004403021b0ae40011d72000d4b9000691a800119b40018c44166ca1e0a781348003097810d9152000c20604168])) (BC (C 16 536870912 17 [0x50453126400080140c5101a0478237031351e400104dc0c4d2a10006418800351e400190640d4cd7d0004437044b13b4001920a000886d00062]))))) (IC 48 (IC 16 (BC (C 16 536870912 17 [0x5046c09b4001a4120011a19000840504611018239800c0c11a75000423a800113f4001a9fa000d2fd000660a8003105400080da000d00500060])) (IC 16 (BC (C 16 536870912 17 [0x26800232c4001a4c20008c6d0006b0505546c94001101414b1a0a08a8d0c8004282821634140431a0a0a38d05050c684400228141071ab900041])) (BC (C 16 536870912 17 [0x504032824001949a00040b90004301040c482823e04141151e0a0aa8f05052c78282163cda000d4090008f00800358640021c02000840100040])))) (IC 16 (BC (C 16 536870912 17 [0x5042c09b4001041200102090008305041b50281aa0412000d449000674a80023ce400085ea000d40a08765368002182820d9414104ca0a06581])) (IC 16 (BC (C 16 536870912 17 [0x62800238240021414150423900020048001082822a0c1410b060a0aa8305052c18282b60c64114cc2e06861408002002822a0414111020a08781])) (BC (C 10 536870912 17 [0x1200110cd0006417046b40240021c141470a6e0866a010534531400110320010c0a0af85])))))))
def n91X := cutIndex n91Z n91C
def n91t : Tabs := (n91C.flatten.map (mkCut true n91Z),[],[[]],[1,3,4,5,7,9,11,12,16,17,19,20,21,23,24,25,27,28,33,35,36,37,39,41,42,43,44,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],[0,2,6,8,10,13,14,15,18,22,26,29,30,31,32,34,38,40,45,46,47])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91tp : TabsP true n91R n91T n91t :=
  mkTabsP (cutsGood n91Z_ok (by decide +kernel)) (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91cfg : Cf n91R n91T n91E n91t 330 43 21 n91X := mkDagCfgOf n91B n91tp (cutIndex_flat _ _) (by decide +kernel)
def n91h : Code := (J (J (J (J (V 62) (J (J (J (V 175) (J (J (J (V 190) (V 4)) (V 152)) (J (J (J (V 148) (V 164)) (V 228)) (V 10)))) (J (V 112) (J (J (V 126) (J (J (V 301) (V 207)) (V 120))) (V 324)))) (J (J (J (J (J (J (V 218) (V 276)) (J (V 310) (V 320))) (V 77)) (V 183)) (V 116)) (V 71)))) (V 50)) (J (V 1102) (J (V 52) (J (J (J (J (J (V 216) (J (J (V 322) (V 334)) (V 41))) (J (J (V 307) (V 51)) (J (V 63) (J (V 6) (V 172))))) (V 44)) (V 82)) (J (J (V 161) (J (V 178) (J (J (V 34) (V 98)) (J (V 95) (V 159))))) (J (V 49) (V 181))))))) (J (J (J (J (J (J (J (V 176) (J (V 39) (J (V 17) (J (V 75) (V 57))))) (J (J (V 238) (J (J (V 96) (V 132)) (V 302))) (J (V 174) (J (J (V 165) (V 91)) (V 139))))) (J (J (J (J (J (V 131) (V 314)) (V 3)) (V 224)) (J (V 111) (J (J (V 48) (V 114)) (J (V 144) (V 171))))) (V 25))) (J (J (J (V 20) (J (V 76) (J (J (V 244) (V 256)) (V 241)))) (J (V 277) (J (J (J (V 72) (V 133)) (V 217)) (V 254)))) (V 97))) (J (V 53) (J (J (J (J (J (J (V 11) (V 136)) (J (V 170) (V 227))) (V 179)) (V 58)) (J (V 220) (J (V 129) (V 293)))) (J (V 45) (V 36))))) (V 68)) (J (J (V 21) (V 78)) (J (J (J (J (J (J (J (V 284) (J (V 163) (V 79))) (J (V 246) (J (V 146) (V 156)))) (J (V 73) (V 74))) (V 9)) (J (J (J (J (J (V 158) (V 154)) (V 22)) (V 187)) (J (V 215) (V 23))) (V 107))) (V 85)) (J (J (J (J (J (V 291) (J (V 80) (V 55))) (J (J (V 117) (J (V 166) (V 186))) (J (V 99) (V 155)))) (V 86)) (J (V 140) (J (J (V 149) (J (V 40) (V 245))) (V 93)))) (V 30))))))
def n91d3 := F Wd 591 (Y Hw 607 1024 [0x5fdb4b2e1e58c60658c830990f90023e270])
def n91x3 := (B n91d3)
def n91d4 := F Wd 591 (Y Hw 607 1024 [0x4a8038f7a86b3cc3ea2a81f9d18c128c810ea20c61321f50d4317a0fa8fe24a1e2e866a3f892078dc1947432ad937823f9347f0821347f19913a7f17c0270,0x5fdb5982a25e5b72318196dc8c81332c63095344e3b0927e66f047c62132db9])
def n91x4 := (B n91d4)
def n91d5_0 := F Wd 591 (Y Hw 607 1024 [0x4bacdf2cd820331c8f66f04cd81c1f1f8ea3e68018ba11f11d47c36193a9382109df28f8eef23f949d47f0bc13a8bfc08802e1e5e584c047c3cbcb09805a0,0x1174249f18ba11f1c4803ea49540fcea3e310c3883efd68361932eb37cfd79293bf5e4a5e832878da3d92e2a20ba1249557e7c751f1e00ea3e6881d47c6203,0x291200de95008e3701200e4dd5a3f2937a7f0bc17a3dfdb544e24c1ee5a3f281107dc9389287a3a3dabc92374f759b91f1a3a3dabc8704e0f2c8547f16e0f,0x348f7c9f9497deadd124757fd7f82207bab45fca0721ef5512149b8d8197f6d513937aa896a0a61ef51f941003de8c608f464091d18c27fc6f4f9a206e370,0x1abfcfe1781f57f9f1d47e39c17c3dcb])
def n91d5_1 := F Wd 591 (Y Hw 607 1024 [0x4bfc9bb6ea1084d5ba64edcdef9fada928f7ab0f30afbdea495426e2e849c1c43eeffaff07b0fb9040919be327ff26f446b15c4dea4c90d4ee5ee5d3f85e0,0x2870420f7a85b0358ae1e591230e3adee5d1c6f83dd151924670f7aa8235bb6f7a3d0544b51ef5512d42943ddb750ef95fe7e6f7c9f1fcdea3e2609a322a,0x5d191742261105d0bfcf8dcba4adca2a00cb215090066dce51c8deaa0b606b9b977eb1bdfad108268c8a925fceb72923a93fe4189d49ff74463ea4ff8cb74,0x33b91a4101137a90105489b974957f9f3444eb728957f9f1884dcde088e5a060f8fe751f1881a026590a92240996dc8c8065b725701ab74430218dc3dab,0xab74645d0898663d1ed131ec95152462e849ff1bd44abfebf3f3adca3500d426f557ea60])
def n91d5_2 := F Wd 591 (Y Hw 607 1024 [0x6a18095b918c12b72320437f6c7a0a83b951040999746304b08844a9ff0437c6544ffcee4fd01dc4a0ff1dc94f15fcd5e495384e8c61254d131b83a249fc,0xbfb6b30c37b958092fb0f818c24ffbeb72925503ef72ea3e35bde8f41512147bd5440808981ef721acf50f72e8c606e5d1900e4904b0655a281956448c474,0x258856e84])
def n91d5 := (n91d5_0 ++ (n91d5_1 ++ n91d5_2))
def n91x5 := (I 64 (B n91d5_0) (I 64 (B n91d5_1) (B n91d5_2)))
def n91d6_0 := F Wd 591 (Y Hw 607 1024 [0x72527524fe1862772492e4384689dde524b90ff0772c9497e772492a49f2547c705513b90ff3df05c3cbb90e4311f0f2ee4b9c9dcb09805a07bd47c7f8b68,0x121c248ef9493e3b9247803bbca48eff7ddc8f8fc7524f89007710e112f947c97791f92a3e24011dc87e2d81d47e283b9243603a925fe4eef2923a8f92e43f,0xa4f8dea3e3937b960f826f52704403307bdc872037b957e37b90d7937bb1d6afcdee583e01bc3efd6847737d06c3277796f92fbadffad60ee58d4941943ee,0x123d43838822c3dcbc8720372f25ce1301ee8ff7248ee4382707b8bc3248dee435e2d6f7b9246f508c230b50f56e990a461ef724e2e01f724ff8dee55f8dea,0x357f9f1c9bd49])
def n91d6_1 := F Wd 591 (Y Hw 607 1024 [0xe1f88dea497f937c9387a4dcbc9237a8f8dee43f1bd47f2526e5e583e09b97939dccdcbc9c97e6e5a4e0880220f2dfd5e49ff1d49ff3f85b07d49ff3f8458,0x1c9497e6f7248f527c8f4f8e0aa2f47bfb792717b0f7f6f24e24c1eedbf6e368f6e4b8f6e2f0c88e5e5448cbc93fe372f2afc6e5a49f1b97923f1b968f91cb,0x17568f91ee34c11e9f12008dea118464dcb4382109babc9237579be47acbd6ffd647bafb2f7eb447a8fe4a4dee4e11a27727ff07b13b93ff9dccdd5e4e0dee,0x17bf5ac942803dee6f91ee21c2477128195793372a27fc6e370f6ead24f8dea4f89006f4640472d99287b74a28823d2b811efd647b8870471b87b])
def n91d6_2 := F Wd 591 (Y Hw 607 1024 [0xe447b95139372f0e3ae6f90e1e937aa838edcdd5e592937b93837a382b8ee4430fb927fc6f524f8dea3e3937b9246f737f2526f72725f1003dd5e5928500,0xe496a4dea2ff250390f7b92429371b07b7f6f248deaa0b80726f7248deaa0e350530f72f223dca89c9bdc9cee4b70fb927ff17e0f7a927c6f51f1c4a03dcb,0x8fc726f5248f50e0be26e5d491ea1fe4be2207bdc92149bd2c032f75f447a905091b9790e406e5e4b91bd4b92a40dcb14411f23fc08df211ac6f524bfc9bd,0x707102a87bdc9738c587bdcabf1b9772e46e5dc4b97f91ea3e3fcf7dee5d1c1084de8e0840f44b03dc6d1edd2a48cba93fe37a935f8dcba91f8deaafc8e5d,0x5cba92549ff3e372eb357f9f1c9bd49])
def n91d6_3 := F Wd 591 (Y Hw 607 1024 [0x8dee4898326f7271b3137b9247b870f49b97711eef291bd47c6e5dc4b97f91ea3f929372eec1f04befa93fe7f0e80f72ee1c8631c1ee5dc91dc93ff82a8,0x3edc5e1711d1fd1417248cbb99bbca7fc6e5dc47b957e372eb2f7ca4f8dee43101b97712e5fe47a8f8fc6e5d65ef93e237a8fc506f524bf1bd4923d42308,0x52467137b88f7248de899231a937b870ed1374b964a4dee492e4ffe0f63b97dc89724ff8dea49f1bd47c477225c931ce4ee49c0bc0be1f721e40e31e1eedb,0x17b88f7248526fedb2e360f6feddc47b908047f6fdba5c88f72a21232ee66e25027fc6f708d7937a3b81c15c4dee])
def n91d6_4 := F Wd 591 (Y Hw 607 1024 [0x1492400dea2400e4dea3f92937a9386181c43cbb99b9513ff93b9270ec03d87bdc92149bfb79247527fcfe4dee496a04a1ef7794e25e1ef524f8dea3e38970,0x17bd493f85f87b977247724ff8dcbb8972ff1c2343dea489006f5090070be0f2ee5fe372ea3f83e07bdcabfc3a83dea49f1bd47c71300f7a86a038cc07bd,0x5f527fcfe1d81f527fcfe1861ef524fe1461ee5d47c6e5d14408dee47a8c9bd43821057dee8a8c8707d0f7b957e356e990e672f72e8a2071bf7bd493f8cd0,0xe23dde50dee491bdcdf23dc1b0c1bd582103d26e972c76e6f7796f8dd5dc8770e6197bf5ac6a4dea2ff0ef13757737c6eac8a190d17172cfa4dd5e5877094,0x172ee25cbfc8f51f1f8dee4ec81bb6ee0d80dcbf6e8d0a8bf1bdcdf13064dcbab0421376dd])
def n91d6_5 := F Wd 591 (Y Hw 607 1024 [0x3711cba6e823976280472eebe445c5de4970e819bbc8e608e700f6f238f6e5d65e8e819beeb7c731f5a1bdcabf1bdc8ab0372fdb8dc2b2f4db08957f9fc94,0x4fcdd5dc86e5dc47bbca47f37a927c48137bbca1a44dd5d45fcdee491304ddb7edc5e1737c77796f8e606e5d2397597be5bff58d5ba32e8e0f6e8b0f6e4b0,0x17a320447a906047a86a03937a870a61f47bdc92144e43dee490a3541ef72a0e1da1eedbf6e368f6e2f0b926777949ff9bdc935fcdd5d23df286e5d65ef949,0x6e49ff1d6e721c3103dee496a27a1ef524f8dea3e389e07bdc9237aa838d42943dea497f87787bd424181bd42308c9bd4382102903dea1c29835c1e448b99])
def n91d6_6 := F Wd 591 (Y Hw 607 1024 [0x174c88f55077038edbdcbb88f70f408f779437b92ec6f711ee4a899babb88f7795419bdc926489ba5ccdc39865efd688f47a0a83937b9242f0d47bdc938620,0x3724ff8dea49f1bdc91f8dee6f91c761997a6e865eebe88f51f1c9bd49c1081e8f7bbca1bdc95133745464383387bd493f8d807bdc846b9bfb7edd2e491ab,0x2e5dc47b908d7372c76188e973421122e438eb7bd438df87b9770e36a1ef7248526fede491d4bb492a4ff9fc0bc3dcbb9253e0f76ddc47bbca4cdeef2a833,0xcee49ff1bd493e37a8f88deaa08b604c18f7be597b0b84385307bfb72ea48dc9f1eddb7597be511ea4000e0841ee5d4387987bdc846b15c3dcbb871c20f,0xbd42e78])
def n91d6_7 := F Wd 591 (Y Hw 607 1024 [0xcee49ff1a44dee42ea09b97edd1a15246eff527fc68c8f6e95097f37a9237be5090627724ffba426f5246f51a806e5fb79047b757597a6d865ef942308c,0x337a927c6f51f15144ee49ff7604dec58197b15865ec54111ea80408526f524fbac27724ffbaa26e5dcdf1dcdf1cc11eb7feb4372ee48ee49ff1bd493e1b0,0x527c7524f9202399b9751f2144dee55f8b626f52060fc526f524fbb626f524fbb426edce447b95046f728e46f7216c0d7372ee6f8dee6fa2104dd2e42650,0x46e5dc4b92ecd3037a8a8037a8f8c4065ddfe472eb2f7c9f1f8dea1a829606e370a88e5d66aff3e2401ba5c9ef037a3d0541700ee4bb5240dee4f6019d4bb,0xd4bb1e40d40750f206a0480])
def n91d6_8 := F Wd 591 (Y Hw 607 1024 [0x5c5d0cbb6fd9643db8da3dbad63db8bc3dbad23dba7b7174565d2e65e910197aaa8447a954047a9520471742490bbeef95fe47aabf3e37b11865ef943501c,0x12c42b7464bf6ac890cb6fd964a8c474a86023a565d2ed7c95b919011ee56011d2b2e970a2095b92b821ba5cd1506add3248ee21c2ff1dcbfebf1babc8ab03,0x46e5dc3901b97597be5247a90307c6e5dcb91fcea4ff9f3404dc6e15246e5d492a4ff9f1204dd2e42c89ba5c9e21372e8c806e5d2b80dcbbf58dcbb88703,0x17a976b92a44ee49ff1bd493e3c09dc93fefa09dc93fe37a88f524f8c426f725cbe226edbb9232ee66ef29ff])
def n91d6_9 := F Wd 591 (Y Hw 607 1024 [0x5232efbbe53352ed3fe37f6e5d65ee447a935f9f9bd46a01a84dcba8720a609b8da3dba5c47ba0b097332ee4b93484dee4b94044dee4b97d44dcba972548c,0x5d6b1edc971edc5e1ede3e1edd691edd3db8ba2b2e9732f6220cbd88432f4880cbd36432f6120cbd2b432f60e0cbd83432f50a0cbd554223d4aa023d4a90,0x144b9408085dccdc4a05425c9fb09ff997721c829e265bfdc89724ff8dee4390afe6eaf2495627724a9c26e9723504dcba92fb09b8ba1976dfb2c87b71b47b,0x46d0fe2f07f37c5ccdc3a866e894337ddc31866e22033742619b8870cdd048])
def n91d6_10 := F Wd 591 (Y Hw 607 1024 [0x2472e96008f4630472eebe47a320437a58065eebe97637aa00037a906037f6d971b07b7f6ee23dc840541b97520a07724102665dc4a021be3db6ee49ffc,0x5ef779491a43dee481011303dcbb9be372ee21c0d5ba32ef5fb7564b065d58ec1974787b79107b2c43a7b4507b2247b2545c47f6f0f408e5d8a411cba6e8,0x5ea49540fbdea49f7cc3cb10add3217b977248d6f72ee23dc3d0437b951214])
def n91d6 := (((n91d6_0 ++ n91d6_1) ++ (n91d6_2 ++ (n91d6_3 ++ n91d6_4))) ++ ((n91d6_5 ++ (n91d6_6 ++ n91d6_7)) ++ (n91d6_8 ++ (n91d6_9 ++ n91d6_10))))
def n91x6 := (I 320 (I 128 (I 64 (B n91d6_0) (B n91d6_1)) (I 64 (B n91d6_2) (I 64 (B n91d6_3) (B n91d6_4)))) (I 192 (I 64 (B n91d6_5) (I 64 (B n91d6_6) (B n91d6_7))) (I 64 (B n91d6_8) (I 64 (B n91d6_9) (B n91d6_10)))))
def n91d7_0 := F Wd 591 (Y Hw 607 1024 [0xe1c41f737d0e4ee6fac941943eef2923a927c77248fc7779492547c9721f88ee498a64ee49cfa4ee491dc939293b9249721c97e7724e7be0b87dc97385a0,0x5ee438d44883dee49c0882421eefee5dc9237b911ee491c9bdc9392fcdee49c0880cc1ee5dc93937b90e18e26e5dc38eb9bdc870f49bdcb15f1bc3dee4214,0x15d83deef2923b927fc6f524f8dee4b91bdc923f1bdc859037178643937b9273e937b92725f5adef5097f8ba87bdc846f721160616a1ee9721c48c3dee4393,0xfd26f7248dee49c949bdc9392fcdee49cf7c220fb927ff0b60f7a927c6f532f524f8e1161ef725ce1301ef721c5e43dee49c0882f01ef721c5dc3dee42c8c,0x172f22397924972ff23d47c8f721f88dee498a64dee49c])
def n91d7_1 := F Wd 591 (Y Hw 607 1024 [0xbdcdf23abccbdcd197b9be88f72491d5e4247b836192937b997b9248f70e4bf37b92706f70e3afdfbd1ee5fb757997bbca48ee49ff1bd493e37b9247f8110,0x17b923f1bdc859037a28823dcdf23dd7d97a288447579248f51f23dc3f11bdc8cb037b8436037a84bf1bdc84581937b9a0e3ae6f721c6a4dee584089bdc923,0xe2fa1ef7248ddb7edcbf64a8b911ee5423dc923937b911ee4392937b90e67337b873b91003dee43937b997b9beb250a00f7579247724ff8dea49f1bdc9723,0x5ee49c2dc3dee491b97edd5e447b997b92a0e4dee4382b89bdc871d737b90e3b737b964a4dee1cee4430f7bafa1])
def n91d7_2 := F Wd 591 (Y Hw 607 1024 [0x87337b92725f2e83dee4b91bdc859037bafb2f451088f725c91ee42e023dc88f047b90b2046f7210a64dee438d49bdc870390e43dee42e01c9bdc871a8298,0x1f7def721c6243dee438c387ba5c846e5dc24281b9770c5326e5dc38afcdcbb871bf9bdc38df84a1bb7bdde52726f779592937b90e0725d87bdde52726f72c,0x2f7a927c6f532f524f8e0aa1ee5bfbabb997bbca48ee49ff1bd493e37b92e46f7223dc923f1bdc829937bbc88dcbb871d737b90e1e937b9273e937b92725f,0x91ee43f11bdc931c8dee4923dc84581937b92702f137b997b9273e937b9246f7223dc9392937b92702512fbdee447b90f20712d0fb927ff26f724e4be740,0x5eef2472ee65eef2925cbfc8f51f])
def n91d7_3 := F Wd 591 (Y Hw 607 1024 [0x5a937b90e0fa3b97bdc9237b911ee491c17c3dcbb88f7792396feeadfdc961732f77965ee428223dc97691bcac2e49ff1bd493e37b911ee491f8dcbb8725f,0x5ef725411bdc8629937b90e67337b90e37e4607bdc842982d07bdc871910f7b90e3201ee97223dccbdc85c047b8770237b844c1937b90e0ce26f732f721c,0x8e3526f724e7d26f7795837b967d2526f721c0e66f724e0dee1c75b7f37b9270bd01287bdc9389787bdc9237b92a0e4dee4382b89bdc871d737b90e3b6300,0x17bdc3a065ee68cbdde5247724ff8dea49f1bdc97237b9247e37b90b206f524f91ee4b923dc87e47b90b808f7223c11ee42c811bdc8429937b9a0e3ae6f72,0x17b92702f05e8])
def n91d7_4 := F Wd 591 (Y Hw 607 1024 [0xdc8719b0f74b90e751ef7248dee491f8dee43f1c2fc3dea49f1bd47c70be0f72ee491b97721c1f03dea49f1bd47c70710f7b9247724ffe0f61ee5dc9385e8,0x8dee42c0c9b9770e3ae6f721c6e04dee58db89bdc9381789bdc870f49b96feeadfdc6c172c946fdef721c6843dee44781c6803dee49c67c3dea12ff19d0f7,0x399cbdee438d187bb6dfdcbb90e4dee4381789bdcb250397bdc9389987bdcdf4372ee491bb6dfdc5e0fee9732f72b219b8d80cbd144211bdc8469037a84bf,0xbddb6fee5dccbdde50e1d61ee5dc92376ddccbdde50e4dcbb997b90e3ae6f721c3d26efee5dcb2515f7bdc950707d0f74b997b888088f7241c08dee42260,0x17a927f0c30f7b92726f721c75cdee439f428c3dee438d30])
def n91d7_5 := F Wd 591 (Y Hw 607 1024 [0xa23dc844c19377f72ee447b90e1e937b997b9beb1a93757721bdc9237577211bdcdf2396fee450b997b9a32f737d11ee44d0cfa4dee58770947dc93ff8760,0xbd493e37b911ee491f8dee42e01bdc8770376dbfb8bc2e4237bbca2680ddfdcbb910806f720a0dcbb88f7792396fee8d87f757720d80dee43481bd45f8dee,0x174b88e5bfbabb9a11eebe476dbfb96fef3f7f72285de48f711008e7007f72dfdd5dccbdc3a065eef2df25ccdcdf1cc11eb2f5bff5a1b977248ee49ff1bd44,0xbb6dfdce005fb72cc7b746c7b71787b45c7b71b07b])
def n91d7_6 := F Wd 591 (Y Hw 607 1024 [0x2f7b908531390f7b90e1dc1ef721c3b43dcbb963501ee5fb757711eef2933b927fe6f524fcdee491fcdcbb88f7796f8dd59141976dfb73807b727c1772c94,0x3724ff8dea49f1b92e1fdc8a0fee8fee3b0b997b8da0cbdd7d97b8ad0cbdc560447b90f208f51f11bdc924b92ec6391bdc849a037b909ec33e8f72ee58408,0x7217380dee42648c9bdc8702f0d47bdc870c40f7b90e3513d0f7bafa1c9bdc871a85287bd425fe1de1ef721c6b03dee438d587dc8639c4e83dcbb9246f2b0,0x1f288f72541c19c3dd2e447b912608f721dc0e3b6f7b90e35e1ef724cdd5dc47bbca19bdc92372dfdd5dccbdc3d065eef2cbdcdf447b92ec8f732f725411bd,0x5ee])
def n91d7_7 := F Wd 591 (Y Hw 607 1024 [0xa7c1eedbb88f77943377f72ee491b93e1fddb7732f73465eef288f72491ee480011bdc8485037b90c5326efee5d4382109bdc871ba07a3dee499bdc938338,0x4f20f7b90e3681ef721c6c83dee1d032f73444b92ed23b927fc6f524f8dee491f8deebe88f532f524f91ee43f23dc85c0237b908506f5097f81787b97721c,0x4da0cbdc56865ee2b0223dcd17647b90ee047725d8c72372ee12140dcbb86298eb7b8d82e447b91fc070c50f7b90e3761eefee5dc871400f72dfde3f1721c,0x25dc84f518f7b9090a30c70f7a870a60f7f6e5d4382107ba5c88f721dc0e0ae1ef721c70c3deef23149b93e0bb88e5dcd08e4b87f71b03fba3fb8ec2e65ee,0x5eef284f6137])
def n91d7_8 := F Wd 591 (Y Hw 607 1024 [0x48f53f808f5244bf9bd4237a846904189bd425fba626f7248dcb7f757732f779422c09bd4237a845803089bdc85d0137b9246f72a11ee4911bdc845b0260c,0x1b93d6042937b90bae26f737d0dee491b97711cb7f746c3fbabb9086c26f7248dee68cbdde511ee4911a44dee495104dea48dcbf6e8d0f6eaeb2f5a223d4bb,0x12dfdd5dc923b927fc6f524fc526f72493426efee5dc846b9bbfb977212104dee491c9c2561268958498256125877f72dfdd1c0feeadfdc6c17223dc8fe047,0x2f7248fc6f72164473376ddc85e01372ee491bb6ee424289bdc907022d89bdc85dd1376ddc84cc1372ee46589bdc85dc137])
def n91d7_9 := F Wd 591 (Y Hw 607 1024 [0x5cbb997b87a088f725d91ee65ee4a82e01bdc9490372dfde4317223c0dcbb911ee4bb1640dee4f501bdccbdc950770337bbca25c97691bd493e37b92e639c,0x5fdd5dc878037b911ee491880dcbb88e5bfb8da1fdd5dc88e5dccbdde52479585cbfc8f51f1f8dee43c852c0dea65ea49f1200dcbb920006efee5dc8ff03,0x95606e5fb71b87b757597a6d865ef9447a976472efb7be532f52ed2477fabfcf8dea23d43c81a80dea65ea49f2400dcbb911ee4bb5c8dee46981b96fee8f0,0x3725d8f2065ddeeef293fe372ee43901b97727e40ddfdcbb911ee49afc6f72])
def n91d7_10 := F Wd 591 (Y Hw 607 1024 [0x91e95c09737c73047acbd6ffd647ba0f086f75f65e8a212ec6f520c06f597b92a006f727f80dd2e4a8376dbfb8da1fdc5e0fee9732f71101246f77943c81c,0x172587b2247b2545c472e9ba08eaeac008eaec4e08e97342397edd5dd7c8f464047bafc3608e8fe4a8b997a58065eebfe48f74300973436011cbacbd68288,0x6a49f1bdc9723f9dc93fe6809bd493e2409b97721bdc9762c89bdc8590f489b974510372ee23dde5be356e8cb97edd58ec1974787b74707b74587b2c43a7b,0x17b92478137b925f2137b924621372ee23dde48e5bfb8da1fdd5dc92379585c93fe37])
def n91d7_11 := F Wd 591 (Y Hw 607 1024 [0x66e5dc8721377f72ee49afe6f72495626e5fb71b87b757597a6d865ef9447a97691bbfd49ff3f37a927c901372ee437b92ed73377fb92e4d2137a972548c,0x1cdf23dc56823dc85023dc84023dc560437b8740cbdcd12ec6f728140dee44981bdc953037b92a206f520a1332dfe450feaee66e25032f2b0bbca25c9769ff,0xfb7f6fdba7b72587b71d85c47ab00239770e808f712808f4b00472ee6847b8da047baf91db6fee5bfb9661fde7f732f70e8197b9a7923dc44023dc6c823d,0x2edbf6f2407f727c3fbb6cbf6e368f6e4b8f6e2f0f6e360])
def n91d7_12 := F Wd 591 (Y Hw 607 1024 [0x2f724851ef779423487bdde508b01efede49c])
def n91d7 := (((n91d7_0 ++ (n91d7_1 ++ n91d7_2)) ++ (n91d7_3 ++ (n91d7_4 ++ n91d7_5))) ++ ((n91d7_6 ++ (n91d7_7 ++ n91d7_8)) ++ ((n91d7_9 ++ n91d7_10) ++ (n91d7_11 ++ n91d7_12))))
def n91x7 := (I 384 (I 192 (I 64 (B n91d7_0) (I 64 (B n91d7_1) (B n91d7_2))) (I 64 (B n91d7_3) (I 64 (B n91d7_4) (B n91d7_5)))) (I 192 (I 64 (B n91d7_6) (I 64 (B n91d7_7) (B n91d7_8))) (I 128 (I 64 (B n91d7_9) (B n91d7_10)) (I 64 (B n91d7_11) (B n91d7_12)))))
def n91d8_0 := F Wd 591 (Y Hw 607 1024 [0x165ee438ddde8f7b9246f7223dc92381107bdc9237bbca1c9bdc871d737b90e7d26f721c6ed6b7babb90e2e21eeaee4389087b97721c1bc3ee491dc92380b8,0xb2f7794382007bdc923757997b9a32f779447b92446f7218a64dee65ee438eb9bdc87068137b90e7d26f7223dc872526f721c6fe6f721cea4dee439efcdee,0x721cfa4dee58dffbef72ee2397732f734447b92ec46f7218e46f7218a64dee438dfcdee4381289bdc873df6edef7794385d87bdde50e1741ef721c10c3dee,0x11c9bdc871d737b90e7d26f72c949bdc871bf9bdc873a81287bdc870600f7b90e1181ef7248dee447b924725f7bdc92372dfdd5dccbdde50e4dee438eb9bd,0x5ee68cbdde511ee49])
def n91d8_1 := F Wd 591 (Y Hw 607 1024 [0x597bbca23dc97647b91fc046f7210a64dee4386409bdc871d737b90e18a26f721c0bc4dee439f49bdcb251bf7b977223dc97639d47bdc9385e87bdc938128,0x1bbca11bdc89a037b906c326f72c0bc4dee447b90e7d251ef721c28c3ddfdcbb90e2bef7b90e0fa1ef732f7794381cbdee4389987bdc92372dfdd5bfb8d82e,0x57647b92446f7218e46f7218a64dee438178fa3dee584087bdcb1a70f7b9266e5fb79ffb757edc8a1711ee6847bbc91ee6fa1bdc97637b9246e5bfbabb997,0xbdc9237b9a32f77944b92ec8f7248e05e1eefee5dc870f47bdc870670f7b90e351ef721c4e83dee491b96feeaee65ee6888f72])
def n91d8_2 := F Wd 591 (Y Hw 607 1024 [0x639c3203dcbb90e18e1ef721c7003deef2866e5dc472dfde7f732f734447b92ec46f7218e46f7218a63adee5dc870680f7b90e3721ef721c3c83dee438db0,0x337b919626f7248dcb7f757732f77943149bdc849a137b908526f7210d84dee423489bdc8544137a84bf9bdc8458137b9089826f7213d863dee68847721,0x46f2b0b927fc6f511ea49f1bdc97237b90f006f7223dc923f1bdc85c037b911e06f721640dee43b819bdc9237bbca25c97631ccdcbb9090a26f77942660,0x5dfee36011e8a208f737c8f715a08f71ae08f715810dee68cbdde52ec6f7224c0dee48381bdc9530372dfdd5dccbdde511ee4bb48dee43c8])
def n91d8_3 := F Wd 591 (Y Hw 607 1024 [0x5c8a1edc6c1edd3db8ec2e2396feeaee6847b8da047baf91db6fee5bfbcfdfdd5dccbdc3a065ee69e48f743408f711008f732f77936411ee85811ee56421c,0x6e23dc3a023dcd08f779437b92ed3377fb927fe6f524fcdee4b99bdc923f9bdc8591376dfb727c3fbb6cbf6e598f73f9087b725c7b76dbfb96615fb71787b,0x172fdb9663dbcffdbab])
def n91d8 := ((n91d8_0 ++ n91d8_1) ++ (n91d8_2 ++ n91d8_3))
def n91x8 := (I 128 (I 64 (B n91d8_0) (B n91d8_1)) (I 64 (B n91d8_2) (B n91d8_3)))
def n91d9 := F Wd 591 (Y Hw 607 1024 [0x38f7b90e1901ef721c75bdee4383407bdc8702f0f7b90e7d1ef721bdc87251ef721c6fdef721cea3dee4381287bdc873df7bdc871bb7bdc872f47bdc8716b,0x2f724cdcbf6f3ff6eaee23dcd08f779437b92ec6f7248cdee431ccdee4314])
def n91x9 := (B n91d9)
def n91d10 := F Wd 591 (Y Hw 607 1024 [0x2f721c])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n91L : Lo n91R n91T 11 := by
  have f3 := S n91cfg (nx := B []) (nl := 0) (Z n91T 2) rfl rfl
  have q3 : L n91T 3 n91d3 := (f3 n91d3 (U 2 512 []) (by decide +kernel))
  have e3 : 4 = n91d3.length := by decide +kernel
  have f4 := S n91cfg (nx := n91x3) q3 e3 rfl
  have q4 : L n91T 4 n91d4 := (f4 n91d4 (U 2048 46 [0x29a530a594c29852c188c82940c464031]) (by decide +kernel))
  have e4 : 23 = n91d4.length := by decide +kernel
  have f5 := S n91cfg (nx := n91x4) q4 e4 rfl
  have q5 : L n91T 5 n91d5 := (A (f5 n91d5_0 (U 2048 46 [0x3586c0d654c1a94f29c154a503106252ca814c29c534a78c80aa11c3a8c31b8570ad95b0a80540a847]) (by decide +kernel)) (A (f5 n91d5_1 (Y n91h 1102 2048 [0x1a1c1b1152447951454d1544f8602b9f3e7ddcf9f3e7d905795a0f3e7cf9fb7dedf3f6fdbc3620d88ad22b490fc155421d087421d1dc47232b2b8]) (by decide +kernel)) (f5 n91d5_2 (U 2048 46 [0x110b01582b257caf15f2ae578ab1602ba574ab950]) (by decide +kernel))))
  have e5 : 157 = n91d5.length := by decide +kernel
  have f6 := S n91cfg (nx := n91x5) q5 e5 rfl
  have q6 : L n91T 6 n91d6 := (A (A (A (f6 n91d6_0 (Y n91h 1102 2048 [0x4a7a51c61c254539e1419a850a1428514392c4791e6666b7a5b87c2f170f8af22b6b0f32549419332968a52992948c899133322644c89913226470f034ae,0x957454d15a5c71c705352872471c1929ea8711d064d43923f0e47be2be8cf8e1c95c421908650644322a296f632989cb972e633198cd88c94f49a1c6a30a8,0x162c4998b0a2c69c96245913972e470a1c29640c0182c8965cf0ce4cae22b08a7a2b89256150e2a68dcab9f1595c70f8b0233e3872561392b88aaa2ac8aa2,0x1982de929982e0929bcc85e640266e5a925f5cb5a4cca8dc21e936445b507bdfb36f6d98a1e91c341e9367390ebb4204ef2da0875dddb9b030e67dacd96449,0x221d194b54a52b3092dcbb234d3e7d30f9f3e2da8b627c06d3e]) (by decide +kernel)) (f6 n91d6_1 (Y n91h 1102 2048 [0x458aa3314a7899e2e48e6368a5c91ed14a62da058a9684b92da0df1725c718709987a4fb8e33ff687d30a873e7c466ae24f0c65a343e2fb1323fb13c7862a,0xe7c3ee34497a425d55bc41c33ab7b20712b2033a0ceac8b20712b207127219d1615642cacdc3892cdc5d56750a8ce65d7e31cacce5e5672e6856ab31668d,0xe7cf773ee7dd905ed5ddddb690f53edb2db6a0f6edb6da83d21ebb36cfb6ed07b41d07bbbbb41e7dcfbb2033abbbbb9e5d91b2538baa362b397745d967,0x11c4ac841c33aa9a5e927f1cc5fbf1d445e11ca571754725672f08ba2]) (by decide +kernel))) (A (f6 n91d6_2 (Y n91h 1102 2048 [0x469218e863a7c31d1983460d1c3475a0eb419999db7724925d43982460518054bfaa0a917e565f902a5787d78bba9d1e5f51c54a0beac3d417d552c19d54d,0x78ce6f53e3888de2c3e79935e843a3320846a49d9fb3af77f78cb432d3e7cf9f0cb46113e]) (by decide +kernel)) (A (f6 n91d6_3 (Y n91h 1102 2048 [0x27fbf1d330cb398559ebefd9ccc32ce61567ce1b906e41b906e41b908a666619430a8e57c61971c06e4e43d27c67c719ff8644fe30a9439f39ba5389f8642,0x3c71fb8318b8867971c71c18b5c713238e26418b5fe3e3b10ce46352529939fe4a6b4188493310942661d284f3a529939fead061d1a59270df01b4f80da,0x78e38e2db78e2f1c71c5bc0bf56f1c714672]) (by decide +kernel)) (f6 n91d6_4 (Y n91h 1102 2048 [0xdb1c9934bdcc4e1c50e541c50e543990e84a1458b17364f0ab324ad027792f51d7b944c1c347851cf470d00e64500fc676caf31ebf1d05c7e3748edd9e767,0x3b440d293f8cc2cea1cf65da23265906756af1954bd4caa83a95ba7e224c332d3e9e2f1955f3288c9a]) (by decide +kernel))))) (A (A (f6 n91d6_5 (Y n91h 1102 2048 [0x567f427b9ae1c29640fa350870a591c4871235096470a59fb9b22c8baeb9640c4274d64a6dce66967c2a150a1cfc67cfc71630d8332942a1e3850a1e3833,0x2bce57838a0e2838a32eacb606650332b937591640e256406641991a95640665641635642c8e2564162572f32697db507ecdb7328adb6f6ec9c281c36461,0x97559f3f1767ce79f097d466967cfc7175c66d96cffe1e91972461914f46651a84c2a3308f68a7b450e0d29826611de037250fc752b4c125eb57b68b6e5e,0x411ae1799b466d61ff7b1cc90f9de67796cd916cd91bc7d26696d066652434a30d8b3e7cf9ccd2]) (by decide +kernel)) (A (f6 n91d6_6 (Y n91h 1102 2048 [0xcec3d9ace76ce1cd42bdc5b9e45733ca75e733a8ce9945f338847205eadbc19c45f971c4c8e38e38e38e0cda10be64085f662d5bebae536e57af338810a3,0x25411a35a75ef37745ddf38caa1d48c926c98c4685199f5b46d0668120e06815ec139f3e7cf3b3dcea33dfd346b8fc69ce6a1bb8819969c9aaf373b0f6681,0x67085088fd9ccbace65d1df4d9]) (by decide +kernel)) (f6 n91d6_7 (Y n91h 1102 2048 [0x533a3269d466331972e5cd8e8e88c460cb234ea3187de8b6db632699464d2af372863319b8752e0d224a5cb960dca150b972c16ca844396c8865878714d9,0x133330941ac45d911d9c43a3b0e421a30e8e0c99ffe0612835690e6a919d5c1ab4873548d0ae0d4ab9a856be6cb6590ec87643c7c92c897cfc6545673e0d2a,0xa86c58b0a1fc6b92835a8bba35ca72851394283ced9]) (by decide +kernel)))) (A (f6 n91d6_8 (Y n91h 1102 2048 [0xdd71b64cd23c7b0e6b161f87e38c3f0fc3e1ea1e1b26d936c9e3cfa64f1b2587cc8c753278d8a50be5187f66c63aaa1ce5491af48787c4621d19959db2d9,0x36b36b2b33ed656564eb264dba7915bb487aecdb76db690f56d3ed6566ecda2bb59b59b59596b6596b66198a305a95d0f362aff82e59d1b0532274e9d74e,0x6ef726aaecd02bccdddeef7bbdef73b2bb36dddbb67db6f66dbbb6dbdb6f47474747401d5d06cd284ec29f6b3776b2b33ed6667b376b33ed6566ecdaabb59,0x97859f8314b3989561cdbb6db6a0f6cca66666db6eeecdaa9f77777641dc577766d16df777b7dedfb7dcfbbbb0ccaec80cc88e43cd9ab6e7995ddeed0fb,0x1495c4a14a6b41ba4692ca8ddabae2b48dbae3850dc5691ba469b8f683980d28aca33708ac23308dc23868a9a3108db2]) (by decide +kernel)) (A (f6 n91d6_9 (Y n91h 1102 2048 [0x2a150a838c8b6218ebb23212850e7519cce123328c423e3850f93e382ba8e125070528b047b654285138ce02a83db3299999b6dfdc66fd1bf46f924d8cdf2,0x1320ae182ae0f8aebae3f266911e5a571c707b8e0db2e381a28612e143c0c245811c3457d018460612838e8c6223c79f3e2da8b727cf9f1e3949f0c7478e4a,0x2871a28f1a5959fc2592783a4bf7e73c1d14fb8fdc19cd4663d1ce4cc9498347091cd47011cc577cf9f252f937398929a83db3299999b6d2d08e422bc8e22,0x1983b9e25e91d3432d1e439cb487]) (by decide +kernel)) (f6 n91d6_10 (Y n91h 1102 2048 [0x565f3e7cf9f677d74ccccccccce75959e0eaa2e6b8e2f1c71c716db78a60117f5c706391d44f9f3e7ccd7bfe3a68e72d1e6351d04f8487cf9f3e7c245ee69,0x5294de6533294ccccdceca4a6a0f69714918e8e2aa9b534eaaa795190e321c64390e75d17c477521d0e32d28bae5959321c913ac8bda3b89229148a8bae59,0xd3c28f02a259707811815c7178e38e38b6dbfa77d5dbe06653896d41cb7a3988c22392bb369e657a76d5c76953b2a8c7476153cc929bbe4be4a5f3eb9da49,0x96647890c64309285426455d62c28b9cb960b0542a1ecf66decf6493224e8932bcf9ea37b7]) (by decide +kernel))))))
  have e6 : 681 = n91d6.length := by decide +kernel
  have f7 := S n91cfg (nx := n91x6) q6 e6 rfl
  have q7 : L n91T 7 n91d7 := (A (A (A (f7 n91d7_0 (Y n91h 1102 2048 [0x60cf1c419333832d065cb30760e60c1d983b11e4791e47cccc94c4e048f23c8f23cca5a33333333333333666666666666633333666666666666663636666,0x13332a69a0cb9693c9e4f27393c9da4ed33279399999adee70395247793ccdcb1223c8fc0e666b799999b039693c9e4f279398349d9839999d0e30c583ccbe,0x1323c8f332b288f332a48cac2bb61623db8672c569361c387091fc704795c5065cb96649b333333333e93c9cccccccca9a72551195258c9df3e2d4b8e0a8a,0x247b3393372ce59ac33333716878bddf5a1bc19e388327684cccccccccccccee9ba60cf1c260ca5ca4d8ed0ddad0da16b42dc35a16b42c6934b5a163b4277,0x19898069869839a266657541935bce65f4d1c60cf1c41933383260e58b4269a3344c268b4d1623c8f1629c91ee5cb96672ce5b0be162b095b447b9e08fe08f,0x151065461d415946666678f283c7941e507941e507941e3333350a14289998bcccc5caaa23c8f1728ce60ccaf23a1c667438ccccdc96040d0658ac239898,0x265613962d09a62626260e6261a6188f2c28c0e0ce072c08e0c9c192b4ac4ccc9e3c78f1e3d8729eb0e57d19e333333332ba8cc8f3333c2a30a872a0b0a,0x96346479e15185439505a52832b28caba51c283c7941e3ca0f283ca0cf19e51c2850a14287d313066659516446654d19be7d3189565c702e51999534e4b3a,0xe194a529c338456a15ab091fc704791e47b30ad42b511e5a51c1932d08aa22ce988f72ce5998ad26666666b0cf9f1e3c678ccccccccb2a3e0f707b82a0b8,0x2062eeec0c5ddb9bb6b6bbb05beed9cde19733ec2c02ef8670cdc0c0180300600c16d4060b62c338640c0184a4b5a61bc99c96e45bd0182de92e52e5ce19,0x17c8954938d17cfa6297145d11cccc817540811724bdd2fa5a7f365c502e6586ef60eb2e48b8a2e6af7760ebbbb4d690281b06887b30dbbbbb030062ecb82,0x1c32d0de44e1964e5ed17645e502e40b925992f9f5dc7173e7d305e954c7a5dd17a46f9f02e5274db5ddcebfddd85d92eed8593cf43cbc205ca602c093be,0x1bfddbba1764bbb616f68797e45fd5c044a83da009b6da5f5766db685bf66d01abb36e1f6316db529b5ba20b6db43cd0e14db5ddcebfddbbb29cc37870d9a1,0x260528d9ddddb64b2369461815a7f3430d93c99703332c09dd0bd3a72f1174bd75d75cbcbdd1198ccee89d6704054079ce672f2f59d75bddcbfa4db5ddce,0x9b64f285078cdc0f9997d9f3e7e38bb3e1c39f1322667219c89664c3bbffe3ef1f3364b2598b33425322725c9136d72eebfddbbb2592da1ea2a367772781,0x193c9ed0f3bf0269b6bbb9d7fbb7765396f0d322725c9136d72eebfddbbb2592f46a70dfdf8cf130303310eb8e01c084c87efdf9813f9387f1e3c6679f39f9,0x19d9cce73673b66ece78c4a43c3e2188bce73ba185452d19133390e19c92259930eeffeebc7ccd92c96db6d04dacd6dd9d7f6db42d92db6d98af8652c4d0a,0x9ecfc719cc42b903dd75c1f15d9f39e50a2ee38734ae7389f0c443115d9f3e7baecf38f679d3b398753a74ebaecf9eeb8f285138f4e6a0a735253b3e7f2d9,0x14da1bc30fa8c92be198644a64b218f5278f868be9649d83c999605cc6aba1eb418b5f929fd8e29b98c494dd35a38e12ef925dfa4e38a7f7efc9c7f1e314ae,0x279db387399852e1935666dcb668c340a97c528b15b4433e8cba40f4bfac36e6555a1b999c3386665107d46664d5ef225992663478e01721a20b93e7d249f,0x37bfe33fd73be1b999b81b16028a7033e7ccfe6ba7f7efc6667f921fa64cca3d873c79ccf3a073c384ca233248ccf285078cdc0978533339fff9d9f3e7333,0x38dc9687e38d9dd86a57207658deceeeedbbb2f10a28ed0f332accc23332a8e5c28a]) (by decide +kernel)) (A (f7 n91d7_1 (Y n91h 1102 2048 [0x1e3819086897b4f9f7efdf9b14fe4e1fcf8cda3c78ccf399e7e38340f870994466491e50a0f198d12f29f3ecf9f3f1c5d9f0e1ce6694c43428c9aafac9e5,0x99a46591a25219541d963898b646768d17d648689626470991c321cc3866326198e3243b75d6c9661b0d1215aaa70d7c6757e33fc678a1f13c70e13b998d1,0x138e8d3ab6d7cfa4ef8cdf21844fd3e7d515293e8f9f66a13eb41e4374aeddb77776773eee8307f06667df1c643208cf2c71c7133a8c8a333388c723368c7a,0x4d0d4e19bc86e026b51a856e6cd494e424b28e54ec7ca9944dc361b356ef2e1a83cb6da36db6dedd29b6deda36d96da94db5f3e7cfa4e6a53e35090741e4,0x26c55a26c15cd92b6d390ae94df0ca6e686d1b46f772a0925350796d01b643280db65b4d92a6cd29f57b6c96d01b6db6d4e2a4370135ea80de5790dc04d72,0x15bd7cfbd5f6a0f2da036db6ded00b59ad9406fedb6da16f6f7977d2d1b45f5df3e7cfaf7b529bb5a167c9bbeb478e1f48f8cdf26f74c8507c3283de4b46d1,0x32db68db6db6d04db6f6d1a016db65b6de85eb6c62db6dac51745bd119b7a2da03d737f6316db404daabb6e0c708b86889e838fa40219d5d7b2bdbeb7567a,0x9b859f39ad4f9ab23d32a0f2899993d339f3ce99c3ce6c99b673ccb0659ea0f2db18b6db6db6cc5b65b69db6dcb6ddb76db6805acd6ca037f6d0b7b6db507,0xddddcfb9f776b3676bee7dddbb29bf52dbb76dddb6db6d6caa7dacd6ca037f6d9f67db6dc428a01370ae9b34d8546bca9e3d9df4ce73c6e51a546d900cc9e,0xcb25929bd53e9be483d86fd401a0367d9f6cb2dc507bbb92ecddab46eddeedb9c8409bbbbb9f7761773e7dcfbbbbbb260ae667dd86746bd4cb694b376b7cf,0xd3b6daf9f3e7d50796d358abeb6beb6db316d3b6cb6db72db76edb6dadd526d66b6501bfb6cfa76db6490050741c064927a0e83cf9240101010196592c965,0x2f9f3e7c78e1a34c8e0a01013c70967cef8d6a7508f3e507943e7c79f67cef8cdf5dc70fb3be60eb3d41e5b406cccc80ccccdb6db5c7a4dacd6ca037f6d99,0x35f3ac6db25b406daed55b6dfcf9f7e3548e227cf9f3e3568e327d8e27157efd7be2f9e2ae387dfbf3e337ced125f3e79a90ef93f9f3085f8f1ecef9f67,0xdeef8536d7773eff76eeca72de1b734368da37394af7c374b326f86effeea94da6870d96f30cdef86d13928d0c4dea0f2da037138a804e12352adc65b4d9a,0xcf0139cae9cd40d7a7429db406da036d96d398a9cd494dacd6ca037f6db6db5346eab0e6ab6960a75370d0b8ecfa03768080db6dddddfee7d80dddddda37b,0x6de9db6d96eddb6d6d8a7db64b6db96eddb6db5b5abdb64b6db6dbb6ed9f6db6b4fadb15d9f67db6d0b3edb680cfbbb6e8090a56db6db6f7db7f6da475bd1,0xdcfbb44e8ab44e92b46eeeff73ee7ddce0aeae75ddddd774ebae59b48dddcfbbbbb59b3b5f775da03456a3a0804e7a396adb69cd55ef24dacd6ca0378b6d,0xda275d11c477ff7fbf3e691c8791c87ddeeefcdb77a7455eee7f9d6e7d3acaf773b6ef4ea2c37fbbf81b46d1b9d357b99a59926777ff7500b4d0e1b2de4f,0x6ee38ba847b29cb870d9f777687d9dd9d55767597813b0af725ddb776eed0f3bf07c1bb9d3586f725ddbaedb7767cfbb26890fbb2388eb46d12390f3a8ad1,0x2f8ef23b88eea33333333c384c6ea4b324ceee38bac9df594e5c386cc9d847491d74666666678709dd2cc933]) (by decide +kernel)) (f7 n91d7_2 (Y n91h 1102 2048 [0x6e75feeddd37adcdd92b265a1e3cd448e3677c799a65e36772ede365cbc6cefdeb3b970f8ab78db3cca5cc6f0dcbb78d3c28152b3b3beacf029df80a95e1b,0x19249235c9fa6a5c72ae2d19a6c964b92e5c92492eebfddbba15d59dd92acdddcfbbb59b9f6b27bd2cdddcebc3dddddacd9dafb0aeae4b921ea52e5c924924,0x318b6d00b5baa99b6d9a3721ca68dc87240d83ee9b103ee9995c86a007daccfad5acccaa131d6d539af736db6ed90256dcd109736c8d21ec4c98911f08f5a,0x64b9226dae4925d9d7fbb7764b24964b77ef5ed17ef614db5c97777675feeec2ec9776c2dbb4892ecdb767db6db6826dc67db7ecda41d766d6ca9b22b70e,0x99db5222d402adb6da729db4390028c1ff54ce5b646db6d3b5034d16f8ea68b6c408116da22c452404a2f75a711661173297c894469c45aa75f4ed90c8991,0x9dae4ccd0023030fc17fc21d71c0199825813f92e7f1999ff4620db2e812851767f3339cccfcddc71767f2e73cca02466674ce881020d2cc99c7ccc11ff88,0x37081175d87a85138f679d39aea6aaa767c3ce9d3bcb66767339cd9ced9bb394f481961f0e230f870f6a65a7ae0fe739dc680d201500e499897d23e456da9,0xb115f932743a224c69920945412085c7081571c5c2045d707b570810e79285171ecf75cec53a75767e38e0fc1eebaecf75d9cd2a40ea644e9d3b0f87113ae,0x14448d2c6c69bbbbbbf7aeebf7ae4dd92ee5dc9d7fbbb0bb25ddb0b3c372b923777bc0d41ab420d574845494a64e94a7f26ffab471c250e9032e152529fc9,0x1664c05c9f437b8e0de33363d33e9350908a102368102045f7bdea669664c05c94e2823ff1067442529f7adb641092a490821083d19b942683427362532d89,0x7deb52204219422e9dfbd445bb4b25992e5c8872e443e4569c883a744391022dae6885e85d5a21ced086d08b54f57be4288cccd0920f28cccd8ff7bde3109,0x9cffc6667f921fa650f2c3e1cccd0e2106e50ea4248d07a33c3d428bb39785339cce77ff38d0e2ce66679db2e739d33ac79cb64e9148a5ab324421a420eb9,0x3774eed88102045cb776ddbbb279e7773c1da43c8cd0a293181e78843a8eccd09a967cf9f3ccce7cf3733d0823fd3e7fe6c0ac589e66969e9]) (by decide +kernel)))) (A (f7 n91d7_3 (Y n91h 1102 2048 [0x17288d2124683d39d4a145d9cbca7d9cccd0fabb8e2ecfe5ce7a8855b6db4e53b4a9a4408f9243ea99b1e773eececeed0aab422a4f7b7c97725dc6e0aeee4,0x36dae4424ed73274b32747c9d0e874b326b325f22846666688121d0e7277289d1a105f8bda7df9e02e384148ccd1024b629fc973f9f22446666687d71c188,0x3219c9277d1f42416a6110a90e5a4588aa244e8422354ce8810e4421342040894cedb4439afa4e6895221524e723e7c8b11a9512fa47caa4e8a53e37d1f3e,0x14805ed093a64e933939d84bb93bff9d6eedb645bc2a42c9c0fa2462a4e8bd24edb024f277cfa4e8a11a0e46689918f5273e6912242c9162428908adbf6f,0x101e647ff320132b474a77efff539feff718b89a54b8c41a8a4e993a3449466a4f273ea9192b517293a52933939a46a29277d2ee38ba99db6a63d093a41182,0x378747a91c29f68e1c8e9f3e7cf9f77fbfb879f7768080dddb280cfb4067d478a77e317f8b7d5ee31776bd7af5e8ed61d7dda395fffd79bc5fa5ebeed7cc8,0xddd60d9ddbbacf9f3eeef0ebb8c5bb18b9f76c62d1ba4849373efb377d9b6ec2e66edc62ddfff8737af5ebed7af5f323ff01f0f322ff87fd9da9ceefffbbb,0x48ec3dcff3adb1a56ee6e677e75feeceff7f7d37982ce57e77ce79974de37f223e6488df661b70c96db2489b6b924b6ddd0b3bb25bbb6f76dee4db5cbb96d,0x16b7346da505346a0a52d749eae12292829893c9df49ccccccccdca4c476f2599364efa5dc71719d90eddcdbdef73333333ba599342f2ee38b99d90eddcdbb,0x4eedb53d878cb4a16888ceef26773247babb8fb3be3ccd36b090d676a7369a3677ef59da5aa0a5056d6fb41b20649aad94e6d6d770914d6b566b5542b877a,0x8cb57285427aecf71ecea143844e0d5c66775d771c5d9eebb3f67b2d5ab247bab99ad890a6a5c9fa599c12334d66b6891d9ecb5bacd6cbb975feeed6fb,0x22455c935319a40da36489157324d4c6690368edacd6beb55a1272ecf66a5359929fc9bfead1c70966032e1524cd294d3334a7f258dafc78f28b945c79272,0xa5a2f1513fd7924d6ac9]) (by decide +kernel)) (A (f7 n91d7_4 (Y n91h 1102 2048 [0x1bc5b5a9db6d356929a46a929243a1d0e8708a928748902425294521f1fc877cf2d3c7487fceed71c21d29c4cd90e87fce5942fc329633105b279cbbe61f72,0xb2a59f0e9591875879913b0f3b837f18701f0e955717285187cf32d5d679d3b0f87f99ff3b9652b3a6db44846ca8908743a1d0f6d4d33b5ad92d16c848b6e,0x4bba332292e241c8652c6620b64ec977cc47de8b8a3be3312c54aef989c71c71c25746217081571c71c71c25549517172851c67e1d4acf771c19f1c719f8,0xa5b8e1470a38e12fae38e142a145dc67e0f67bb873eb8e0cf850a33f0ccd67513944ec3a5e5c70a1428789d3b39e3d9eeb8062c3a851f33fe7c388659d2ea,0xb99d3a759d7501b6da9ad659406fedb6853b6db507b6d4db53536fd9b406aecdacf158c5b6dc42db74db309ad09912536c4de5dc709acd660cd352c75b5ad,0x26fbca3af65bbcaa795c32f67b36b35b1a5dc9c9fa6ddd033bb6d6d63333b4c4259930be27d0471c08a676da9115cce9d3aebb0f8cc6672f4ee42f59c03d,0xd9f5acb74df7f6dbb6da6fd383daadf581b2ae6d8c5b6dc3ec66af5e45b5cdfd01efedbc8b6b9736db76db502e6dbe3ad8086e9f36db6db62fb17924d6ba7,0x1bbbbbb6eeddb6d976db6f1f72672af659742d8c5a16db6da9a16fd9b70ebb6316316dbb6db4de6f581bed0b6d96e9befea6b5b6edb690d56a6646fb5cdb6d,0x2cad5a7e6dbba034e7d9f6d3b765bb3efedb6b5bb6db7bd9535a9bedb4d35acaa75537dfdb6db6d5f5368c8f3464245229148d4d3ad651916ebc5b5a9db6d,0x57c2a77a9a961ef7394726c3bdc1c0ebdeec1d7bb3349b1cb7971fcec969dbd6e777613bf4132b0132a017990000990ba6741329004f66efb2016ee84cd99,0xd89bcbb8e1359acd1334d4b1d41352b7dd3f9acd4df6db6d4d6b2dd37dfdb6d92dbb6db6ec2ec2c3bbb259f7769b55847deaec172bbb252e4a2f942295ce5,0x4aba4de92a2bbfffa8543c67e33b324a145d9ee754b3b23573a1577fffcf9f8e2e9b668a7ca6e494d]) (by decide +kernel)) (f7 n91d7_5 (Y n91h 1102 2048 [0xaf73a75e22d736e9fca6b1d6d1b46e9c5259932f7977ff754a6d34276f7b70dedb09c17efd61294525999294fe4fefc9bfeb1c70964492f052599bf7eb09,0x181c56196e5caf5f13af72bd3a25f5cd4a5caa45a75ee57afe3c42f736af53d4d4dda22845df19392ae539abdc374f4860d2bf13b95fa75e9b6b0695f89eb9,0x196ffecd24da249b4454ebfb47ff2473139ada13a2c29e17fee5ced0e7ee76872e5ca59931f2b3534ff73c7f8ffe44a54e66e52a753b953da6a749b934b9,0x189f91a6de4d8a014aa0577c89f969ff12669a3973a3b34af5ebd3c25f6f259930d0e18bfff5f529a676999da5ad2774bd3b25e69e554afae68eb52dfc9368,0x80fa7bbfa7f80d4d6b2ca037f6db65b600db65b6d504aa4ed54ca269d8a9959f527475a96f7f7c9227f512cc9b64d3f7a7b5ffffbfbec924b14024f893ea,0x166accd7655092c94a5269649e54bd195ebac66af5508aa755198cdcbd72834bd7ffb19b19abdfaa9d2f5bfac7dbfbfba78cc64075e01f4ebda7a03e9f4f6e,0xda0e076dfb7def20381c9f128552252c855d8f2ba6d50a8df4df6d37db6d96d4db57d345bb2156f65b542ab2a9e56dda30cecf66db634bde5dffddfd3dd75,0x366061e062b3586ed3728eba6c756bdc1c0e4b3265bcbbffbac94edbd6f7bdc1d7bb2c586f86e997be165a8df535acaa79537dfdb6d37db6db699d34a6f7,0x6de3ed4cb2d32b0944260a8754c43955493132b9a9957af3634cf0270fe6be883abe9db6d33b46d13634cb9c3f9dd441d3434edddb6999a4d315aa3bb4821,0x4cd452509e73248f39a0f46a1d7cfea1fa1d4387f87ee7eab57d43c71f05e9428f39f0e1cec717972e73f1c7ea8949ad650daab06fedb5562b58fb6da9b6d,0x150a1439cd6a51ab3a8542850e7b9462ce9555ca2d5ca33a8cf9ff9d582cf9fffceabd7f3a87f9fcff3a8542850e750e1cfe543e5439fea1ffd42666656528,0x151a908a51293f28ad54930a70a58f27d2bf5cff1d8b066a2958334208d442636bd8bd8b1c7161cd8564ac25294fe4dff58e384b1d49729fcc94a873a8cea1,0xacf95989fcf9592da870a2d8870a522965482b20e4a52aac8faf5eb2b26c12a14b2b2b3e53b25ea492f72a8131f5e58fa5972b2e5cc86e60b91a8f41d94ef,0x364590b2b370e14b3645ca51590b370e14b3641b146b92a24a4d590b2bfcdcb2be275f642f89d7dcbee5f13c4ebe2789d7acacacacd90b3642cdcbfcacf9,0x1bdeebaeb9294a434ab94b2b9294a5294a5294a5294a7d0a537bdef742784f09e13a91572904d86537bc2784e94a529dd5ca5d5ce551a64092c81252972959,0x296429af0d09c394a7e2772a951b249e144e8b0ca57e9c6f252e97a9257de35ee6d652cbf13d49dbd5cafb6dbdef74a5294a529bdef7ba13c27b9294a6f7,0x26672d913fada24b2db13fab186dabd3b194c2bd3b1acb2de906fedb6b5b720db6da93b53538652bcdec337986e0e52aaecb1486f137868677a934685962,0x31646ea1bc96566e1bc9646eab86fab966e1bc9646ea35e94ca1ba9657f9b96578de4bf0af89d7dcbee5f13af89d7acacacac8dd4b38566e5fe567cacf959,0x37bf6529a94dbf6686d57a8dd51a4aa6a6dfb354faecd4f4a8d256db5294a7b294f65294a535294dc52990de01cf033bd4cac20816bc34270e9a9f89d3c2,0x7f253faffbf0e75fbf0e65f8742fc9c97e530bf7e4a5294fe4a7f25294a5294e14a52cc9bdedfddfb81d7965b41c0ec354f2b6de5e5ee669eca7b294a53d9,0x1965b41c0ec354f2b6de5e5ef86e96648eb52dff7ffbe596defef96592450c9385268631ea91456693f93f9294a7f5eff9294a7f5eff87421d087421d0929,0x1b6c500a490dd2687bd4d2be1b9b319a5277873e7f33d39d22dea765ce49488e65ef2490d2cc9bdedfddfb81d7]) (by decide +kernel))))) (A (A (f7 n91d7_6 (Y n91h 1102 2048 [0x1bc4c924ba59923a54b7fdffef92defef500a77cda2492de49a542a54aa2b54966c2c94def7c37fe1fe1fc4f86ebdc1c0eb7a9dc37c3790dc3c0f7a9b57c37,0x154293ea54aa465a9374b21577d2ae949cc4a952f5e5b92a34bd7c4ebd502a9952bd7b95e9e558bed4d4dabcd0997b8e757bd4c929148b65e4bd9691139a97,0x1c2a1f2a172a13f9ff8e142f955a333268cccd8f3334b3263e568a0775c70071199b1fc7f1f6c4fd294dee686e0e074876fc33b7de2644c3432e0e072a240e,0x52949a4d294a53c7094a529349a5294a850e8750a850e8750be7cab90d133333333288ccccd0923333e10fc28780f8b81a3c07b5c2a947f350a8542a1c2a1,0x192259930e6a56aa7f8e3fffc85692b25ffaaf5f55aa9a4d353509a63eaaa5ff9d349d4d341a2dbc5f8bdef7b8875c7021d19999999999999a5294a78e129,0x1e01d7bc91f4b8381d686e60b91ab146555c1cab92144aad5d374def22634bc927f89f91f2b550d9a9216c2d79127249864ffd582fe1c2ab133491272497,0x5932ee4fffe75bbb6d392f4cea384ad9204ed34266669664cbb93bff9d6eedb4e4342660cc1796ffbffdfb7edf24b2f7f7cb2c970b85ef2259937bbebf00e,0x36135235cd8132a13feb09674ae9fca6e07bf572b68b54f08dad3f90b741982f2dff7ffbf6fdbe4965efef96592e170bde4b52ae132467da37bdb7c37c296,0xce5ebd64cd66ed2c1f4fe53583dfabb5a7f3c7d8faba575aa706d3d80b76ebbfffe7739fffb9428739e65ac2cf9f3f99ce5c9bd8772d96c99b67ee592da7,0x348aa36c62db6db6a6f236fd9b70ebb58a28c5b87462db42ccdb595eabdbb7bd3f973f578b4fe78fbae72e6d7daf89dcacdc9159c3778584a9ce57f9c3b9,0x17cf217e62cac39e2c7162c7efce4cd2972874d872e5cb97375dffff3b9cee7f72850e73be756b3e7cee4cdcb105739e05a2e1cddf732cba7f2c2a15bdbba7,0x1a72a9ee80e03dda9f0a59932eeceffe75bbb29cbbbdec5866fdf9362c58fdfac58fdf8cc03f7e8c6577c64b3258bab09ba3ed8b161cb972cd63f39fce6c7e,0x6ef0af5ebeee72f3359ba72c34b114e5ebf0ff8cce8cce8c4653aa584a33199d397ba3a17afff40772e4078cc66c601c2a0380ea7c29664cbbb3bff9d6eec,0xd10bed5e60bd2de94b2394bcd6825f397fd65a4b4b634adeb215c08d5d75da9d6524d64cbb93bff9d6eeb536bb58e92b7a522cbe74e5f397dd72cce48ace1,0x6afbbb736d7d4afc0eb553253703afb57acc477d2f5f321780ebd6925ebd788d4bd7ad44472f43c8effd7fd61a10bed5ebd791d322ad14bd8f5a6bf397d,0x57f1c2f72bd6b25e6bd2cc99870c5fc70bea57db4e45e666a7bb5b0a5dc972d7a785865dc9716625ae9933be9042810a4b5b6bede5acaeedbab7ace4bd66a,0x158eb0e1c385682e3858897a9dcb9866667681bbb40dddddad247776cd21dc986e614f0aeed68abba776d94eed5f76dbcbd79999d3a6b2d2f43afc2bf0af,0x425dc5fffafb776da722fa774f3227e90e4fd7087e16bae0f02e09fa49a90e875aa9f3e5b089fa47691d2e385a8969a333333333333333333333305e90e87,0x36eedbab817e75278addb32b70fc3f0fc3f0ec3ad0a896d28c58c54f496da4e1f87a7b377d9b6ddd099994c62316eead95f339cbd7805abd7af5e9339f69,0x3170a]) (by decide +kernel)) (A (f7 n91d7_7 (Y n91h 1102 2048 [0x37bde5ef11e2e385c08ccccce1999c3333333333bdef797bcbf1c5ef7bde486677921b999c390cef2f249291388e62e150e2599364948e38a45bb9b249243,0x3d1d1472f51cbc9ed2e247f52f5dd1d1d0bdd1d0bcbcbcbdd1d1d1d1a7a397ead3aff5477fbfbca1aa3a8ea39797ba3bf4fe6f4724ef797bce2fc5e5f897,0x1ef5c8b4ebf8f972cc2d9227f4bb12fe5f92d8a22a106a53bd71a42aa8e4fcb4ff807690334afd587c20643a51da7f37021d4e2651da760dee197a3a0a1ae8,0x142c97429245d8a27e512cc9b64604bbd712e3fc77f7d92496399a62ed562ed52b015df2288a8475577ae54081300587b3bd922804bb52ff5df2288a847554,0x1abdd1195eb7466c65cc64078cc62333a3319340dddaee56ee4b973eee4bbb43e494721f2ee7ddbb6daeb5251d474b2ed97458a96f7f78b14ba919653bd74a,0x15948ace7cea30f5177d428cea33a8519f3e73ca33a8b9439518750d95066d950a1461ff50a8336ca833f36ca96ad669b62f2552d5797ad8cdd19b19b198cd,0x61c4b367cea178250bbd28bbff519d46750a8cf9f39e519d45ca1ca833f2a3851728516d4b59eb372ccf59595eb2bd66275ebf0ddacce59c3accfbb595933,0xafffd7dbbb6d3917d3bac9fc4eb2d319a593f89e2cb4c66994836d20af048b95b6d4db6b5b2c64d6b0bbd496136b3259aa6fe4b7e6e192c964b3319b27f53,0x83d341f526036db535acb280dfdb6d4d3b6db796f7f7c92259936c9dffff7d9281da6c96d92d9f3edb59999ad9a5dcb6ddd0330acd57afb6ed7af4b3265dc,0x1aa36fd9b70eecdb18b18b6805ae3d4cdb6b2f5557babdbb7b099bbf729c122960e9ac1e827f729c2659c85f034edceefdfbf0252d19498c36f6edeef75229,0x62599324b3bff703f5e8a7381b7764b24964b6db76db6ddbc7ca3acbbc3325e6b6f1f2a1d653bc332bcb7b7409fa9448b76db9d41ed1f8bb36af656db6da9,0xf42f2ff4bcbcbca053015862777af1fe4bd87e1fd9ecd41edb70e290adb6316d4d084adfb3682b5d9b70fb6da016bb35336da8f57e7781a76e7219132324,0x15ee85e5e5e5e5ee85e5fc97b4fa75e604b4ebdd13ba272f4ee85e57ea70404bda79da79cbd3ae5ebba3a3a3a3a0da2e8e8e85e5e5e36897ba1352d3b005a7,0x73e7cf9f3ab959d822cfe5b39f0e1ce7a71e9d9e71eceaf94e606a7796ce7c385b39db3767e85ee85ebaee8e85ee8e85ee8e8e8e85ee8e85ed3e9f4fa7e8,0xfd822b776ed3426b412eef7afc5725dddef2009fa4d98a7b39ecf75c78f673c7b3e16ce16ce76ce1cf85b385b27b39e]) (by decide +kernel)) (f7 n91d7_8 (Y n91h 1102 2048 [0x80b07486154d6b2ca0378b6db2d4d3b6501b6d54cada033ca3a0101a02c155efb7f6db691d50fb6db6de8cf0160ca7d89a7534eaa64c157e700a6cfb5f52,0x1f2e4432737392fc9c8544e50ca7221b2e443104e5cb67cb9f8810e5cf96cf972d96cb66d4b3265dc11ff88fb09421cdbbb6d90408bb488ba2280d15a9842,0x8544e5b2e5b2e5b2e5b2e5b2e5b387ce10ca705453986a9cb014e61684796c8861e9cb670f10219080a88430c421c8861484796c886209c886c88b8439,0xb910e6d4b32617f4fa08ff02386208439a676d10e5294a52e425dcef61cae4bcbb973ec314bdbf614addddb620d0e70f10c8432c3eeb8432c3c2a236a9872,0xf4466337745dd17745d198ce9ee06caefdd7745d7745c0d95d75d774747407353a33199c461467a272f4ee85eb38062a03ce733a3319baebae8cc6675bab9,0x3d1d1d1d1198cf47474747469f4fa7d3f4466333ba27744e582a7041519d3ced3ce8cc663319e88cf4467a232c494674fa78cb135a78cce8cdd19e8e8bae,0x339cced3d7374ee5cf4465cc640ce1ee57b90e57ab1ee6b98cc674ebda772bd74ee6dbe5c80f39cf9733b4f739b9cff4ee7f7f7a3a23319e8e8ba3319e8e8,0x203db5cd73f73f9df6129cce23497e9dcb1f5cd5ebf4ee6d8cdbaaf5e8b6f40995407736fe316db6db5cf4465cc640ce1ee57b90e57afff74ee674e7203b9,0x2bd397a7461782a2b18aa0d3184bcbdd0bd195ee85eb57a821b6af00ee5797a74617ae5e5ee85e5e5eabd553a0e2979797aee88cb98c819c3dcaf721caf39,0xd5eabd6db74ffffefedd198cf474745bd1d0bcbcbd57ab901dc80ff9df5e22c97ba2821abcbca113195d1d119e88cb155d1189d3bf7f5c80ee407e8e85e5e,0x6eb626f2ee384d66ac719a5992cd5a9e74bd195ebac66af5632ab92b6a331962c98ba5e32e9caf54369cd584a3319b97ae63097afff7ce9ee72c415d19b19,0xdd6c6970b152eff1770c4d5d7566a9338eccc2c535ccfad2592cc0c0dcbf4ed77c7d81dbf624addddb65509f5a601eeaefe9d366093304f67b36b247ba,0x163a8dec7150d0ad4d6b2e1a6fbc5b64b4edb6d4db69db529bded07038036fdbef7901c0eba068e043763ca4a81bcb7b2dbd04365bb6cecf66d663687ba,0x17dca5aa7961c32ddb66196edb7c34ed4d6a9a913b65bb2e1337db534ecb74df7f6db64b6edb6db4b7a640bcb1f49b590af353626db6db6a6d63c8df4ae2,0x4ce9da9ad65c34df78b6db25a75792a87b86e1a6fbc5b6d3b69bd93a4dbad506a1cdec99541a9b5aa0a1cdec95541a9ad6d8874d6b6b541a77b2cbca3a821,0x14cb7277ff3ac964b78eceadd4bed395f0ade3333332e68d365e5e51d857ca7deaf70703af7bdf0def852cc996e4effe7592c973bc36f84e9dbe14cbc37d33,0x99b0537250a3ce77ceb167333f3771c5c6d9739dc3aceccc9f20bd32626f2ee384d4b1d646336acccc9636a693a7a133148f933046cbd180466cb95bc6966,0x1b7f77dfb7dc92cb7df7bb0bdcb2c92462d34d6b2cb3afedb74edb6db6dcccaf8d53b99cf330fc17fc21d71c0199825812609fce217e2ba8432333366890e2,0x6619352352d7f7e64b24d8ccce5dcb09fa6ddd36fdf98dab5bb3bdddb3656777873e7b776d4d6b2dd60dfdb6dbb64b6db6db70db585c]) (by decide +kernel)))) (A (A (f7 n91d7_9 (Y n91h 1102 2048 [0x149a4d26cdfbf2529c4f1e3cce11e50666799ba3b0679cf1ece91b923e4d428e38bac58350f9ce7b3fefcc964b31999999c485352c27e9a948d36fdf98dab5,0x5a346fdf9ab5669f3c9a2c3cf9f6891dff91df23842fb448e2388eb56cac3ab64475a2474ffce5f6883b592d53a3efefd09d2cd09d9c2460928bd25294fa1,0xafb441dabdca448eab99d2bae3ac72ee4effe75bbb58d94f6ea9d2325a7777b3bbf7902c9bef1d64df78efefcd61a7cf9e73ec8c72ee58ffec5bbbef33356,0x9e952defef4b326d93bfffefb253b30925964b65dc353b3b4c930868d2c9ac1ceaf6768f0a5ebe6421e477febfe47085ebc8eb57af5e2352f5ebd7cc8fce,0x22354ec3d4289d9e735959f0f3a74e2388e60b0674ecfe67364e71b66eba75cd9fcecfe675d9eeb8afa67a88e2398209c8e23983767f2777dcaa956ee190e,0x2732d0961f0f87a85187e7996b4b399ceffe714a46606919ff466c13ce7fd19999b96829b39fce750e8c0cc61a02a91fc1741b8f36c99f24bca74e67ea74e,0x9f64d09599aab458101960b4154ee9b1eaa9548a599375acc539968692291fd321457e4c0ac5813a8cd2d8a4e60d00233983fc80119999b90329fc1f9442,0x1a9b9e86026854cc4c07a16888eea60266262ddbf6f99999654c282e2334029bd2a3810c8a254c5b336a0152cc596b905410d96edb1562986868cccc298,0x59a3236e9a3a3bfa19d89772c7ff63ed155848dbbacd59a346fdf9ab566c365b64c4a3ade5af8d5ef2ddb65ee17024ce60e84bb93bff9d6eea5217b8000da,0xd89d9fcce6c9ce36cdd72850d9fcecfe675d9d4371ec3ec0a24799bacfe4eeff950e373bbe3ee778a95307c79f1e809324823c9560e759378f3bfbf358,0x4f244f1e3c79237245a02b0d217ec5850a14285078f1e6cf9489eb07ac1e3cd96cf9f3e5b3e4f364f1e9ca144e4aca71e9d9e71ece9654e018a728507843a,0xa89c7a71e9c9614e696a71e50a1b279b279b2916ca45b2a3cb65c9248b6542850a0f283ca15d250d29286cf951e6e51e5b2a0f1e5078f1e6928f28b0a0502,0x70f3c62561cf61d032c3b3d560f61f0f3333333333c6666760cccf0d8c361cd869aac087561236043ab187b0a29199999e3ca141e3d7285078f1e3c78f28,0x13cce11f93f2a13c78f1ec3cf1ec3ccf39e3d9d2372470fc39e3d87fd47e719e5066679d419999d83c3ec1eb0d9ce7b3a84e6665a723c7b0f489e48e1e91,0x33b0f38f42736c9b6482e870f3ce73b5359d4278f34e465e11b4c46651e43c9a12ef3f27e55722c29a6a36c9f943a9a0af9f93f2d955a8f61e68c51e1e41,0x1c3ce11aa71fcffc70b1567c3e75ebd45ae2e50a30fce73935c59f3e7c3b670f3aeb8db26d9ffdcfdce7fe7f8824abd367fffdca141ebaecf327b3a85187,0x73fcffc7015167c3e7cf9d462e0f67519cf67cf9f3ccb5c59cdc2cf9db387cf767ced93cffcf9cf67cf9f3e7ceac161cf9f3dca1461f9cecac3e79d3b0f87,0xe7cf339cf61e761e72074cf91a6d46d93f2cd9367bce0ae359dae2cf9f3a8d478f1e5079435b47b0e78f4e9c9294ce1da8a3728f1e3d9f3e79d9e761d9fa,0x1a5d15c76ca0268551ea60ec9305d110e930d7d1f74d315d080ac53e9e9669ec099f2ee4effe7dbbb3e7db6d8fa04f6bc9342a8e4fae50a0f1e3d333278f67,0x169ca7b435898185ec34d469309e0658d260ac96373bb98b9de2a55cc1975464fd1d9316498040ca3b9174b3265b93bff9d64b313131309a1335480d10e,0x3fbf42706684ed255d822d40000cd885ef09e13fefc94a529c40e79b5f41455c53a]) (by decide +kernel)) (f7 n91d7_10 (Y n91h 1102 2048 [0x9815159a00bcca4c120990048766efb333874626665ab26a8a66ddd48027b217eccc84c85099b6ddb0a4a5294d0ac0416a6aa4ed49d4b058fb4a56eedda68,0x1b6c62a684256fd9b70ebb6edab2b35b12a1336db6db6db7a33ceec2e77b5c56084d260ad54c05152e4c5cc21ed694080ad1288193bbbdcef6b0ae8e3030,0x192492492492493e76079f249259bd7392cc992592ddd9c6f1bd38c0c2492496592f7bbbdeed2cc99776eedddbdef73107675d3add6f72cacddd198adc390f,0x5667ddacccddacce59995959bb03accfbb9eaed5ddd3aeba77959b9e9a9959924b9f73e49249f3b03cf92437aee74fc0f81e7c921bd766f4e378de9d24924,0x1bb599cbf0eb33d656564d64d65656f595f81d7acbd556b5b3eecb74837f6d69f67dc0ee6db6db6db73ed66e7dacdccda06ed667607599f773fcddce595959,0x6ed7ce5f72f72e6e27b5fe5657c4ee57d97053eec09259bbbbbfdafb59bbbbbf36e6efcdacdddacacd576bdcdf97376596e906fedb6d03b6db6dacacdddcf,0x6ec092badac2eee13ddda6c2ec2c2eec1672bbb9cda5cdcfb59599d81d667ddcfb9f6b366ed5b715776bee72cacacaccfbb599cbdcacb9bb59595f81d7cf,0x1b9f77776bedb75cafb757daf5f6cd6d8d333334fbb9f6d6d66f15b7257766f5ce66669f76b33964de5937aed659999aed999999adad999999aeeeee13c27,0xdb6d9772fffbb89d7db5b5d85a6d7dddb6e82fb757afb6b9f72dfddf7dedf73e486fd4b2df7df7b9bb379332bb21ca5964924b66bb0333ee5dcfdfeefcdaf,0x6edbb76ddb76db776cfb6db6db6e7dcfbbbbb5f73aeebb3bbb236e6eed7c4f13dcfb59bbbbb5f73aeebb3bb59b1baadcdddaf89e27bb765bb76eddb6db2ed,0xf959b9eba48accf595959599cb2b33eed6672ccf59b9f6b2b2b26b26b2b375d39657dcbd66ebb76fd9b483abb6eddb76ddb6dddb3edb6db6dbb76fd9b5b62,0x13bb5989c2babc3776be27c36b7cfb6ce965667245667ddcfb9f6b367015b735777e6e72cacacaccfbb599cb2915948ddacacdc91599f773e75d74e578aeee,0x3617776d895d805b6e85ed67ab76d7b2099b9f6b373eef0f773a7dddddddd92f47677681b59b40ae4576bec3325329ec2b48dacda06ef0f773aeebbbbbb,0xde7cf9f3dde7bcf9eef3de7cf779f39ecf9f3e7cf9f3e7b5eb5eb5eb57aed7ad797addb57aed797ba179797aaf55e5ebc42ec137d9bbecde1d18bb6d29b42,0x16d6aeddba9004f66efb200016eea42805bf6680d5d9b87d43edb6a535ef20b73ee7dcfbbc3ddce9f77777776879d9dda06d02b955de1b0cc94da7b6af3de7,0x1b4a40137bbbd8005a6f76db95dda1f610924000121760000017609004def6db55dc7321cc90f08495eabb5ea9294bdf4017d9beca4013d9bbecd850bb7ecd,0x6fb3d9ece1f87c630f8c36a4075042410905dbaa2142dc0ea4a401294d4dbddf82bb6f53e7a5f0ab66bb04ddcfbbfddcf9f776eddcb02e7dedd9f6a713eb0,0x1bbddbb77c8adad377b7f773a596d9702ef77c6adad361455bfbb9d687cb2db6879cb9786d53cb0db5a6d036feee75a06596db43ce5c3bc36edaa751db7d9,0xa675743ef6eedefd9b97d55f826deaada550fb6daa7d5ebe74d855b0bb6dcaf76e4bf377bbbbb76c1d7760b995daf75799b0bb6daaf76e4bf3777bbb6c2f7,0x1b9725cb9776dc503aeeec2ed73ab92efa55a6eed7ddddc4ebeedcb76e85bb5f76eaf5fd9bbecf66efb3724c90fb9125d9a41d5db11b8ddbb77b377d9bdef7,0x2672ee584fd36ee9b7efcc6d5adedf73cf5292486fd49dfb7edfdfdf77df2493f6fdbe7a6c57643949277f7f7f7c924924924924924925a6ef7760ec76fbb,0x1cef9d6acfc7009c13dd75d75caa55d75d77eecefc55d767b6b4dcb7f77dfb7dc92cb7de77681b40cb2c925ad6ecb74837f6d64d409db6db6dfdf992c93633,0x6b06feda76db6db6b437949484649984fe4dff568e384a1d28d1233494a52948d049fce197e3829bba2c69bb2e384beaeb9bc2e2e11ab860b0532a50a2e,0xb62972dfd1a8849fce217e7cdf516545991999b7b4687d19f1c1b0532250a05c2cef9d72ce66687d5dc717396f88d43a739dc3acf5bd23333b69a6b595c82,0x160b7c56d360db445ac1b58f554adb6da8853eb6cc596d702acaf8d5b556298a874b32535abe7008e60ccd1023343a1ce63f3e792bf2625c70275199a2049,0x6e7069112036926730746aa931312ee38bab354a5294d8f66262d987008cccd2983f09beadbf6f7cfa59531a0b8a4e8852e84e052ab4a25495c0a2ce9bfa,0x9684e21305c3ab535acaf8d560de2db6a6d60da94db4ccced4d6b2be2558378b6da74edb6cc4c5de853300652e154c4c5de85c22]) (by decide +kernel))) (A (f7 n91d7_11 (Y n91h 1102 2048 [0xfeb1fac7e49fe33fc9fd63f1eb59d467b9428712b3ccb8a59ccccccf399e73333c3a851767bb0f9f0f761ee3f9a8cea33e7cf9f3ff3ff3fcf399e7fe7fe7,0xa599296649b31999999c485352c27e9a948d366fcdf98dab5fd62c7efd32e357eb162c58fc67f8cccccccccff2429afd613612914a4526c7fbf7efd63f58,0xfeecefc95d7674b324f6296ffbffdfb7edf24b2f7f794c4e351f1e6e3118553bdc524049bd2965924b5ab59429aa41bfb6b2482e2554088edb6db6a7f37e,0x3c3764760f83dc28fc3630d87361cc2b06a291a705610f6137ae38b078f1e51fc2851c2575758b1c719ee3d9d2d2b9d2ab8512144ae50a2eb942a150a2e,0x13ce5d19e50666679cf1ece87b90e2e11a8e0f70a3cec70a38b977ab07ac1a87ce73d9df3e7328f199999999e31690e790e83521dbca33c7c18a5c1ee1042,0x13f26e1d2234df17177175d77fee7ee73ff3aaf4ab57fe2095ca141ebaecef8f6750a0f397468c918b85c5dc5c4120af0479ce7746b3a854278f1e3c9391e,0x73ddc67bb3fff9cf67cf9f3e7ceac161cfc2850e91673b4b8cfc5dc707c1f1c71c71c7023571c70b1967e33f0a2d70bee50a1d12ce73d3b059f3e72d29cc2,0xa8e143af47b83c7b8b925ae387368e1a3dc719f83e38e0f719f3e7e33f1c3785c70b7967e33f0a3167ce7b3a8ce7b3e7cf9df3b059ce12cf870e7c279f0e7,0xdb64eed53e51c9363db94283c78f3e7c78f67cf9df673c79cca34b88cbca372c9caa7268cda3c89137d5c5dc5c8253775dfdeba567760b3e7ceab928d5c1e,0x9f94e593944e4d22544392cc996625dc717592c9cbd2562947a4d8f5dca2f488719c4e552264764987cf9f3e93be7cfad4b33e676892fa49df47dc717533,0x149a529f42934a4d269664fe784bf2529c52cc93daa5bfefff7edfb7c92cbdfde5353ba465d51bb646194ef72290626fca5964926261dc29876ea62612da,0x564afc87fc94a5992d53a3efe3a09e52fd638e2c58b1fbf587308d26e212274dfd21d2874b358b0e6c39fd63f2b2563f26ffab471c259ab4397468d12519a,0x7f24ff61fd630fe4e3f8c62fccdfbf7efdfbf5ff7ec7f1db487fc87b1c21f87889e1a439c64f3123f4ef125287439b1e28743e8fd1e8743a1d21192747e8f,0x28a13804874a1d26356294d3cc58e2ba97e794bf7efd7ba53c21f8bddf21eff98ee87ba1d0ffbf7e4fe4e38deffb1fc94fefdfac71fac7efcf9e52fc7157e,0x1bc5dc5dc5dc5d6ee29999999999d33a66666713d43dc370db6dbaf14f4e6f9f7032170f197efdf9f7ec520277a8d2ea32f68ddc27729dba33ab13f49cca,0x4ccce9cb6da768c8f3535aca76ebc5b464381f2e05c0db0edb685b448a90554d6b2d33b6ebc5b4481a2344688d1b61db6db468d3dc90e871a37543d7d5e72,0x276eff133c3d3574cccccf9f2013333333361c9999c370d0064905eb293ad54c920bd54c1ead5566135acb316ebc5b4ccce9d396db6d3b6e9ad65bdbaf16d,0x1a960e9ac754a52989bcbb8e129939d3b274fa173a8e4e753274d63aa529664c33afbfc3ee1ea2b9f3e7c9113cf4fa4ef9f3e7d61c7cfb0dc35f0dd49664c3,0x1b6da9a96672de852e661c317ff85fc44ebdca527213e94bd7a52e5caf736d38be5735caf5e6e4e9afae57af5e94a531379771c252c1ce9d60e9f2e811b073,0x160feaf4ef46ae14c1fd7e27488b6ad64c1fd7e274d3b6dab5956b2ca2b5520de2db6b3c2441746aa4eb5a2b5520db6a6b596f48378b6db6b2482e895638ed,0xe1eebae48bd553332f6113f572fc3dc6666666666666666666713af48afc2bf0afb97dcbdcaf89d79f9396c8bb14b2db1762ac1fd7e27bd3a931515a970a,0x1387614ef7b08c8745b0bc1f04edcc66919e0f832eff091e1ebab9229b93e87c1f06eb929f05229148d63648a45652ba3ea527bd13f49127eb0f761ee27eae,0x143a1d652ba3ea527c113f48727eb8bb8bb8bb8baeb90ef593e7cf6913f5771c5c6666666666666666666713af43afc2bf0afbb8e17b95f13af3d39e223d40,0x73e7cf9f3dd9f8cee73c4f9cf4e7888f524e70ef29def6949cc872d85a3f479db98cd0f347e8f977f843f0f655c874dc9f43a3f47dd7253a3d0e8743d636,0xa59aecf7d26e0001c5dc5efe4e9dbccccde59799bccccdebeb77c8800f673d9f8bb8bb3ddc67bae3c7b3be3d9eee38b8cccccf399e7ce6666666667b39e,0x13f6863a7cea13a6551527d535f0ab8f66be75d9ab6d518eadb6a5294b33e67c092fa4f277d27e1f71749df323a75f3e7cfa58f9f3e7cfaf5f593be54f94e2,0x13c4b8122595f516caa454f41199c386666666786e1b86e1a6c7a7b37eca6b40c749ece38f6538dc71afbb345b2c6a425463aa93068c227ced127b38beecbe,0x6defef1629e4232fe8ee67d4ef756915af1d2cb248acd44b324640c8b78bb8b8f1a1912cb6a464f45199c3866666786e1b69dd2cc91204812048b78bb8bb8,0x52cc99898b78bb8ba596d98792a49e4c1a15307f13ae57af8d5568836a4b32402de2ee2f2cb6cd1bc2f8a5cd02bf9758af5f1aa0096648b152de3bf8ef965,0x296648ad52de3bf8ef92defef15a9e52349c7344a77bb048b13814bb54915aa9888f5273bcbbdee293990e5dcb111e80ec2ef7b6af0c872ee56d8bb54]) (by decide +kernel)) (f7 n91d7_12 (Y n91h 1102 2048 [0xdd0b5cb9b7288b744572691090240d1e048e1eeae0d1ae068a4f5448afa8b65523a486af0f4953333333333333333a6667578aa245c370d5b8af16db4d8f3,0xbed5c1e45c0d14a0aa1ebeafb954929242bc3ec54ccccccccccccccce9999d570aa1ee1b86ab7578b6da674e5bbba9b776ddd760d903656e56b75aec8ddd,0x13e290e871a3c21f8]) (by decide +kernel))))))
  have e7 : 772 = n91d7.length := by decide +kernel
  have f8 := S n91cfg (nx := n91x7) q7 e7 rfl
  have q8 : L n91T 8 n91d8 := (A (A (f8 n91d8_0 (Y n91h 1102 2048 [0x1332988ccca92333c4ccf133323cccc5123332968ccca8a3333c2d8588f623d9cb1544c721329e8e871999b1e38b638b62c47b62d8b28f3c4f133333636666,0x4ca6a32aab0b62c47b11ec54131574c53d48687638b638b62c47b62d8b28fc71666623f123f19999c7114488f23c51233c4ccf133314488f33332a6851233,0xdd83af777777760e2b6aef61605715d95e565755cafabddeceedfa2bb075f7de83777b96d21423f123f1c71c7114488f23c5123c71c4f1314488f32ac8512,0xc8a324b2c9201357bbc5aefa32c2ca96fa521f77ffddc97bc37d19772e5c925dcb92ee5cbde49724925e492492f6d672f0cb43eff777772619777b0bbddf9,0x2bbd7214e16e43226464b972490024c7192f240c8a486f1bd279f325c0090b8239249f6d72eebfddbbb2592cb0259e452e5972e5cb65dcb924b92db687cbb,0xcb2c096d054e3e580380ea7518a753cb9714e5b9063885e28d96f57c89a701f91e7cf901c07900cc2ed45994ee54e03ffea7aa75c2ac954eb6d5c354e0a7b,0x6c2d4f72e1a0baa9f6d777646ff6f7d5b0bbc37616eddd92db495643226464e3e49724098c9241f6a798a7801217247249c8b371f38fbbffe3ef1ecdd592c,0x7cf932e6bc996d465c504c6492799e616e50baa8001883030470333f31fe1f8f1c212a8f1c21528f1c2492470c31e4bc6c25dcbf37646ec8c868e8c345c3b,0x2681ccbfa3308a4c384ee609198150e033019b81ffd03b812c4a6666492492199c73c6047812f031c42638c0c71098e33cf9f3e4f1c71c7132e8824c4e43,0x138176b6c42cced03a1ffbfa1e81edc759635681bc3ae4927cf130b902e3e19264c423c713330eae670cece1a0743cccc3240e67766151e2789c3c4cce1a07,0x2344b2a2c0a15a1a22d91785249239665870c972e5f1c6f2ee5e377c65989572d0fb40e78df13bc3967721dcee7777bcc661903229103c43e7225c0c8af31,0x140e81cf1c71c713318b1870ce4340e81ccc5a40e6601198a58cc66190c729103c40f0c1a863543048322302b1c5b16c71c4ccd038d1fa07f8d140e81e122,0xdb6db2db407abdb8cfb719690752d34e806d432036da68d5ed356a66db4f129f6b35b280dfdb7deb3edb6f46dc66331c71c6638cc71c71c66263d63103a07,0x32493d0741e7c9200808080cb2c964b2cb2592c92e38c9719259253548064b24b2592c948929f486241ec224a00d01b3ecfb6596ce8dbb765224a5b76edbb,0x5ad9406feda14edb6cb70eb52bab65b7bbbbbbb46deedeecc82b99157bbdcbb968d80ddddb6cd02a0176c75eeeee7d88bbb0b3b1173ef41bb9240141d0701,0xdb6db6f71b8cb70ebb631406db76db53520b41e0fb41f6314df6d8e1699db6db2d0b63da76d41e5b406db6dedb7b8dc65a1694b40680db6dc666da95926d6,0x6f4ce2b99756f7bde5dcb440406e6895bd9a9577b6ccdc137690b48537f0368fff68c80170da8eaa947e0402cf02a69404df0dead8579e09b41f7b6c62dbd,0xdc4ce232e9612486d576b21690c8536421b54842f20bcbf7e02179592cac7d536aca9b86d5545a3429b7bcbf81968da37bdef2f79688080dedcccab732ca4,0x37f6de45b65b2dfdaa36de5e00c8406f242032f21b2190d92181b548650bc82f2a021795bd90d90ca6694a03406d96cb7bdef2f79688080dccaab73368cc2,0xd01a036db6437b6805acd6ca037f6d0a76db65bc8b597ab65b5465b6316db6db6f71b8cb70ebb4d0a8c5a86406d96deccdb573251b545ad51b18bfb6a9eb9,0x6d3208cfab6d96db6dee37196e1d2d01a036d33aaf69ad5336daced7236b35b280dfdb78facd5596d886db2d51b71b65b50796d01b6db6dededee32d0b4a5,0x283a0fc8c9200808080cb2c964b2cb2592c9719649649406592c964b251f8b91bc8a0f60fc500680d1f8a8fc565960fc56cb2e331b791a83d947e29680d01,0x666c709933a67331c2c99696a5bdedb68db6def6f6665b875db68d01b6ddb6db6db402d5bef6deda35836d00b50276cb4edc6d0b6db6490050741c0649391,0x1932864066404d2a433334c92b99b348acccce3338cc6664c8080a19a6454cdb7134ca4bdcce2b99756f5e620996c5a643199433ffccc8f054ccf33a673f0e,0x67ddddcfb5f77bbbb0b3b5f73eeedd9996907576ddbb6e5b6ecb6dddb6db6db5f1a9f6f45adbb3efecb6d3459f6db71c63e9988650cdf1c66664082bcccbb,0x610752907572924487d01248ac9483aa41d5841d5a41d596f19f760415ee5dcb43203766a1130573eeeeeec982bbb6ddbcfb33caddb33e8cca997d082ef41,0xdcb80388088cbb978dc6ec224a520eae5248aed92454471c4465dc24880404922b774471b8e371c600d01b65b299a465953608d32afd508907423447111bf,0x1010135c90cd3288c9a7c6b15c6e37194d82940680db2d94ce2909975101622d962d716c71c6e22d9628650cfefc050cd92c184f8e9be16cacbe3ab4d565,0x69bc576ddbb6dd96dbbb6db6db6be253ede8b5b767dfd96db69a2cfb6db8cc600e2038cc406638dc71b1f416cb1950ca19a02866bec717c6bd63317d1f219,0x404041eab7767de8de8ca1694a03406d96ca6dd1b654dea370abec406e94f6b8b746785e89bc5601d4ffdf8081c56597f71a13ce9cf0b2a8de8d96edde8c,0x1bb3848e02b99c84770bb5b4f0b33b40cffdfe782b572c2e3de372e7666172796857870cbb97007a2033e5dcbb77a329bb574da2bb66e559fd1e8cf9770daa,0x19772c8dfeceedfb2bbb625a6a2aeef77bf83e0def777b9f77d06ece3abb37eaed1b38a8e223b9dcceceee773b9dddefe0f837c37b38caee7055a3689c35c8,0x1b7777642d5dd6ddd767695d85d41bbb63b68ee2b65dc216aff6d76d7668b100ae2626c4aee7da6eeeec45d91bb23767615345850b6d4f77620d07654fb6b,0x6edac2ee5dc6ee5dbbbef5db11762044fb6b977045feeeed96edc88ba0176c74fbbbddd91157766f08bbf222eeec02ee483bb1161772e827bb976eee6b609,0xda99d1bedf26fb6d8e1699db6a8556f67b2d6edd9dd576d76cd6cbb975feeefdeb7372dd8364d741aef16bbbddd91357760495d77086ebbbb00bb48291da,0x37f6dbb6db6db6805ab7cd1b6f7b4882078ad379836f960db6805a813b5c1ab6d3baad3bc8df6fbd6db6db3eb596e9befedb76db53420b41e0fb41f7b70e1,0xcf9f3fde6666f7a5dcb1ffd8b7759bf7e9ecccccd5a833362ccd7bb300853d98deb0cde6c331a18018dc4236604b46ae417bcd1ab353c0adbef4fad65bac1,0x2beee3ddcba7772eddc70bb33bb5f76b5b3eecb74837f6d69f67df79cdb6db6db6d06b716b6f7b406a9f6bd5441b5d0906db7a36805afe939156dbfbf3586,0x1923dd5df25c1ef92e3815791fda724a492d9aec0ccfb9772fffbb89d7ddcfbbb5f776dbbef31f6bedcbb6beed7af7bc82ef419f77a0ddde1bbb7b897ddf9,0x1c649249249248fe177c924924924925b5cfb96feefbef6fb9f24224a596fbefbdcddfbc7795d9e05475cb24b72492401eaf2633e4c6e497a3724b8c902ca,0x1bbb8f71ecceec7b4c8a3d40a063c7bdbee790c5249089293bf6fdbfbfbeefbe4927edfb7cf3beaecf0a924efefefef924a3a492492492492492492638c931,0x418f3a6016ed7126653c53ae55007ffd4ee54f6d53b9aca531ea7bbd8079f217bbbddbb76eddba156fb7b77cdf36db42adf6f6ef9be6805ac7d3d4ad0b0bb,0xdd8810204085388001067b51881176ce13371f38f674a08ffc42fe3eda204569c8471e0380f54ea7b622c429cf32060ec1c2f777d380ec788f2200701c408,0x85dddd88bb237646ee48a7761429a2eda9eecf4ab10683e0a7db5cbb9646ff7fb61767772ddddbfb7712d351574c823d0af1fc7d1167a5588102004307117,0x9ddc978cbb7e8aee03afbeeeef72da9a977b0bbdd88bbd3ddeeeeeeceec2ef777bddeeec45cf8abdb5c96177c8bb92e4bb7e6aee12157fbbbbdcb6a4a5cfb,0x185a818182384bc7087caf03cc7f88f888e0667021478f044706a8a3c1177b0bbdd88bb075eeeeeeeec1d2459dd8585deecf3abb1167a15cf92bddef1bb0bb,0x302f7010c1c4008f222e0c1d8385cc8a3e4afe4408f2652d30733de80cbfa3b9f91067b97963ccf2a33d88f5a010c1c45c41f14204081020f32107c108000,0x9a05409cccccecd0223939a03465b51c9cc418273333ca8ccc342337281d1fbc7f519fb466201982162533013ffe6f19f073408a39868521999c733caa047,0x2218f63ed04ab107f17bc609cc404f6b69e172cb1ab7dcae582704ffbf8837accec103ef4bf9c906170405c7402a5cca084653149ccd0329e67773cc13883,0x413999f07418905a82239d74d512025045cfb9e224e22788bb9f73ee7d992568295dd88b04e7ef1fbc777ef1883f7a4833b3b40fbd3c449c461bb1020408,0x209d8f3333418905a4008449c461108510810204083fe8ff210859212420fea3f88fda858908a693b49fd09f6524e59516150fd213524e09c13fc47c4027,0x3249ffc9274640921c924924924f2793c9c449c40271009c449cfd293c9d08293994464d217485549c13881009cca6a939a0e483d19804727304e20d06a,0xde590c52492790c44314f924b9f73e4224a4925928568a94f21888629f2488a112840ed03b489d5da2952492492492492492481246924924fc9247a69e92,0x6f77bbddeeec132b45c8ee773bbb9dcee676777bdef7bdddd15a04c813245ab91768b15ee68bd1dc2ed6d70b96177b96f455ff7fbdeccec2f2ccc2e5ef7c8,0xb5b70b8421379bc01e0066141332ab7ade1d9ecb56a96666666bddb5cd7323c576d883335b1379727e9660334d66b2b035a5b4c996ef77bbdef7bdef777b,0x5294a5294a5294a538a5294a62529ba62477a4a53f4a52ccd192953a9319294a5294a6e0142c218436160775232408cd259937bbbdd08610dc0176d5051d2,0xc21232ae660a828f526eed8a2a308caffc8ca6653b972a7b50546b3326ecc94a59937bdeed73332537bdef70ef43bd5ccccd76bb5cd732354c8d93259929,0x1e451924729aed999999af76d735cca2c00cc90d23f4cd776cbb91977ff73371f70f05c7d66aa2d728a8b56b75d6d6c8d523749664deeee0315d50610c21,0x308448a8420315c901541bb47c92cc9b85c2e01228119a048e8199294a52c0c0102f048affc199d5a75480ceccc002e38019a4cc23826036153b3d96ad791,0x2d8d5ddddcd6c136eeeee10ddcd6eddd768d15d85a8dddb23649195b2ee10857fbfdb0bb6bb96eecd162015feddc4c4d895db835cc09c5b160485eeef7421,0xddde2d7609bbbbbb843086ec092bac2eeec992bbb0bbb0470aedad1ca048e82eeeec992b5f71eeceeceec2eeee385d99ddafb]) (by decide +kernel)) (f8 n91d8_1 (Y n91h 1102 2048 [0xdf1c6f7091424509149115c8c51fa49212424cccd76c5ae6b991ba648c99294e3e8532f8a71bc4891577d3fb848a4b334075e84d27e87d0a637a14b645746,0xdb69b1e6504a0999dc58ccee30ccec4a510519cb08d0bd46677ff333bc1ce999c4d4dd91d4e2cd8a52cc9bdd8ddae666f429be38dee122848ab938b324549,0x34834836db42d96bd756cb710b689024090247024702f5702f570242315448afaa4a545ea17aaf02f55333333333333333363cccccea495448b86e1a6fbc5,0x18e96648d652dff7ffbf6fdbe4965efef303096592f24bcc639c4e6d4928595724b249df3be39452e638c92d6ad65bd20dfdb59340edb6da9b6835b8b5b7b7,0x370ac75bd4bcaf9f34dfe68563adea5d54df4df6db40002e1708e6f37858e09b947a666906acc726cb86d5561a4b8a5f3e7f7e6ff3402cac7d546acb1d30a,0x654163aa0240dab3262469b18b54f6db6da141f6f535aa995462df26fb6d8e1699db6819ad65e458c5fdb5cdfdb7916d0b65bfb4ed0bdc0dfe4de06ff26f,0x9be9bedb6c73b4cedb5982ad65662a9befeda74edb2d4316dc01e1692b44ad004f00a141302b6e1702568de6f0a09a550330078259932f784ad7ff138004f,0xdb6cb4ed6d6ad96a3256a6346fb78fb6db6d0a0fb7b869be9bedb1c2d33b6d1e0ab5959e2a6fbfb6afb2db10db65a76c7b65a6fb4ed37db6d33a141f6f70d,0xdc374f4df6db639da676a18b6da676d6daab7255b62adb954314df6db78ecb69da769be8050b6d0b685bdbd37d37db6d8e1699db6826d66b65bd37dfdb57d,0x6f6314836d0b4ed8f69da16db6e00f0b49c2270adb85c1226f3785007d3303333333b42a468199d033b73b9938464e1181b0199b3046db51a18b4ed0a0fb7,0xb3146db918507dbd4d8ae9e9be90156db1e81d3b4d16db6db6cfad65ba4055fd706adb6edb6da163142dedec629beda0142db1e81d3b6db6db6826dc5adbd,0x4eebf157864b2ee1225ffe1bdeee616dea003c1e00f07da6f378dee049ba07de83eda4dd1374666667676786e1b6a5c4773079cb9dcee99d26e8c1c773bb,0x531a4bc936abe38def7bcbb84e577f793957bddc042dc5400783c01e0fb4dfa737922448903d13aa9b15b49122448c0c2ef770783ef7bdbd4bab0dd9af261,0x1b69c732826758cec33b1091ca24d19df99d8e77e66674cce5874ec4d4dd91d9401e0f00783ed379bc6f27281e0fbdef6f49ca2728c0c2ef774beaa6c54ef2,0x3400e9c76b2f22c4365190320640c8378c83789346f1268de32119aa322ccd4daa893424d53789354cccccccccccccccec90666675302a322e1b869be9bed,0xdb6d0bdc001e0f0b83c1f700b3c2dc1f41f3ef99f67f9a000170b84708e14023850a0fb7a0fbe6f9b6db1c2a6f51e803569e765c1f41f3e5f33ff7f3fcd00,0xd37db6d4e08e99d033ac67619d7e08e5d399df99d0b2fe9d33394ea18b29da552370d4e6a90454df4822b69d854d074edb6db6db3eb596e90457f42db6db,0x19249269e49f9238052492248724924921cc48148a04de913790446f2088de81468aa46ccd4e4a904441153790454cccccccccccec90667538aa91b86e1a6f,0x37c71b85ef2ee1455dfde5155e583eee24f4de541aca4925c6b21acaf24971ac86b2bc9221b587c3a7946667249219999999c92492492492492481246924,0x267f33303878999999c3336f48e1dc1e0fb83c1f33338728ab0e51503c1f7bde66e0f28a8a2a9f3cadabb9d9deeca2a28aaed3e2c2a01613be93f24f4940a,0x107def320fb945451561f0e515145466660f330799999999945467241999dc1e0fbdf0e1b945587c39454e5ca7f49f527b4666660666c6670ccc1e70cde3,0x40000000000012009bdef7f3e7cf950ca7cf50e9294a884000098009b844f90fa7e0095bc012c06900349802600256f08907def707dee0f07dee0f07dee0f,0x7f20029d8f3aaa91b1e94dfb1eb713329e29d73a9fffffc8aa753b972a7b6fd4e74c14e99218f53854a6e000948026f7bdd2b780026f7bde7f99fe5200009,0x2cca78a751ea7ffffb1f54ea4528d57ea4d7d8fa953a964c7a6ffe1a53329e29f689fffff54ea395fa925f8c7cfd52694ffa9664cf02a9d4d3fd8ffffff,0x294a5294b2592ccccc961d6a34fb37e7ff11aaad65520afff7ffad5acfd528a5fdfdfcac7d952c7b5664d918fab1531f2a9c5f63fffbffffffb25fb1f5462,0x5374c749bd31d296d4a3a6b6a51e3b6951e3b48d2333325a7ff199992d2f79ffffed23349248d1a346924912ccd233259992ccc96664b333259999a253129,0x4de937f937dd29ac726dccaaaa892a057cf9a6ff35296acc726cb86d5563253ea5f3e7f7e6ff3529a9ac75bd53ca9be9beb1f6aa156b1f65546aca94a537,0xa6f7bdfcf9f3e5294c4a5374c4f94a53f4a52c72529639294a59a42cd76bb796f2ca3132a64c94c690a63325999294a5294a5294a5296666f69294dee94f9,0x9a15e29ffffe9c15349a136f5bc61429a2debffb1ff63e7ff3f569a347ecf66344bb9ffffe8629a02d276615310d345bf65668b6fcd09664a59937bdee966,0x32ecd792262563a8724924fffff4baaeb015e5e4924fc524a48b515e4bb35e4811270e49249865e7ffffb655777925d2cc986d92a853fffffff906da66344,0x37097bc0777f7dd2f2bac15752ea2a8524bc5aaaeac14bdef76f09bbab85a70ddc2e997701ddfdf76d09b3abdbf7577bc98dd31a5e493ff9f93c0aa850cb2,0xfff3fffc526bff8b4d7ff1bda4b333474c91d386f27fff4ffff4b6951e3a61728f1d29664defe06ff077c1d7bc93c0cb8381d7bdee9ed27a46170b7965230,0x1689664cffe259930cba560a7ffffa4e42d43998c32a4aaf4990322302963a393e7ffffff355cbeab57d8f33f88fdab78d56255692df9685932f3f16a29f9f,0xa599241b906e94b5690b5ede8ed54835294c4a6dd328ed494dfa5359aa5ac85adede906906db6a6caae959529664a5294a5294a535294d4d4a5294dc5294c,0x2ae15fcf95ebfcf94a5295f865375eadd2f5ebd7af52c94aa8bede56ca2f522946a5eb392b54bd294a6e9ba63a57a5b528f1db528e94c74a61728f1d2cc9,0xd342ce4ad55fad35f4dee94e195e95fe57dd2990b1585865b0cab449566932e6c91b14b2d2b952fe7cfffe57fd7ab25e558af294e19c3294dccda330967a,0x16fcffe24eda6acc9b21b75566257ca5ffff7fffd46cab5955eabffdffec95ab5965ffefff58ffd63ecbffcaa99331a21a15da9ffffea8d549a2deb793550a,0x36f7901bc86f20b9994b055fcf95ebfcf900005e3792fbaf58097af5ebd7a9656f43b78e2f51c97dbcbc0002e1708ebd785bd1e3a0638478e06663a5469f6,0x192f22cd5252252228f515da89ba6e94c9244a6265d3484dd374e1bdc2f705fe5782ff2bee9390b5bc3793186549b78219c043755bc72fe4ffff2bfe6afd79,0xc9248b3549ffffea795d5babc5a8a253216bddaeb1126e94a65d31294a6f484fe91e6ffa45ef2f4889bdd37b86d57596af7bcbde79a4523ca65e5ef22c757,0x18170b8049240bc97a45202e1703334c91a4921924924fb37e4fcfc927e492ecd7918f8b3149219a5249fffff2490c924924927e49229452492ecd7913163a,0x2b3d2b857c56aa560927216bdd8c32a4dc0025c2000522f480fd23c9fcef797a440bdc2f70da8ede3bde5ef3cd2291e425e5ef22c74724925225226d115e2,0xcbc86432190de49206d5219219706e0f7f7dc1b8379218a65298522cc4b2549249df3be290522bd525ef7baa54a9126eb2d2c849bcbde03bbfbeea892a057,0x1ff9329ead09ad24933048ee7e7e6b457933fa8d6824a529ba6e98e9fa63a63a7fffa6ed21690a6f21bcbc8606d52190f7c87beffef37ae0ffbee0dc1921ef,0x605e7ffffc708e13ffffe0469f66fcffe0330490c867ffffb469249f9f9f9f80cc102f3ffffe384709fffff137ba53687e9ff9fdd3686d0a6e6712d557f3f,0xb7dbed5aa0b335672ca76606a82ccccd1454631c5fa83ffffff902a0b1e4969e0d5059ab3303508d3ecdf9ffc066086752da53ffffda34924fcfcfcfc0660,0x15381904d344f01edb54ea1956b2ae85407bfb6a9edb6db7f6f22da1668dbd078ae9c07b7cb06db402d1148ed969dbfb42db646fdbffb56ad27c66b628b4,0x203a8add40380ea76653b953c53a8c01fff53d53ae4559ac589ed3d94eb7929eae05412065b16514dd4546fa701c0cd8f3600701d980cd20953f214f5caa,0x17358f63dcb9e4572e5996f285b9399fffff4f32736dfc7314ff52694ffbfa0cc1265e6a8d617dcffffffe48f1dc99d3372016383933a66e6385fb9515151,0xddad631546caa36317f6d515baaa9dcdb6db6fede45b6d04db8b5b7aa35ad28c5ae84836db2d6b7f685a15cc2b6ffee5459cb019032e6721ccffffffadf5f,0x70de5b951672c0640cb99c8731cffee7eb8d11a4e48d223494ea7b6a9ea9d8fae6dafb5ea3939073e085eeeed6d11a4e57f95ee5cb4e4e5caf5e0674e385b,0x1b83de459116524b821734af76a31a28cb67ff3f249410c96dffe29dcc8a324b2c9714a2524a49766bc91465e8c043259240b2a0218d717c10ffffffe4be1,0xcad7d7fc77ff7ffffff64ad51393a6e63dff8eaa2cca2a2a36fc8b2f9164a2a324b291644593953b953a8d0436e5c5209762be38de492ee35e4459021ef,0x18d3ecdf9ffc46eab595762bffdffeb92a09997525d6a1834e67ffffae95fa7fd1fe4e7c756ad6597f7f7f2f8eb2a935ffb605e39ab378eb278eb10d78e,0x634fb37e7ff002b058a35467dffefff41459976a08179fffff427dfb5fb5965fdfdb2d97ffbffd006acc16451aa33e5ffff7fffd92801d39e165fdfd9458a,0x15ebd7b1ec7af60297e25ea5929ccd81a36008d782f74cb7b2de0bcd440968459d61c330c4ebd97d7fd7e9d78a8bc14f1d7dafb1f179b1e667ffa964a73330,0x2815bd02bd6f5ebf52f39497a051c25bd6f5f49026792ff48143a90e25ebd7ca5f08d4e6a73539a9cd79a9e483539a054ebd52f5bd7e1c2bd8125fc97af,0x3486108ef7b9de4b9c87483b9dcef79792f2f252252272230952f738c2d1b0a4702ed76b85e40bdef244f7fd23f48bde21bdefc8bdef2490cfffbdcccce6a,0x58b2620a8eb8c695b1552ee8eb9714c262eaf8e37924bb8d1161861abbee0f7e18c312498da8a8dd27a73aaf777bcbde522f48bcbd225ef7bcbde21e548,0x191a2ac30c39618ff7fff863bf4f474924c715151fa8830c47471b1141477458d262a9454545454544a0a282947bf0c77e1851519214151470c6184f88ae2,0x2a330c618efefc318614545454628a8cc31dfdf8612fa3ce98a261e94628c8a31464ef9df1468e918ca626a453294ba8c6131250145945944146451515151,0x35067cf63e9999a05e7ffffa6040c9d048d1a2592968d2480d1bedf60606663363360066663363368e0ccca2a31454677a8f7a8c51ef8a2a2a2a30a0a5151,0x21482159a80000104821402d00b7b7a41a41b6db4250b2a5359320ac964b2592d412c0b359413f066a0c9604e20d237d81999981825ef3fffffec857d902,0xb00267dd801987821237d99ab03593e7cfffffb7ff9138a4cf06ad67b4f8d19ad9771bedf6ac16cd6c159ab5b5b569ec686620dc837bdbd9f483605094212,0xb7d99beccde8599bc73331b1b476666b868209669ec09097bc9fffcffb2244a94f9e13c952009e13c0001782f5eaa4f80c9d2f5f7bb025497af069ec7693b,0x1691a46666fb4ffe33333264d31c67ffffb3333254d31c67ffffb245f4929002650991a6919a492468d1a344b34924c599a46]) (by decide +kernel))) (A (f8 n91d8_2 (Y n91h 1102 2048 [0xca0074e38597f7f65691a46666fb4ffe3333034bde7ffffb3334009ffffe0000d2349248d1a3468cd19a49240666919beccdf6660666066636360691999a4,0x166fb33033303331b1b0348cccd20469f66fcffe056b2b2c57ffbffd06608179fffff4023856ad6597f7f6cb65ffefff401ab30593915c732b52ffffbfffec,0x6f2f197265aa4942cab925924ef9df196297243792348d233337da7ff199981a5ef3ffffd99981a004fffff0000691a492468d1a34668cd2492033348cdf6,0x1b6f1ea1d56b2b3d55837f6d116d680adb6cb621b6859a36f41e2ac1ac1b6805a1a11da16cb783db2db41982f2dff7ffbf6fdbe4965efef3030965924bc,0x5d82b6dfdf9ac33345c8f23c7b33371f38fe4658ffec5e3d9caacdfbf334f6666ad5ac37e6b0dfaedc8b586b0ca7600637148d9812d1abaf5c7b46acd5992,0x1bddaf5ebd7af65284525ee57c705e666bd7dddad6f22d65e46906fedaccd1566caf1e3c15b6db6cb621b6da0d6e2d6def234834836d0b65b8db2d00b606a,0x7197bc929dc92c925225223997090ce492e66114987821e0845287097222fffd7fe275e2292394cd919f4cf92f5fc788b6f1f78f5f57d5f76bd7af05fe0af,0xf238f4c68f4267c9992965924b925e631454649277cef8a316d2bc90393b15249c8b3722c3c1723c8e4671f3f48fd21162bc8b2723c8c938f925964b9204,0xedfc8a7e457533f4ccd49277f7f7f7c9249249249249249249319146492493be4924924924b99b91e465bfefff7f23b7edfc8c907e2965efefefef4fab8f,0xddbb2ddbb76edd96eddbb259ecd3e5dcfffffb7769e9576d0156ad6597f7f791c8fde47efff7ffbc8edfb7f23c8c9241f8a4efdbf6fefefefefef924e476f,0x2cccd7bb91bb3566b7e46f233ecfb3eb3335c2e170460284fad5ab56ad5ab5ad6b3566accd59a58cd79169595266bf66a0d418e9b3595ab596e5cfb37e5dc,0xd8fd6127f9478584feb163f5ccdc8f232dff7ffbf6fdbe4965efefc25796168ea4942cab92492e49798c51519249df3be28c92e48b595e48369e329246666,0x362c7e00fd62c58b00001f921fac26c241209666fdfbf7eb1fac7eb1fac7e4a7f58b1fac26c7e0b163f5ff7efd63f58b1fac58fcbb558fd62c7eb160ff1d8,0x2009669ec09097bc5fffaffc4ebe7af5e02002da1417af05ebeafabd782fbddaf5ebd7af608a7af974ed7c5f67ddaf8e0bcccd7af5ebff58b1fbf5effac58,0x3840240bc91c2384708e000d85b080498e13c3261c3ffe1c3fc2d1979c3870e13c6b0e1c310e19249f3c31c002632619864f33cc5b6a34952384709863840,0x7a37a33e5d3cffdf8081c56592fee38f4684f3a73c2cfbd1b3a37a3280d01bc8b2d886553694d2ad3534b5790a3425e063884c71818e2131c679f3e7c8470,0x16a484081020439722225a6a2844708e021aa28e0200027c9f007a2033e744064fb3ecb3ea1f53e80b4c567f47a33e747a313aa0101694acf9f427b569e164,0x37f2204790000b85c23881009914708f1c00198e672012e5ad16a5c8732fe5cfffe447c43505e5a7af3f7209d00a373040470823e6d514700010c708b88,0x3a75e0ba3a1aaae82d89aeae8831063ffd3a584d6569d8e2ff47fa3ed717f91f887ea7169fed7d3585fd3fe0c7c2f7011e44008f222e0c731c173409a9a,0x123083e9f8027e009668c0069300483328b35daed735cca2d3d92966c0818131944237474747400c5d1d0d69741a14d7974019e8e8d3f469f91d099569dada,0x4c1b200066606ba8b28a8b5cd73288364d1313624ca75033644d85300026ecc094b326f7bdd3733026f7bde791853ee483302400000000000001300137089,0x1b2828b328803305ee51b85cccc085d4546f7302c0dc0cc170b85c0c0826640d8d0004666009751b945465f4f77fec0ddfb9aba605ab2bbea38dccd1800ee,0x7cf9a6ff340002e1708e6f37858e00818e1401ab2de165f0d71cd994be7cfefcdfe6805ffe381d340c7942adf6f5b2aa6fa6fbc8b621b63856d2a3d3b2a18,0x7e6f89e8597f63dffd51a341d3b78e563aab73570d6deaa1837d37a18bc8b6c43551a341d89a8dbb23a6742f7037f93781bfc9bee0156f0b7344ab684d9d5,0x95a403900e46f4306f4306f4306f4308e956eaaa2655b8aa8610c537a18a66833419a0cd066f33453d48d16f1d05b29ab37441661c35f8a6e0a5d3a18fd,0x164def7bcff33fca581998120000000000000098009b844f90fa7e0095bc012c70027ff00349b34606690b35daede5bcb2dc4d3d92966f6818d31a42118e72,0x1bc965dc23ebffbe1bdddef7bdededdbf2bc758a059a36f41e2b646b06d91b6d0a081a76da689f5acb76c8dfd50aadb6edb6b4056db6da9664a59937bdee96,0xdbd07038c0c2f777bdef70783ef2ee03bbfbee0fbddb0f541e2a781332576feaf1d72817b85ef6b074ec1d391f57452a83c56d3030bdddeecd792e175f92b,0x9dcfcb04dbe2f35021a1204ea8840d5823d978f6222bcbe63fefd831e99d4b2a3c70b346deb7e55835836db40023d9604ab285ee17bdac1073041d7bdef7,0xda11a7d9bf3ff80cc10d1a702a7ffff833040bcfffff8e11c1a34924fcfcfcfcffe7ff02f7060cd1608307cb06e1668dbd6feaf9ac1a65454d136fa80cc22,0x1bdddef7b983ef2ee03bbfbee0f977bb620817270a9a3a3c2999abb86578f1540ac75bd704ad91ac1b646db42810254d16cfad65bb646fe9db6db76db6db6d,0xa5810049a412c0802520017bdef09e13c2784eb754f9ecd126c00584a529718800120f250242f70bdfc0dfc83bc83af7bdefe06f70703af7b858206ef760e,0xffe684e8a9a02d2b7d9a02a6ddd66b1627a9e7b4f63438d468af295bdef7bdef79f09e7c27b82401309c12009c400000000000000d2000609048241209000,0x14a6f51e3a61c28f1d2cccd619ac35db16b0d6196f2671a99294c74c6c63c69f3fa33d38b4f604cfbcf9f79f62c5919f3e7d916634331a0d2613cd12ee591,0x15ae8e199c35528ccccd38b36294e2cde53631b174e2cce3126f8e37f362c793c5b166328293c4ee7e6c1b8b5e4d01a37128cce5e3a71bc4f98ff4fec47,0x1bde7cfbde7cfba2053f0f3dc7a71c8cd8ccc0e1e826670ccfe6660951c30333c4cccccf41333333333333409999dfc1f06f7c386ec1561f0ed09399f3d9aa,0x1336333039032233390cfe667f33304e6660666c666e211c85c1199c867f333f999c90666813923469249f9f9f9f9f390ce4f9c86725ef7bdfc1f06f7d0741,0x16acc164c3ab8e726a5ffff7fffd929b1a9e29ce1fcfe754e674e829ccc2b56b2cbfbfb65b2fecbfb2fff7e74e7a8d3ecdf9ffc476999c8a932e494fffff,0xfcccf4e70c0ccfe666666666666666662291999b1e4bd22bf0afc2bd7af5ebdcaf8857c9070cce1aaa466666741469f66fcffe23c55acae515ffefff412d2,0x4f5a33338f4dcba447c7848f16823556a9d3a292291702bd22bdcca5e72d2f7028f524522e614cccb9a4e0511244297af72e9cb233633303865dd199c333,0x1bc1ceccba5465494c19ba24e8d1998547307c1d8266e8570733a6811199833049979ca707fff839982734088e60dc4a32e28e60d827c1ce99eb46676d9647,0x8593187571ce9d4bc1e31fbf60f07a674f8f3e3cf8f3e3cd827c79d3d8b8f1148ceca7b1071ff7fc8cc2b1f5662e1ae99560d60de45b10da1658f65558b8f,0x31ecb1c03f0251c70a156fb7aeb1560f9be5837916d8868058e11c2c0951c2cc4c4c4c3066183c1d83c1d83308f9598b3069157529d42b18ac1a094d35698,0xcfcfcfcfcf9c86727ce433902f7060f9608307cb06e156fb7aeb95f3583401ab2de165cbcaafc93ad52f9f3fbf60f9a765fde0f40002e1708ec160858e081,0x7f3ff88fd333b05265d8a9ffffe678b19999410339032233390cfff333300abe66660667c1cccd8ccdc52390b9233390cfe667f3333da8ccc342392346924,0x70e7b0e7cd61dcf2f9fccccf199b8b46665cd1999e3333dc8ccdbe2333333f999bbc6c817cf7f0ff0fdcfddcaf9f93f3fc3fd68a355a8cccfe6749469f66,0x1f9efe1fbbe5f5bebeef17fcfddefaae5e4dde3f9e3c78f240478f3b853332ee91e332a68f1999bb64edd1999986466678ccd02a3337428f0e78f3b2478bda,0x17361e3ab06061612361692355e8cccec19e3c78f00c478f3bb478d2a7808f251478f3b3478be277e8f24d47d13bd4e7d19e3f27e4cf1f93f27ffbbc7e590a,0x4c3a333b999a8fb06666ed928f333340c8ccdd123b85c12362c0244122189e26665d1199e266760ccd479999ef4666df5199999e2666504ef630d8b162c58,0x99bb74a3cce79ba346702f123ff82441220c6c6678b19999414998181d83030303387198ccce3a4c2c6360d2123c49a4cdac28fb17bccbc85751f62c28f33,0x17408199982e1708f62c04708e11999bf89c70006b0cc161af8b638b58f2de6c32e04cf2930004708e0d8c7060bdc2c6360031c40ccf1633333b9dcd47d8,0x84796a25294a6850c59b10b18b3790b18d8b862ccf2505f1c6fe6c58f2612c33328f028212f8e38e32fe523fff9b1fb0ed579768bcf21227e51f84b7a4621,0xd066c40205e3a1ffc19938b62c090bdef7c3dd0905d0905dda742ee159f3e9d3432810c23030a09c5819c62485c2e0e8482410a10a153a71c00c0e3d0b431,0x178ea5dcffffffbbc5f7728e98581d9c7b1ea095681d5c435d220fe999c6a85d543353ffffce9c73b280e19238f429f050c55b7ff73f733f0d1f5a68d1fbf,0x40e1c92064530c927fffffddf2fe1c376e996166c6491e01c3924927ffffe13e2b0b7e524c64924bc5a8af2480cc10dc279ea7fffffff24fe8b1544c2014f,0x1c71c7135028e395f40711d1c770c82638c383dfde70536a3e4a1ca6fea4624a3cf524bdd6aabab052f0234c6493ff9f9265e7a86994be2d858082be19204,0x199f9bdf3838e32499989c13837c71c71020aef211a4f4658d59624766f113c34f094312acc42bc662706e0f79c1ef7808e0bba4085052b410add4a7509d2a,0x41e17bbbddbb60fa0fbbe6edf9a16d5ac2cb3a0fb97cdfefefcd00a00017bb08e11c285d853a167728507dbdbbe6f9b6db86cb10d9638584aa3d0660c7199,0xd84c8ec92723c8f23c8c925dbb2592ddba125692c92c92a25525fc95465e4791e47919244eca3118708addd9421c965965965965b2d96596592c96ef6000f,0x1c0f6db6db6db6dbbddef7bdef777bb76ef6f76edd0b6ad616585bdca8915fefeef4ce9dcee77773b9dced9dd942cec2dedededd60cac62db6decb10d96f7,0xcfb00b9e4c5005ddeec303af5e0c74f09e0016d0a060601a0afa567d9ecd902fc0ebc214204db8b5b7b3ecfa41b6b59f6dbb2ddc0f7f5adb7a33ea67da68,0x1f37e6fcf900b0000bdd84708e071e59d80470bb000f07c10bdddfcf9f3e577240cbc37102b855db3751c23c2a51c138b4f60485ef7bcf742419e417ac898a,0x194d8cd12ee1fcfe742cec29db3bad5acb2fefefecbfb2d96cbffdf9dbbd80783e085eeee16d3dac025e836772d037ffa0503fb7a8bca050373ec2e66f41bb,0x82400000000d2006009000004831c09bdef7f3e7cf904c06382257129f3d9c24a530b5005cb9f66fcbb816d5ac2c816950b2ae5fdfefeff6edd96efeedfec,0x200bf0cafbddaf5ebd7af9217da967717b9736fd95af8e0be1728ebd200948026f7bdc01300137089f21f4fc012090638137bdef3fccff269606380129000,0xddc2f162b2a7b5b020f6904b366af0dcbf37fff95ffb7b2bcbd85e42e7d8059a956fdd5df9b5f7e7c80580005eec23af5e09b91c79677f8ff04dca385dc70,0x5a7e7e7ff3ff874d469f66fcffe0124ccf5543548d3a7f09eea9ffffe06598de86f7227ffffa6746f3dc46f3469249f9f9ffcffe7ff3ff977b05f865782fb,0x16666606066666068013ffffcd998d81800019a46692491a3466919a468d19a3349ffc80d1bedf803d00f53ffffc198205e7ffff833026840f7904927e7e34,0x20d23349f66666fb4ffe49240666919beccdf60666660697bcfffff0]) (by decide +kernel)) (f8 n91d8_3 (Y n91h 1102 2048 [0x5afeccd2c862b6b96d7ffb335bdb4c0b335b35b302d6431590c5776c0db02c16cccd7bb06041810366b3b064d2aec19999aed999999a5b5c666b6b6666666,0x2df97702dab585902d2a1655cbfbfdfdfeddbb2ddfddbfd9283304bb9ffffe742cec2d0bb0ad5acb2fefefecbfb2d96cbffdffedb3590c4ccccd7bbbcb666,0x100209040e801805a0141af45adede9069068597a365b6d4a6c2f414136f45adecfb3e906dd96ee07bfad6db3edb6dbd19f533ed34607b6db6db6db6dcb9f6,0x70385a181e83560b7e8de8f46906906805e45b621aae9058609e5aa9664a599241b906e0098016e12b021fbf208504de8b5bdbd9f483656bfa1520cc09000,0x35ab5965fdfdfd97f65b2d97ffbffd066020b30107a241b804acc165fa37a3d1974f81ff7e41038a856b7bd1b81e906cad7f71a0cc170b82774412081d003,0xdddda74eee3d0b74d0c055afc56ff76dcdddafb7a18ab973ecdf97702dab58593a37a372feff7f7fa176c2ce8de8ddfddbfd9283304bb9ffffe742cec2dbb,0x6eeeed7d9034177640d2095777769d3b204a9a2d602ad7e2b73776bede864afa2d762014fb9772fffbb7c087fabb9f6177776bec7fa0bb974eeff76c7fab,0x6db9b9715e2866ae5cb96cbb972daef245197a32e4b02d296496ff7f925b92db7f925dcc37779d192596e5c924be8b5d88053ee5dcbffeedf0a206aee7dcf,0xc913fabb342725777632ad89ab7fbb6a372e2bd50d55f45aec4029f77d1bbfdd905578d85eecee9dddeecbb9748b20aaeddb20aa4e8f464970d07760c255b,0x377a32df7d909524b6c84a92282576684e6aedc12632ad89ab04372e2be50d95b5cfb9f6feec832b9f7792497a377fbb0ddabb78cb7df64194fb92596c832,0x2f9d207cf92d05a0fc9f93f26813f27e4fc9a059125bd6f89f0e17cc902bc944e09944eb8d44ef8144eafd79386e8fcdb5cfb9f6feec84ab9f73e490de2,0x847038ed676011c2ec003c1f042f777f3e7cf95e896f96b7dc5bd722bb672a3847870a381d44815bd020992deb7be448137c8132408124b7adef59204d42,0xdafe52e5c580b0de837bd0403c1f042f7773b6d067b5b020b784bd06f41b97e6ffff3e7f6f95795bfc85e833ec1810bd06f41bbf37e6fcf900b0000bdd847,0xcb96cf92c150e55f83617a0ddafbb240af41bc5aec082bdc965a15d9ddc970e32bbb92efffbb7cc8902bbbbbbbb240aeceec2f0ddddfc1f06ef776bd812,0x376ce95c2f0f95c2e7d85cfbb5f764bd5e33eec082bdc961767771eee1c757778cbbb83df76f9d12f573eeeeeeeec97abb3b3bb8f6160fbbbbb14576bd7fa,0x21700bbd8000585ee1fbf9bfddef7bdf9bbddec2f78d9dcbbddbf45777e6fc80004b859d805c2ec02e170bdd805ee17bcbe45cbdef6fcd5dfcf9f3e572a,0x22371171c237446b0ec39e820000b85c13c20c38135207d0800b4a7de8046e22fd508dd83ac3b0e68697323c49f1a676961204aca202798802f16bddadf6a,0x1b26e89ba3b9dccc2cee5cceceee773b9dddee0f07df0e196fc55c7037c3760fb93740e071375c8bb678961ab9c424770bdc00212c382e2223701111c710,0x37bb009797bc87725e4c325225222e752e5c261bc0b607b585c1f77b07dcceee0f07dfe0e37aff64dd21f726eaec1f7b07dde585e371eef0ebb07d937560e,0x19df1464b9162a54ea4434f3540bc5af76b01082e0172c2005d22f480fd230dfeef79772ef617bc3786ef72ee5d22fc85c2e012490eff7f848177025e91480,0x37fb22e90f9772d46d464931bfdcc3aed4611757df645d1174a2a2a2a2747059d851d0b7abb51845d77f791749ad5d83c4a314628a8c9d1b914640b2a4ef,0xa8dc92492492f16bb020af772e05cb81915c93f7fbb7d4ad0f9772e5dddcbb9731c32492e4924c6f724924902d945ac14546e5a8ce428df7a8f7a8ffbc8ba,0x804b859d805c2ec02e170bdd805ee17bcb7e4ae5ef777f3e7cf95d0aed9eab85e222b85b5dee5c51b9702d2b927eed0f9772e4924b925cb43f0ddde5dc9d1,0x13333333bb9999999dd9dcceceee617b85eeee4f561f0e4f539bbe45cccccc2daed600177b0000b0bdc3f7f37fbbdef777bbd84b3bc6ef77875ddeefcdf900,0x1b9772e9163251e266672492ee433333bb3bcc61dce492912911ccb8b1d1c33989dccc2c2ef601733b3bb985ee17bbbdececeef777b0bbbbbc3d93d466677,0x50f9f724925cbb43d41abbba80576e155a8b1a56c5540b2ae48b254464778b199d941033c6e5e30f1ba46348bfcfe6767601518c9472ee5e377922cecee21,0x1b85ddcf38eaeeeee0df7ddbeb5687e1eed0f9f77bbbbbbbbb43ec1e767681bbb1b52e31657786d9fa594a23ab9f77b9f73e4973cddabb20eaefbeed0fefbb,0x1bbe8c212afbec84a212a7f47a33cd4220b3b070ea5dc212bbfbc84a4d8aec1e29f3a318d25162aa493be77c04325c8b312a85224a79ea5e33eec082bddcfb,0x167f4a1ab4fed4fffff3637f2a176470fe7f3920d02d1a4927e7e7e7e7ff3e702da7b584fe8dcbe8c378ba37dfd1ef9ffefd3dfec84a43e5dcb9f73e49083a,0x295135698194ac9816cac45500d4bc1f83fefd83c1e99d04e83120b4c8d598b86c0255835837c75b0155ab412ac4aad47b2c095653aaa34fb37e7ff120a6,0x19249f9f9f9f9ffcf9c9898989860cc30783b0783b0661212b31660d62b0194045783d60d32aaa60e0028028cc523983e0ec137feb839d418905a1148cd2aa,0x1ffd922f9efe1fc155f5d2bf04d7d68a55c956a512beef7ceb28d3ecdf9ffc48699a06a86b540e53ffffcca5263816a06285e91c3ffce052f99ed46ff9346,0x1b1075585a4832a55e9452b0506c1e3c78f244478f412478d7282e8f1956478e0828228cc5a33c68351bff49491e3d03d1e2faa0b23c9391f550513fc5f,0x294c74c6c718d6147d8c7135ea112c547d8b0a3ccc623c4d47d838209479a0e47001625f942158a8fb16147a4b47dd41f4ff5638e386c420562c58b161752,0x3614799e2d8b3199e277351f60e08a51e683d1c0146672f8a71bc4a8f43fd3fb0a3d293121fd0a61da438ca4966664a9ac362d61aed8b586b0cbad341e4c9,0x2418249d0d420a14aa750d21948c652194ab264d716b7b8d20d20db6df1d65860aca94a714e2d8b629b09c5ac328f4d8c6c5d22a4e2d8b41c49be38dd47d8,0x6b56b2cbffdffef8efdf1d65fcab4d7fe9664a599241c4837f4296ad8b5ee35d0d20dc7d0a65f1b8de5742e87f7e4174359aa7166838937c71bba174241,0xfe7a13b89ab342f56437aac4950d94bfffeffffa91956b2c3557ffbffd9287f455d3341d5079431aa1a29fffff04d7cec73b28e192812ad42c9092864a02a,0x88942252f5e225089471cccccccccccccccccccce199fccccccccc4523364e97f82bf0afc2bd7af5ebd81a36008e1999c372be18a5e71cc56a8d3ecdf9f,0x15ebf8e17b0346c011b95f0c92f3b78fc1f07c1f057f82bc44a5e2252ff04cf163333282504ce19c846670ccfff333386e844a3348ebc1f061429999872bc1,0x4cca09413386725199c333ffcccce1d21688cd242d1fa3e14a7cfa1e2d1e2d10b45c702d10b44609ccccccccccccccccccccccccc4523365097e8f5f857e1,0x644952486c14927ffffe1c59a102c648f0e490c72924fffff82abf850a2c300949319249249249249245a8a4d1fa3f47e8fe347f02d1702d171a3ccf1633,0x6914812e8f1c4ccccce49219fccce4333870cccccccccef318c2d1b0a472199c9249489488e643350ee78c91a498c924927d9bf27e7e493f2498b363278e,0x18670e1999999999e3318c2d1b0a47249489c47321a286b1d199e2c6666507133c6f2f8c38e748c6917f999998974731a44be38dd17a3333384c8e4ce304ba,0x33be2ec52435522d55215608cf163333283899e38cc718789f18f18fcfe666670f518c94731e2638e38a3046666709d1c7d8c192b8e064a3c71333333924,0xcc61c1383dfde704e0e38e38c22589a5045951644712141a5065431eb1c718704e0f7f7c17470525242e90aa878a032808b198c63098ba9224a88ca4924ef,0x38e2d8b638e38e331c60b658e3df8f7e3fef382707fde704e0cc7be638e38e38c92416cb1]) (by decide +kernel))))
  have e8 : 235 = n91d8.length := by decide +kernel
  have f9 := S n91cfg (nx := n91x8) q8 e8 rfl
  have q9 : L n91T 9 n91d9 := (f9 n91d9 (Y n91h 1102 2048 [0x31ef1ef1c2384708e11c031c42e22237f3e7cf92a08a7a2a48a8a8e11ca9a8e02211c3108e0231efe63fc3f1e381fe51e3820351e38478e1f8f1c0ed28ff0,0xe2238888888b8e1128c8a32fa19fa1928c8a32c71c63b8e71d871ed4e3a3e1df71d10e1c76d38efe1c17b8063885c4446e18e2171111bf9f3e7c8470c4031,0x88e22223894648650c946456d15945951624238e22223888966423894648650c9464579158455d1644585160457515c4569167458d15f486d08b8e11c7111,0x8005f9f881d7ffffc77bffffe0fd5ff9e751ffffc44e8f72ffff3ff98e38e2238e22388888e2238e38e223888e2e38471c4a3228c90ca1928c8a3211c71,0x33ff85b93317250ac22ae8baa2e8a7ffff819662e2a14f5c89ffffe5bd16d45cd1704d1a4927e7e723ffffff3ff9ffc410904afb7e08e3f6fc11c7f3f0002,0x31e38031cc705c88a2f4afe7cf9f25dd16d45e517851c2397c51c102a08e188470c6f1c10d2bc70f31fe1f8f1c0b4478f1e387e3c703b8a3fc08628d3ecdf,0x10c6e220237c4181607e1f842c08638e31c181000282387d816040efa607e017b8079f217f3e6e0c731c172b28bdabf9f3e7c80005c2e11c23817651e3c7,0x222018e2171111be2238e38b02171111bb0308610b02000170b830210840c1a03128031c42e2223760610c21604c2a2dc8c4230c8c2203048c5230e804581,0x4c1266318a15a46354fffff3638f239c3f9fce39c768d2493f3f3f3f23ffff3fc0029bf316fcc67e00053f3fffcffff0f7affe2045ffc779def9fff0046f7,0x12588c7a2de8cba3248c728e666d1c70028caac4f10781347883dc71a1c46616264b112c5f3ff92588e3c78e5a2483f99151099e146517cc6b28d3ecdf9ffc,0x10783c1fe41e0f25881e4b1790798340f0799640f2b68cd20792c44b179f24b112c471ce39c738e71ce397651e3c9071e399040f07993587099940f258bcf9,0x18f1c0d7a8f1c03f21fdfe6a57fffffcd1af9a85f8fff9b451cd5a8fff9e2411c3108e18de3821d578e1e63fffffc703c0a3c7040ca3c70fffeef478e0f,0x134ea3c863c8639b051fcfff1cd328e6b547778da235682f70fc87e1ff3fb848642172b88d52bf9fffc865411c24211c24378e06c95e38798ffffff1c0c72,0x791fffe3c4310f20f828863f207ea8862190c864321fc87e1617c2c2fc84c2290c84d629095d46cd4842c2ffc2c234abf21fc87e6c57fffffcd22f9ae5f,0x98f45dd1bc46e11b75f51fa8fcdeafffffff23ff88621ffcd22346be6fd1ba5f3bca21c547151887918a8c43c843ca21c544eea83110c18ffddefc18fc18,0x24a501d64cc0820a4d10847628200053470c71651515151fa8fe0c7e0c7d44c2a5151376944af237c9460c418ffe0c418032a2a26e5289505c851831ffc18,0x92941f11fdc04598e320b8888dc94affc94a0660b85c094affc0c820390831fb62df6bb08b7dbec6dd31c74c695031c9471537fed8b08808b6204a537fff6,0x210afa39aa7ffff833040bcfffff8e11c1a34924fcfcfcfcffff23ffe73137e62df98cfc000a7e7fff9fffe1cb5ffc416bff816147fffff8022cc221f1166,0x67ffff99245e11d147393469249f9f9fffe1d55fffff3ff872937e62df98cfc000a7e7fff9fffe418ffcdb28ffffe22947d17fff9ffc08d3ecdf9ffc066,0x19ffc11fb633f0467e7fff9fffe1c05ffc41ebff86d547ffff000a002bfffcffe7231a7d9bf3ff8619331d050b0a2c08ea23a6a7ffff8f04cc73d42a28e92,0x13c8afe7cf9f26e1170478d1ce51c239e651c2387e39f351fe011a7d9bf3ff80cc1044467ffff808b31d84102f3ffffcc9a03b283edf98fda493f3f3f3f3ff,0xdee01e7c85fcf9b82deb785cb123caafe7cf9f2000170b84708e11e3c7040c78e6890470c42386378e08855e38798ff0fc78e04b1478f1e3802deb785c882,0x6e11c2384708e0231c31bc7011bc70f31fe1f8f1c0ce28f1c10ba8f1c23c70011c713b082e22237f3e7cf93728b8a3d68e7a8e11cf628e11c3f1cfca8ff00,0x145e8cf328fff99c55fc7f87e7f17fffffcdd2f9fb5f8f1e39b451cd5a8ff38fff808dee2200238e3e42e22237011c713d482e22237f3e7cf98e11c318e170,0x9f747e1626555154488d1e38bbc6ef7ddeffccfb2778faa77a2132fc8bea920cf923e28a09e31f133d8a3e2654d474648f18eef1ffff377a399b465f147,0xba17425251bb45c920147414421f0269072026be06b1018c48b51fa418e38e3fc7eef7ddefe261d6389fa5896347f562ef7feef141311c4a52c713002800a,0x6e222372929d0ba1292845810c6e220237c40a4a292be1f7425250638e2022007a905c2e052503a1032c8101200268238001411c0e320c44710b8888dca4a,0x267919d51cb5a92108a8e7a119745e5210478d1c75fe8ffa3f424bffffff10c1888621887ff3aabff35c8d42fa2e47ed7c2f700c710b8888dd810c71c4471,0x283520c58f44b4a2d0913242ab1e88fd43f57ffff8fd43f51885d1e8a015d12c890a2e88fd43f57fe3f50fd5fffc402e8f44f5ae8952484d7447eaffc7ea,0x3241c78e818f1ce42d07413b2b0e1430b412d1e7c968382a48f9c907f920de22e690823a28d7a8e68bd1c7e8f47a3d1ff47e3f57c7eaff45812d8b1e8e3d1,0x3898014005490b7e265a9206483c7412d06ef7cb479f9a1645a2482d0625683a0a025a096548656825a0b479f25a0b4478f1ce39c738e71ce39c79209623,0x50fa8f20888c23cbff23c8cca2f490c23c8847198e331c6633f31fcfcfc37aa21250d8a352a23147f14d0741d0741f3a0e825a3412d1e741604c47192341,0x11111c663888c11c662233ff9fc7e23f847911e5ff91e5211e423f118238e22260148868722648811ff52166422222308f2ffc8f211c711133ea4729a911a,0xdcc0abb8e3920d002bdc4446e4ed79f24ed1e37c4ef8e2789c7be31ee773b9dcef7c71b9c257f9a2347fbdf088dc9daf3e49dae472109a3a48d92b9a32477,0x447127cae0dc127c8df22ea8ba24288ea23a68d9a3548c6a4688fea39a844c47111be2600508a225711bdee2378f1ef7c71bfee4ed1fcc9dabdc4446f7c71,0x447111c49f227cae0dc127c89f211c71113428d028e531490895473d2b11111c49f2b837049f23348bda4328f2a11c71113888e1af85948992245f3aeb111,0x7f8ff1fa315ffffff37ebe8b97cda20b08d5a1111c71c71111111c71c447171c2222238e223fb824f913e5fb824f913e588888e2238e38e2238e38e38b8e,0xe38e38ff1fbbdf77bf898a58e28b56259d23458bbdffbbc504a5ac714569162c4ab2466b1779deffd152778c5a2fe91824508e4a]) (by decide +kernel))
  have e9 : 24 = n91d9.length := by decide +kernel
  have f10 := S n91cfg (nx := n91x9) q9 e9 rfl
  have q10 : L n91T 10 n91d10 := (f10 n91d10 (U 2048 46 [0xa14b2c00500105f0be008008140285640a14a2be0500105f0be008a814d2ba560aa01402855c0a0002bc0500105f0be008a994c2b8558a915129e584ad155,0x280500a0140be0500a0020280082f81429c0500a15b]) (by decide +kernel))
  exact lowSearch n91B q10 (by decide +kernel)

def raw : Nat := 18446496383410838202
def wit : Circuit := ⟨[⟨.or,[0,1]⟩,⟨.and,[5,6]⟩,⟨.and,[2,3]⟩,⟨.or,[2,4]⟩,⟨.not,[6]⟩,⟨.and,[4,5]⟩,⟨.not,[8]⟩,⟨.and,[10,9]⟩,⟨.or,[11,13]⟩,⟨.and,[7,3]⟩,⟨.or,[0,15]⟩,⟨.and,[16,12]⟩,⟨.or,[17,14]⟩],18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo,wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit,legal,by decide,witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n91T) (V := 13) (p0 := 4) (p1 := 6) (p2 := 7) (p3 := 15)
    (by decide +kernel) (by decide +kernel) n91B n91L h hlt
end PEqualNP.Outside.V_meta_130519__k13

theorem PEqualNP.Outside.V_meta_130519__k13 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446496383410838202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446496383410838202 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130519__k13.upper, PEqualNP.Outside.V_meta_130519__k13.lower⟩
