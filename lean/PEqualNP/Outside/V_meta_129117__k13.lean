import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129117__k13_aux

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
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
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
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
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
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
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
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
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
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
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
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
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
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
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
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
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
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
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
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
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
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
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
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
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
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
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
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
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
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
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
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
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
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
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
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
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
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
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
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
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
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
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
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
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
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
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
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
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
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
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
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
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
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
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
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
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
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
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
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this

noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩

def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)

def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega

def tbP (w r : Nat) : Bool := tbMask w (Nat.pow 2 r)
theorem tbP_eq (w r : Nat) : tbP w r = w.testBit r := tbMask_pow2 w r
def pairK (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
theorem pairK_ok {T k m p q : Nat} {l : List Nat} (h : pairK T m p q l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [pairK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans tp
  have ts : bit s (W T) = false := (bit_W s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [bit_W, bit_W]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [bit_W] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def chainK (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
theorem chainK_ok {T k m c : Nat} {l : List Nat} (h : chainK T m c l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [chainK, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)

def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
def twoKids (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || mem1 z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def notKids (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif mem1 z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def kidsOf (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then twoKids s k m a b (delN b (delN a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => notKids s k m a (delN a s)) else [])
abbrev EntM := List Nat × Nat × Nat
def hintOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => cutState k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then pairK T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => chainK T m c kid
  | none => false
def autoK (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then pairK T m (c / 64) (c % 64) kid else chainK T m (c - 4096) kid)
def checkKids (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || autoK T CP kid m then checkKids T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif hintOKM T cuts D CH kid k m h then checkKids T cuts D CH CP ks hs' else none
def stOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) (e : EntM) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(mem1 T e.1) then checkKids T cuts D CH CP (kidsOf e.1 e.2.1 e.2.2) hs else none
def loopM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List EntM → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match stOKM T cuts D CH CP e hs with
    | none => false
    | some hs' => loopM T cuts D CH CP es hs'

def decSt (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else get16D WS (c % B - 1) :: decSt WS B f (c / B)
def decD (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List EntM :=
  cs.map (fun c => (decSt WS B 16 (c / 4), t - c % 4, c % 4))
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem checkKids_ok {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    checkKids T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || autoK T CP x.1 x.2.2) = true ∨
      ∃ h, hintOKM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold checkKids at hc
    cases he : (Nat.blt (k + 1) kid.length || autoK T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : hintOKM T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact checkKids_ok ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact checkKids_ok ks hs r hc x hx
theorem kid_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || autoK T CP kid m) = true ∨ ∃ h, hintOKM T cuts D CH kid k m h = true) :
    ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact chainK_ok hc n run
      · rw [hb] at hc; exact pairK_ok hc n run
  unfold hintOKM at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact chainK_ok h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact pairK_ok h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (nth_mem hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [mem1, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact stateCut (hcuts c (nth_mem hn)) hraw nd h n m run

theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)

theorem state_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {e : EntM} {hs r : List Nat} (h : stOKM T cuts D CH CP e hs = some r) : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKM at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have allk := checkKids_ok _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ kidsOf s k m, (x.1.map W).Nodup → ∀ n, ¬LiveM (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => kid_dead hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, bin_comm2 hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN y (delN x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := delN_map (s64 x hx) s s64'
        have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ kidsOf s k m := by
        unfold kidsOf
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold twoKids
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, map_kept, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]
        congr 1
        exact kept_insert_erase (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases mem_kept hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := delN a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
    have kmem : kid ∈ kidsOf s k m := by
      unfold kidsOf
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold notKids
      dsimp only; rw [not_mem1 hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, map_kept, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact kept_ins (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases mem_kept hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
theorem loopM_ok {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D) :
    ∀ (D' : List EntM) (hs : List Nat), loopM T cuts D CH CP D' hs = true → LevelM T D'
  | [], _, _ => LevelM_nil T
  | e :: es, hs, h => by
    unfold loopM at h
    cases hst : stOKM T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state_dead hT hraw hcuts hD hst
      · exact loopM_ok hT hraw hcuts hD es hs' h x hx

theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply LiveM.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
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
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xcccccccccccccccc
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xf0f0f0f0f0f0f0f0
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xff00ff00ff00ff00
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0xffccffccffccffcc
def w7 : Nat := 0x555500005555
def w8 : Nat := 0xffffaaaaffffaaaa
def w9 : Nat := 0xffffccccffffcccc
def w10 : Nat := 0xfcfcfcfcfcfcfcfc
def w11 : Nat := 0xf0c0f0c0f0c0f0c0
def w12 : Nat := 0xffffffffcccccccc
def w13 : Nat := 0x333033303330333
def w14 : Nat := 0xfcccfcccfcccfccc
def w15 : Nat := 0xffccffcc00000000
def w16 : Nat := 0xffffffffffff0000
def w17 : Nat := 0xccccddddccccdddd
def w18 : Nat := 0xc0c0c0c0c0c0c0c0
def w19 : Nat := 0xffffff00ffffff00
def w20 : Nat := 0xfffffffff0f0f0f0
def w21 : Nat := 0xf000f000f000f000
def w22 : Nat := 0xffaaffaaffaaffaa
def w23 : Nat := 0xfffff0f0fffff0f0
def w24 : Nat := 0xcccc8888cccc8888
def w25 : Nat := 0xeeeeeeeeeeeeeeee
def w26 : Nat := 0xf0f0f0f000000000
def w27 : Nat := 0x303030303030303
def w28 : Nat := 0xffffffccffffffcc
def w29 : Nat := 0x3030303030303030
def w30 : Nat := 0xff00ff55ff00ff55
def w31 : Nat := 0xfff0fff0fff0fff0
def w32 : Nat := 0x8888888888888888
def w33 : Nat := 0xcc00cc00cc00cc00
def w34 : Nat := 0xcccccccc00000000
def w35 : Nat := 0xf0f0f5f5f0f0f5f5
def w36 : Nat := 0xaaaaaaaa00000000
def w37 : Nat := 0xfcfcfcfccccccccc
def w38 : Nat := 0xfffff0f0ffff0000
def w39 : Nat := 0xfffff0c0fffff0c0
def w40 : Nat := 0xffffffff03330333
def w41 : Nat := 0xff00ff0000000000
def w42 : Nat := 0xfffff000fffff000
def w43 : Nat := 0xfcccfccc00000000
def w44 : Nat := 0x33300000333
def w45 : Nat := 0xf0f0f5f500000000
def w46 : Nat := 0xaa00aa00aa00aa00
def w47 : Nat := 0xcccccccccccc0000
def w48 : Nat := 0xfcfcfcfc00000000
def w49 : Nat := 0xffccffcccccccccc
def w50 : Nat := 0xffffc0c0ffffc0c0
def w51 : Nat := 0xf0f0a0a0f0f0a0a0
def w52 : Nat := 0xfffffcccfffffccc
def w53 : Nat := 0xc0c0d5d5c0c0d5d5
def w54 : Nat := 0x8a8a8a8a8a8a8a8a
def w55 : Nat := 0xa0a0a0a0a0a0a0a0
def w56 : Nat := 0xccccc0c0ccccc0c0
def w57 : Nat := 0xa0a0a0a0a0a0a0a
def w58 : Nat := 0x3300330033003300
def w59 : Nat := 0xfcfc0000fcfc
def w60 : Nat := 0xfc00fc00fc00fc00
def w61 : Nat := 0xffffffffff00ff00
def w62 : Nat := 0xecececececececec
def w63 : Nat := 0xffff8888ffff8888
def w64 : Nat := 0xffeeffeeffeeffee
def w65 : Nat := 0xfffffffff0c0f0c0
def w66 : Nat := 0xf3f3f3f3f3f3f3f3
def w67 : Nat := 0xf0c0f5d5f0c0f5d5
def w68 : Nat := 0xfafafafafafafafa
def w69 : Nat := 0xf0f0f0f0f000f000
def w70 : Nat := 0xff88ff88ff88ff88
def w71 : Nat := 0xffccffccff00ff00
def w72 : Nat := 0xffffaaaaffff0000
def w73 : Nat := 0xffffffffffffcccc
def w74 : Nat := 0xf000f555f000f555
def w75 : Nat := 0xf0f00000f0f0
def w76 : Nat := 0x505050505050505
def w77 : Nat := 0xeeeeeeeecccccccc
def w78 : Nat := 0xfffffffff000f000
def w79 : Nat := 0xffffffffffccffcc
def w80 : Nat := 0xffccf0c0ffccf0c0
def w81 : Nat := 0xffff0333ffff0333
def w82 : Nat := 0xcc00cc00cc00cc
def w83 : Nat := 0xc0c0c0c0c0c0c0c
def w84 : Nat := 0xffc0ffc0ffc0ffc0
def w85 : Nat := 0xffffcc00ffffcc00
def w86 : Nat := 0xffffccccffff0000
def w87 : Nat := 0xffccff88ffccff88
def w88 : Nat := 0xffccffccffccff00
def w89 : Nat := 0xffffffccffff0000
def w90 : Nat := 0xfffffaaafffffaaa
def w91 : Nat := 0x55500000555
def w92 : Nat := 0xaaaa0000aaaa0000
def w93 : Nat := 0xff00cc00ff00cc00
def w94 : Nat := 0xccccc0c0cccc0000
def w95 : Nat := 0xf0f0f0c0f0f0f0c0
def w96 : Nat := 0xffccffccffcc0000
def w97 : Nat := 0xf0f0f5f500005555
def w98 : Nat := 0xf000f000f000f0
def w99 : Nat := 0x2aa02aa02aa02aa
def w100 : Nat := 0xeecceecceecceecc
def w101 : Nat := 0xffccffcc
def w102 : Nat := 0xcccccccc
def w103 : Nat := 0xffffffffaaaaaaaa
def w104 : Nat := 0xccc0ccc0ccc0ccc0
def w105 : Nat := 0xccccccccc0c0c0c0
def w106 : Nat := 0xcccccccccc00cc00
def w107 : Nat := 0xf0a0f0a0f0a0f0a0
def w108 : Nat := 0xffffeeeeffffeeee
def w109 : Nat := 0xfffffcfcfffffcfc
def w110 : Nat := 0xffffffffc0c0c0c0
def w111 : Nat := 0xffffffffcc00cc00
def w112 : Nat := 0xfaaafaaafaaafaaa
def w113 : Nat := 0xff00aa00ff00aa00
def w114 : Nat := 0xffffaaaa00000000
def w115 : Nat := 0xffffffff00005555
def w116 : Nat := 0x555055505550555
def w117 : Nat := 0xffffffcc00000000
def w118 : Nat := 0xfaeafaeafaeafaea
def w119 : Nat := 0xfcfca8a8fcfca8a8
def w120 : Nat := 0xfcfcececfcfcecec
def w121 : Nat := 0xffffaaaaf0f0a0a0
def w122 : Nat := 0xfffffffff0f0a0a0
def w123 : Nat := 0x515051505150515
def w124 : Nat := 0x5555000055550000
def w125 : Nat := 0xff00f000ff00f000
def w126 : Nat := 0xaaa0aaa0aaa0aaa
def w127 : Nat := 0xfcfc0000fcfc0000
def w128 : Nat := 0xaaaa0000aaaa
def w129 : Nat := 0xff000000ff00
def w130 : Nat := 0x2222222222222222
def w131 : Nat := 0xfc00fc00fc00fc
def w132 : Nat := 0xaa88aa88aa88aa88
def w133 : Nat := 0xff000000ff0000
def w134 : Nat := 0xf0f00000f0f0000
def w135 : Nat := 0xaaaa8888aaaa8888
def w136 : Nat := 0xcccccc00cccccc00
def w137 : Nat := 0xf0f0c0c0f0f0c0c0
def w138 : Nat := 0xffffa0a0ffffa0a0
def w139 : Nat := 0xffffff00ffff0000
def w140 : Nat := 0xfffcfffcfffcfffc
def w141 : Nat := 0xeaeaeaeaeaeaeaea
def w142 : Nat := 0x30300000303
def w143 : Nat := 0x111100001111
def w144 : Nat := 0xffccffc0ffccffc0
def w145 : Nat := 0xfcfcfc00fcfcfc00
def w146 : Nat := 0xffffaaaacccc8888
def w147 : Nat := 0xffffeaeaffffeaea
def w148 : Nat := 0xffffececffffecec
def w149 : Nat := 0xfffcfffcf0f0f0f0
def w150 : Nat := 0xffccffccf0c0f0c0
def w151 : Nat := 0x131300001313
def w152 : Nat := 0x151500001515
def w153 : Nat := 0xffffffffccccdddd
def w154 : Nat := 0xfccca888fccca888
def w155 : Nat := 0xfcccf888fcccf888
def w156 : Nat := 0xf3f3f7f703330333
def w157 : Nat := 0xf000f000f000f00
def w158 : Nat := 0xfc30fc30fc30fc30
def w159 : Nat := 0xff003000ff003000
def w160 : Nat := 0xcccceeeecccceeee
def w161 : Nat := 0xffff3030ffff3030
def w162 : Nat := 0xaaaa0a0aaaaa0a0a
def w163 : Nat := 0xccccffccccccffcc
def w164 : Nat := 0xaaaa0202aaaa0202
def w165 : Nat := 0xcccc0000cccc0000
def w166 : Nat := 0xff000000ff000000
def w167 : Nat := 0x22aa22aa22aa22aa
def w168 : Nat := 0xaa00aa00aa00aa
def w169 : Nat := 0xf0c0f0c0f0c0f0c
def w170 : Nat := 0xc8c8c8c8c8c8c8c8
def w171 : Nat := 0xcc88cc88cc88cc88
def w172 : Nat := 0xffa0ffa0ffa0ffa0
def w173 : Nat := 0xffaaffaaff00ff00
def w174 : Nat := 0xfff0fff0ff00ff00
def w175 : Nat := 0xffffcccc00000000
def w176 : Nat := 0xcccc8888cccc0000
def w177 : Nat := 0xf080f080f080f080
def w178 : Nat := 0xf0c0f0c0f000f000
def w179 : Nat := 0xf0e0f0e0f0e0f0e0
def w180 : Nat := 0xf0f0f0f0f0c0f0c0
def w181 : Nat := 0xfeeefeeefeeefeee
def w182 : Nat := 0xffffeeeecccccccc
def w183 : Nat := 0xffffffffcccc8888
def w184 : Nat := 0xc0c0c4c4c0c0c4c4
def w185 : Nat := 0x303131303031313
def w186 : Nat := 0x303575703035757
def w187 : Nat := 0xfffffccc00000000
def w188 : Nat := 0xfcccf0c0fcccf0c0
def w189 : Nat := 0xfffffaeafffffaea
def w190 : Nat := 0xffffffff00000333
def w191 : Nat := 0xf0f0f3f3f0f0f3f3
def w192 : Nat := 0x51500000515
def w193 : Nat := 0xfcccfdddfcccfddd
def w194 : Nat := 0x333077703330777
def w195 : Nat := 0x333577703335777
def w196 : Nat := 0xf0c0f5d500000000

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_2 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 777445748555516618
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (255,3,[1,0,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := by
  intro p hp
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s3_s_0
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,64,128,512,2048]
def s3_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 1 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 4485090715960753726
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s4_s_0
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16,32]
def s4_QM : List Nat := [1,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 862452488622050296
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s5_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_3 : SliceProp true s5_R s5_T (4369,3,[2,3],false) := mkSlice (w := 0) s5_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(21845,4,[2,1,3],false),(43690,4,[1,2,3],false),(3855,3,[0,3,1],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s5_s_0
  · exact s5_s_1
  · exact s5_s_2
  · exact s5_s_3
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,8,9,11],[0,1,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,256,512,2048]
def s5_QM : List Nat := [1,2,4,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 5 5 255 8 8 256 72340172838076673 18446744073709551615 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[3,2,1,0,4,7,6,5]]
set_option maxRecDepth 16384 in
def s5_d_4 : List (List Nat) := [[w157,w5,w0,w2,w4],[w5,w0,w2,w4,w31],[w5,w2,w10,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_4 : LevelN true s5_T 4 s5_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 6 [17169]) s5_cfg (LevelN_nil true s5_T 3) rfl rfl (by decide +kernel)
def s5_x_4 := toC16 s5_d_4
set_option maxRecDepth 16384 in
theorem s5_n_4 : 3 = s5_d_4.length := rfl
set_option maxRecDepth 16384 in
def s5_d_5 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 3) (nx := s5_x_4) (decHints s5_P 13 [0x71614e055e0225e0]) s5_cfg s5_l_4 s5_n_4 rfl (by decide +kernel)
def s5_x_5 := toC16 s5_d_5
set_option maxRecDepth 16384 in
theorem s5_n_5 : 1 = s5_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 2909075839538634
def s6_R : List Nat := [0,1,2,3,4]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s6_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (65535,6,[1,2,3,0],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_3 : SliceProp true s6_R s6_T (13107,4,[3,2,0],false) := mkSlice (w := 0) s6_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_4 : SliceProp true s6_R s6_T (202116108,4,[0,4,3],false) := mkSlice (w := 2) s6_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(50529027,4,[0,4,3],false),(16711935,4,[0,1,2,4],false),(65535,6,[1,2,3,0],false),(13107,4,[3,2,0],false),(202116108,4,[0,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s6_s_0
  · exact s6_s_1
  · exact s6_s_2
  · exact s6_s_3
  · exact s6_s_4
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,2,3)]),(2,[(3,2,3)]),(3,[]),(4,[]),(2,[(1,1,2)])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,3,6,7,8,10,12,14,17,19],[0,2,4,5,9,11,13,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,8,64,128,256,1024,4096,16384,131072,524288]
def s6_QM : List Nat := [1,4,16,32,512,2048,8192,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 7 7 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[0,4,2,5,1,3,6]]
set_option maxRecDepth 16384 in
def s6_d_6 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_6 : LevelN true s6_T 6 s6_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 19 [0x5e12e36e145245e0,0x1e24e0600]) s6_cfg (LevelN_nil true s6_T 5) rfl rfl (by decide +kernel)
def s6_x_6 := toC16 s6_d_6
set_option maxRecDepth 16384 in
theorem s6_n_6 : 1 = s6_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T : Nat := 16918030148870662856
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s7_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_2 : List (List Nat) := [[w5,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
set_option maxRecDepth 16384 in
theorem s8_n_2 : 1 = s8_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 166072770328658510
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (255,3,[1,0,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,64,512]
def s9_QM : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w82,w5,w0,w2],[w57,w5,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 4 [12816]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 17213583384201326306
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (255,3,[2,0,1],false) := mkSlice (w := 0) s10_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(255,3,[2,0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s10_s_0
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,4,8,16,256,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s10_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 9849522676848167088
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s11_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s11_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s11_s_0
  · exact s11_s_1
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [16,32,128,2048,32768]
def s11_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[3,0,1,2]]
set_option maxRecDepth 16384 in
def s11_d_3 : List (List Nat) := [[w98,w5,w0,w4],[w32,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
theorem s11_n_3 : 2 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
def s11_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 2) (nx := s11_x_3) (decHints s11_P 4 [12816]) s11_cfg s11_l_3 s11_n_3 rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
set_option maxRecDepth 16384 in
theorem s11_n_4 : 1 = s11_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 16918040010115576768
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (251662080,3,[1,4,0],true) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (4278255360,5,[1,4,2,0],true) := mkSlice (w := 8) s12_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (1426085120,3,[4,1,2],true) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_4 : SliceProp true s12_R s12_T (2863311530,4,[3,1,2,4],false) := mkSlice (w := 1) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_5 : SliceProp true s12_R s12_T (252645135,5,[0,4,3,1],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_6 : SliceProp true s12_R s12_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_7 : SliceProp true s12_R s12_T (168430090,3,[4,3,1],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(4294901760,4,[0,1,2,3],false),(251662080,3,[1,4,0],true),(4278255360,5,[1,4,2,0],true),(1426085120,3,[4,1,2],true),(2863311530,4,[3,1,2,4],false),(252645135,5,[0,4,3,1],false),(21845,3,[2,3,1],false),(168430090,3,[4,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
  · exact s12_s_3
  · exact s12_s_4
  · exact s12_s_5
  · exact s12_s_6
  · exact s12_s_7
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(2,0,2)]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1)]),(6,[]),(7,[]),(2,[(2,1,3)]),(5,[]),(5,[(2,2,3)])]
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[6,7,8,9,12,13,14,15,19,22,23,25,27,29,30,31],[0,1,2,3,4,5,10,11,16,17,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [64,128,256,512,4096,8192,16384,32768,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s12_QM : List Nat := [1,2,4,8,16,32,1024,2048,65536,131072,262144,1048576,2097152,16777216,67108864,268435456]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 12 12 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[7,10,4,3,1,8,0,14,13,12,15,2,11,16,17,18],[9,6,5]]
set_option maxRecDepth 16384 in
def s12_d_4 : List (List Nat) := [[w83,w58,w5,w0,w1],[w83,w124,w0,w4,w1],[w83,w92,w0,w4,w1],[w58,w124,w0,w2,w1],[w58,w92,w0,w2,w1],[w83,w5,w0,0xf300f300f300f300,w1],[w58,w5,w0,0xf3f0f3f0f3f0f3f0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [4]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
theorem s12_n_4 : 7 = s12_d_4.length := rfl
set_option maxRecDepth 16384 in
def s12_d_5 : List (List Nat) := [[w83,w5,w0,w4,w1],[w58,w5,w0,w2,w1],[w124,w0,w2,w4,w1],[w92,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 7) (nx := s12_x_4) (decHints s12_P 35 [0xb4b4490b873b0b44,0xa5b851e091ba2b1,0x20062b276b2e066]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
theorem s12_n_5 : 4 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
def s12_d_6 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 4) (nx := s12_x_5) (decHints s12_P 26 [0x170e0a2e22e527b2,0x35e1066082e3491e,30]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
def s12_x_6 := toC16 s12_d_6
set_option maxRecDepth 16384 in
theorem s12_n_6 : 1 = s12_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 646839366466537722
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16,32,64,128,2048]
def s13_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s13_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 3093457196460944110
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s14_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 215613122155512574
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s15_s_0
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,64,128,512]
def s15_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 10002084442133138126
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,6,7,9,11,15],[0,4,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,64,128,512,2048,32768]
def s16_QM : List Nat := [1,16,32,256,1024,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 183238895621308110
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (4042322160,4,[1,0,3,4],false) := mkSlice (w := 4) s17_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (252645135,4,[0,1,3,4],false) := mkSlice (w := 0) s17_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_2 : SliceProp true s17_R s17_T (858993459,4,[0,3,2,4],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_3 : SliceProp true s17_R s17_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_4 : SliceProp true s17_R s17_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s17_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_5 : SliceProp true s17_R s17_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s17_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_6 : SliceProp true s17_R s17_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_7 : SliceProp true s17_R s17_T (16711935,4,[0,1,2,4],false) := mkSlice (w := 0) s17_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_8 : SliceProp true s17_R s17_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_9 : SliceProp true s17_R s17_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s17_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_10 : SliceProp true s17_R s17_T (251662080,3,[0,1,4],false) := mkSlice (w := 8) s17_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(4042322160,4,[1,0,3,4],false),(252645135,4,[0,1,3,4],false),(858993459,4,[0,3,2,4],false),(2863267840,3,[3,2,1],true),(2863311530,5,[4,3,2,1],true),(13107,3,[3,0,2],false),(4278255360,4,[0,1,2,4],false),(16711935,4,[0,1,2,4],false),(855651072,3,[0,2,4],false),(2694881440,3,[1,3,4],false),(251662080,3,[0,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
  · exact s17_s_2
  · exact s17_s_3
  · exact s17_s_4
  · exact s17_s_5
  · exact s17_s_6
  · exact s17_s_7
  · exact s17_s_8
  · exact s17_s_9
  · exact s17_s_10
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(1,1,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(4,[(2,2,3)]),(4,[(0,0,1)])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,6,7,9,10,11,12,13,14,15,17,19,23,25],[0,4,5,8,16,18,20,21,22,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,64,128,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,33554432]
def s17_QM : List Nat := [1,16,32,256,65536,262144,1048576,2097152,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 14 14 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[5,11,9,3,0,10,1,8,4,2,7,12,14,15,18,19],[17,16,20,25,28,29,22,27,24,30,23,31,32,21,26,34],[38,37,36,35,33,41,40,39,13,6,47,44,43,42,46,45],[73,71,90,79,88,83,70,74,75,87,85,68,91,78,67,66],[76,64,65,58,55,56,57,63,89,72,92,62,77,54,52,53],[95,60,51,97,59,48,49,81,98,50,80,82,69,86,61,84],[93,94,96]]
set_option maxRecDepth 16384 in
def s17_d_3 : List (List Nat) := [[w59,w54,w0,w4],[w59,w5,w158,w4],[w99,w14,w10,w1],[w99,w10,w6,w1],[w54,w0,w60,w1],[w54,w0,w159,w1],[w54,w0,w125,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 0 []) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
theorem s17_n_3 : 7 = s17_d_3.length := rfl
set_option maxRecDepth 16384 in
def s17_d_4 : List (List Nat) := [[w5,w14,w10,w4,w1],[w59,w29,w5,w0,w4],[w82,w5,w60,w10,w1],[w29,w5,w0,w60,w1],[w54,w0,w10,w4,w1],[w46,w5,w10,w6,w1],[w59,w82,w5,w10,w4],[w59,w5,w10,w4,w6],[w57,w5,w14,w4,w1],[w126,w0,w10,w4,w1],[w29,w5,w0,w125,w1],[w29,w5,w160,w4,w1],[w54,w0,w4,w1,w161],[w54,w0,w4,w1,w23],[w162,w0,w10,w4,w1],[w5,w163,w10,w4,w1],[w5,w100,w10,w4,w1],[w5,w60,w10,w6,w1],[w5,w127,w10,w4,w6],[0xfccc0000fccc,w5,w2,w14,w4],[w59,w164,w0,w10,w4],[w99,w0,w60,w10,w1],[w99,w0,w10,w4,w1],[w29,w5,w0,w159,w1],[w164,w0,w10,w4,w1],[w5,w2,0xfccc0000fccc0000,w14,w4],[w5,w60,w14,w10,w1],[w5,w158,w10,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 7) (nx := s17_x_3) (decHints s17_P 18 [0x4b7b12b1b3b3b1b1,0x2b116b4b5b6b5b7b]) s17_cfg s17_l_3 s17_n_3 rfl (by decide +kernel)
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
theorem s17_n_4 : 28 = s17_d_4.length := rfl
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := [[w29,w5,w0,w10,w4,w1],[w29,w5,w10,w4,w1],[w128,w29,w5,w0,w4,w1],[w128,w5,w0,w10,w4,w1],[w75,w5,w165,w0,w2,w4],[w75,w5,w0,w10,w4,w1],[w129,w29,w5,w0,w4,w1],[w129,w5,w0,w10,w4,w1],[w82,w5,w10,w4,w1],[w98,w46,w5,w0,w2,w1],[w98,w5,w0,w2,w166,w1],[w57,w29,w5,w0,w4,w1],[w57,w32,w0,w2,w4,w1],[w57,w92,w0,w2,w4,w1],[w57,w5,w0,w21,w4,w1],[w130,w29,w5,w0,w4,w1],[w130,w5,w0,w10,w4,w1],[w29,w46,w5,w0,w4,w1],[w29,w5,w0,w4,w1],[w29,w5,w0,w4,w1,w23],[w46,w5,w0,w2,w6,w1],[w46,w5,w0,w10,w4,w1],[w5,w0,w21,w10,w4,w1],[w5,w0,w10,w4,w1],[w5,w10,w4,w6,w1],[w59,w5,w0,w2,w4],[w59,w5,w0,w10,w4],[w59,w5,w0,w10,w4,w1],[0xffcc0000ffcc,w5,w0,w2,w4],[0xaaaaaa00aaaaaa,w5,w0,w2,w4,w1],[w131,w5,w0,w2,w1],[w131,w5,w0,w10,w1],[0xff00f000ff00f0,w5,w0,w2,w1],[0xa0aaaaa0a0aaaaa,w5,w0,w2,w4,w1],[w126,w5,w0,w2,w4,w1],[w126,w0,w2,w4,w1],[0xccc0ccc0ccc0ccc,w5,w2,w4,w1],[0x2222aaaa2222aaaa,w5,w0,w2,w4,w1],[w167,w5,w0,w2,w4,w1],[w167,w0,w2,w4,w1],[0x2a2a2a2a2a2a2a2a,w5,w0,w2,w4,w1],[w29,w54,w5,w0,w4,w1],[w29,w54,w0,w4,w1],[w29,w5,w0,w4,w1,w161],[w29,0xbabababababababa,w0,w4,w1],[0x3030f0f03030f0f0,w5,w0,w4,w1],[0x30f030f030f030f0,w5,w0,w4,w1],[0x3333303033333030,w5,w0,w2,w4,w1],[0x7070707070707070,w5,w0,w4,w1],[0x8888aaaa8888aaaa,w5,w0,w2,w4,w1],[w54,w5,w0,w2,w4,w1],[w54,w0,w2,w4,w1],[0xaa00aaaaaa00aaaa,w5,w0,w2,w4,w1],[0xaa0aaa0aaa0aaa0a,w5,w0,w2,w4,w1],[0xaa22aa22aa22aa22,w5,w0,w2,w4,w1],[w132,w5,w0,w2,w4,w1],[w162,w0,w2,w4,w1],[0xaaaa2222aaaa2222,w0,w2,w4,w1],[w5,0xcc00ff00cc00ff00,w0,w2,w1],[w5,w0,w160,w2,w4,w1],[w5,w0,0xccccfcfcccccfcfc,w2,w4,w1],[w5,w0,w163,w2,w4,w1],[w5,w0,0xcececececececece,w2,w4,w1],[w5,w0,w100,w2,w4,w1],[w5,w0,0xf030f030f030f030,w4,w1],[w5,w0,0xf0f03030f0f03030,w4,w1],[w5,w0,w2,w60,w1],[w5,w0,w2,w14,w4,w1],[w5,w0,w2,w127,w4],[w5,w0,w2,0xff003300ff003300,w1],[w5,w0,w2,w125,w1],[w5,w0,w2,w4,0xff550000ff550000],[w5,w0,w2,w4,0xffcc0000ffcc0000],[w5,w0,w2,w4,0xffff00aaffff00aa],[w5,w0,w2,0xff00ffccff00ffcc,w1],[w5,w0,w2,0xff33ff00ff33ff00,w1],[w5,w0,0xf0f0fcfcf0f0fcfc,w4,w1],[w5,w0,0xf0fcf0fcf0fcf0fc,w4,w1],[w5,w0,0xf8f8f8f8f8f8f8f8,w4,w1],[w5,w0,w60,w10,w4,w1],[w5,w0,w60,w10,w1],[w5,w0,0xfcf0fcf0fcf0fcf0,w4,w1],[w5,w0,w127,w10,w4],[w5,w0,0xfcfcf0f0fcfcf0f0,w4,w1],[w5,w2,w14,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 28) (nx := s17_x_4) (decHints s17_P 259 [0x40e20e62b015b3b5,0xc0e0ab09b5408b1e,0x18668007b016b11a,0xeb34b1dbcb40e6bb,0xecec66221bfb54b9,0x2c1c61b10c14b1e4,0x4c52b43e3111e0,0x305c5447b2c42b55,0x22441144e201e21e,0xb60e0b02273e06fb,0x550b616c3c63c113,0xb996642e0660b0b,0xe019b6cb0e13b60e,0xb64610ab417018b3,0x5b470e5000e6066e,0xe53e03044111b1e7,0x30e11e01100db0,0x54499440042e03e2,0xc558c526b0c01b7c,0x441e2442245b6bb,0xbb61e4000e4001c4,0x179ccc170e11b17]) s17_cfg s17_l_4 s17_n_4 rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
theorem s17_n_5 : 85 = s17_d_5.length := rfl
set_option maxRecDepth 16384 in
def s17_d_6 : List (List Nat) := [[w128,w5,w0,w2,w4,w1],[0xcccc0000cccc,w5,w0,w2,w4,w1],[w75,w5,w0,w2,w4,w1],[w129,w5,w0,w2,w4,w1],[w168,w5,w0,w2,w4,w1],[w82,w5,w0,w2,w4,w1],[w98,w5,w0,w2,w4,w1],[w133,w5,w0,w2,w4,w1],[w57,w5,w0,w2,w4,w1],[w83,w5,w0,w2,w4,w1],[w157,w5,w0,w2,w4,w1],[w134,w5,w0,w2,w4,w1],[w130,w5,w0,w2,w4,w1],[w29,w5,w0,w2,w4,w1],[w29,w5,w0,w4,w1],[w58,w5,w0,w2,w4,w1],[0x3333000033330000,w5,w0,w2,w4,w1],[w32,w5,w0,w2,w4,w1],[w55,w5,w0,w2,w4,w1],[w46,w5,w0,w2,w4,w1],[w92,w5,w0,w2,w4,w1],[w5,w18,w0,w2,w4,w1],[w5,w33,w0,w2,w4,w1],[w5,w165,w0,w2,w4,w1],[w5,w0,w21,w2,w4,w1],[w5,w0,0xf0f00000f0f00000,w2,w4,w1],[w5,w0,w2,w10,w4,w1],[w5,w0,w2,w166,w4,w1],[w5,w0,w2,w4,w6,w1],[w5,w0,w2,w4,w31,w1],[w5,w0,w2,w4,w1,w9],[w5,w0,w2,w4,w1,w23],[w5,w0,w2,w4,w1,w19],[w5,w0,w10,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_6 : LevelN true s17_T 6 s17_d_6 := levelStep_fast (nl := 85) (nx := s17_x_5) (decHints s17_P 714 [0x37aa36446035d0e3,0x6d33880e36b5b3e,0x29d0e28d6007d41e,0xe32234e01e3ad0e,0x2e10e01cd0bd3388,0x2e3010e33b14b0e3,0x2c2e30e7144103dd,0x12e27700e722007b,0x81e122fd0aaed34e,0xe000f33030e11e28,0xe00e120f0e110f41,0xf33100e13e2bb11,0x14e2fb0331e12e23,0x3e12e040f3301db1,0x49450f0e502e12e0,0xb13e53c03347aa0e,0x4002e53449b8b55c,0x412e50e13e02e26c,0x2e52e144113302e1,0x399013e0711441e0,0xe8003307aa764463,0x60e86633abeb0021,0xb60334e14470f60f,0x9c3e102b41b668b0,0xba0f90f680f0b606,0xb006b0f2e16c2b1,0x6b0b00b110c0ab,0xe233707b11e01e2,0xe04e2703300e2446,0xf1006440e0c0f330,0x90e895e0e0f700d0,0x7aa901f699f0f49,0x56441e03c899881e,0x30e13e5332e10e56,0xe764469711f0e23,0xb774c0c8c7788033,0x1e3aa06442e01e3f,0xe021f86001e3cb80,0x300e61e02e11c61,0x51f42e041f031f8,0x221e73e00e261f60,0x60081f42e071f300,0x636223b5e02e291f,0xf1179b66b1f6a1f8,0x767c6e1f60d1f6c1,0xfc30171e10333e1,0x4405e50e0443e17e,0x4227c441e12b61b,0x440da44f1f7444b4,0xdc1d304cc34402f0,0xaa0e7db77148e00e,0x5c1231112f14c0e0,0x31122f01003e15e2,0x3305e12e22e502d,0x50e03300336e03e3,0xe3132f4409c4e,0x3e3113d414442f47,0xb5033000e32e15e2,0x1b05b505228c2e5e,0xe022bb05c222b1c,0x472f044d2262f52f,0x2c200bcac]) s17_cfg s17_l_5 s17_n_5 rfl (by decide +kernel)
def s17_x_6 := toC16 s17_d_6
set_option maxRecDepth 16384 in
theorem s17_n_6 : 34 = s17_d_6.length := rfl
set_option maxRecDepth 16384 in
def s17_d_7 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_7 : LevelN true s17_T 7 s17_d_7 := levelStep_fast (nl := 34) (nx := s17_x_6) (decHints s17_P 42 [0xb89c8bb81c83c80c,0xfbfcbc8c81b84c83,0xd6cab4b2d7c9bcb,0x4dccdb7b1d5ceb2b,0x2c5b3dac8b6b]) s17_cfg s17_l_6 s17_n_6 rfl (by decide +kernel)
def s17_x_7 := toC16 s17_d_7
set_option maxRecDepth 16384 in
theorem s17_n_7 : 1 = s17_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 8 := lowSearch s17_B s17_l_7 (by decide +kernel)

def s18_T : Nat := 863015447165537274
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s18_s_0
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,4,5,6,7,8,9,11],[0,2,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,16,32,64,128,256,512,2048]
def s18_QM : List Nat := [1,4,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 127 9 7 128 72624976668147841 9223372036854775807 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s18_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 274160810678158286
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s19_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s19_s_0
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,64,128,256,512]
def s19_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s19_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1504]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 163820936154710598
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (255,4,[1,2,0],false) := mkSlice (w := 0) s20_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(255,4,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s20_s_0
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,64,512]
def s20_QM : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s20_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 255020220199601034
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (43690,3,[3,2,1],true) := mkSlice (w := 1) s21_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s21_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s21_s_0
  · exact s21_s_1
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,128,256,512]
def s21_QM : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w168,w0,w2,w4],[w5,w0,w10,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 0 []) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
theorem s21_n_3 : 2 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
def s21_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 2) (nx := s21_x_3) (decHints s21_P 4 [12816]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
set_option maxRecDepth 16384 in
theorem s21_n_4 : 1 = s21_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 4416437562093754
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (1431655765,5,[2,4,1,3],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (2290649224,3,[4,3,2],true) := mkSlice (w := 3) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (572662306,3,[4,3,2],true) := mkSlice (w := 1) s22_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (65535,4,[0,2,3,1],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (3435973836,5,[0,2,3,4],false) := mkSlice (w := 2) s22_B s21_B s21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(16711935,5,[0,1,4,2],false),(858993459,5,[0,2,3,4],false),(1431655765,5,[2,4,1,3],false),(2290649224,3,[4,3,2],true),(572662306,3,[4,3,2],true),(65535,4,[0,2,3,1],false),(3435973836,5,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s22_s_0
  · exact s22_s_1
  · exact s22_s_2
  · exact s22_s_3
  · exact s22_s_4
  · exact s22_s_5
  · exact s22_s_6
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(1,[(1,0,3)]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[(1,0,3)]),(1,[(1,1,2)]),(6,[(1,1,2)])]
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,4,5,7,12,13,15,16,17,18,19],[0,2,6,8,9,10,11,14,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,16,32,128,4096,8192,32768,65536,131072,262144,524288]
def s22_QM : List Nat := [1,4,64,256,512,1024,2048,16384,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 12 12 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[3,1,2,8,12,5,7,13,14,9,15,10,11,6,16,4],[0]]
set_option maxRecDepth 16384 in
def s22_d_3 : List (List Nat) := [[w75,w0,w31,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := [[w75,w5,w0,w31,w1],[w75,w0,w2,w4,w8],[w5,w0,w31,w1,w23],[w0,w2,w31,w1,w8],[w5,w0,w2,0xff00fff0ff00fff0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 1) (nx := s22_x_3) (decHints s22_P 2 [228]) s22_cfg s22_l_3 s22_n_3 rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
theorem s22_n_4 : 5 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
def s22_d_5 : List (List Nat) := [[w75,w5,w0,w2,w4,w1],[w5,w0,w2,w4,w1,w23],[w5,w0,w2,w31,w1],[w0,w2,w4,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 5) (nx := s22_x_4) (decHints s22_P 36 [0xb9a998524713b52,0x4b48110b1b1b0b1b,0x55765ba0e2b55]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
set_option maxRecDepth 16384 in
theorem s22_n_5 : 4 = s22_d_5.length := rfl
set_option maxRecDepth 16384 in
def s22_d_6 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 4) (nx := s22_x_5) (decHints s22_P 23 [0x1226e32e20e0ade0,0xe1664760e181]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
set_option maxRecDepth 16384 in
theorem s22_n_6 : 1 = s22_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 170576438676554334
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (255,4,[1,0,2],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s23_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(255,4,[1,0,2],false),(13107,4,[0,3,2],false),(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(0,[])]
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,64,512]
def s23_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[1,3,4,2,0,5,6]]
set_option maxRecDepth 16384 in
def s23_d_3 : List (List Nat) := [[w57,w5,w10,w4],[w131,w5,w2,w10]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
theorem s23_n_3 : 2 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
def s23_d_4 : List (List Nat) := [[w57,w5,w0,w2,w4],[w5,w0,w2,w68,w4],[w5,w2,w10,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decHints s23_P 8 [0x50e400232]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 16384 in
theorem s23_n_4 : 3 = s23_d_4.length := rfl
set_option maxRecDepth 16384 in
def s23_d_5 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decHints s23_P 15 [0x4e06001e132531e0,481]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
theorem s23_n_5 : 1 = s23_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 3997815689589758
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s24_B s23_B s23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(1431655765,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,2,3,4,5,6,7,8,9,12,13,17,18,19],[0,10,11,14,15,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,16,32,64,128,256,512,4096,8192,131072,262144,524288]
def s24_QM : List Nat := [1,1024,2048,16384,32768,65536,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s24_d_6 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [126944]) s24_cfg (LevelN_nil true s24_T 5) rfl rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
set_option maxRecDepth 16384 in
theorem s24_n_6 : 1 = s24_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 7 := lowSearch s24_B s24_l_6 (by decide +kernel)

def s25_T : Nat := 283168147373949934
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s25_s_0
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,32,64,128,256,512]
def s25_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s25_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1504]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 16384 in
theorem s25_n_4 : 1 = s25_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 211109453807616750
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,4,8,32,64,128,512]
def s26_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
set_option maxRecDepth 16384 in
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 13510429518069674
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,16,20),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (858993459,5,[0,2,3,4],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3435973836,5,[0,3,2,4],false) := mkSlice (w := 2) s27_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_3 : SliceProp true s27_R s27_T (16711935,4,[0,4,1,2],false) := mkSlice (w := 0) s27_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_4 : SliceProp true s27_R s27_T (286331153,4,[3,2,4],false) := mkSlice (w := 0) s27_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_5 : SliceProp true s27_R s27_T (4042322160,4,[0,3,1,4],false) := mkSlice (w := 4) s27_B s26_B s26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(858993459,5,[0,2,3,4],false),(3435973836,5,[0,3,2,4],false),(50529027,4,[0,3,4],false),(16711935,4,[0,4,1,2],false),(286331153,4,[3,2,4],false),(4042322160,4,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s27_s_0
  · exact s27_s_1
  · exact s27_s_2
  · exact s27_s_3
  · exact s27_s_4
  · exact s27_s_5
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,2)]),(0,[(1,1,2)]),(0,[(3,1,3)]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(1,[(1,1,2)]),(5,[]),(1,[(3,2,3)]),(4,[(3,1,2)])]
set_option maxRecDepth 16384 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,21],[0,2,4,6,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152]
def s27_QM : List Nat := [1,4,16,64,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 14 14 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_P : List (List Nat) := [[7,5,11,6,0,4,14,12,15,9,16,3,2,10,17,1],[8,13,18]]
set_option maxRecDepth 16384 in
def s27_d_4 : List (List Nat) := [[w133,w0,w2,w22,w1],[w134,w0,w4,w22,w1],[w5,w0,w4,0xff0fff00ff0fff00,w1],[w5,w0,w4,0xfff00000fff00000,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
def s27_x_4 := toC16 s27_d_4
set_option maxRecDepth 16384 in
theorem s27_n_4 : 4 = s27_d_4.length := rfl
set_option maxRecDepth 16384 in
def s27_d_5 : List (List Nat) := [[w133,w5,w0,w2,w4,w1],[w134,w5,w0,w4,w1],[w5,w0,w2,w4,w1,w19],[w5,w0,w4,w31,w1],[w0,w2,w4,w22,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 4) (nx := s27_x_4) (decHints s27_P 51 [0xb871122a1e262154,0x32b1b215470b0b76,0x39923b112b1b221e,0x30089335b4b5b4b3,6]) s27_cfg s27_l_4 s27_n_4 rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
theorem s27_n_5 : 5 = s27_d_5.length := rfl
set_option maxRecDepth 16384 in
def s27_d_6 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 5) (nx := s27_x_5) (decHints s27_P 20 [0x154e42e59e07b9e0,0x63a385e13b1]) s27_cfg s27_l_5 s27_n_5 rfl (by decide +kernel)
def s27_x_6 := toC16 s27_d_6
set_option maxRecDepth 16384 in
theorem s27_n_6 : 1 = s27_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 12948046500200494
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32]
def s28_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s28_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 16384 in
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 2305658704113916
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (1431655765,4,[2,1,3,4],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (43690,3,[2,1,3],false) := mkSlice (w := 1) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) s29_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (2863311530,5,[1,2,3,4],false) := mkSlice (w := 1) s29_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(1431655765,4,[2,1,3,4],false),(43690,3,[2,1,3],false),(11141290,3,[1,2,4],false),(2863311530,5,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
  · exact s29_s_2
  · exact s29_s_3
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[(2,0,2)])]
set_option maxRecDepth 16384 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,4,5,6,7,12,13,19],[0,1,8,9,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,16,32,64,128,4096,8192,524288]
def s29_QM : List Nat := [1,2,256,512,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_P : List (List Nat) := [[1,2,0,3]]
set_option maxRecDepth 16384 in
def s29_d_5 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 10 [0x3100112002]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
theorem s29_n_5 : 1 = s29_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 49539235135356844
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(858993459,6,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s30_s_0
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,16,17,18,19,21,23],[0,1,4,6,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,262144,524288,2097152,8388608]
def s30_QM : List Nat := [1,2,16,64,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s30_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s30_d_6 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [143328]) s30_cfg (LevelN_nil true s30_T 5) rfl rfl (by decide +kernel)
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 16384 in
theorem s30_n_6 : 1 = s30_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 7 := lowSearch s30_B s30_l_6 (by decide +kernel)

def s31_T : Nat := 2307024503714362
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (16711935,5,[0,1,4,2],false) := mkSlice (w := 0) s31_B s21_B s21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(16711935,5,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s31_s_0
set_option maxRecDepth 16384 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,3,4,5,9,12,13,19],[0,2,6,7,8,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,16,32,512,4096,8192,524288]
def s31_QM : List Nat := [1,4,64,128,256,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s31_d_5 : List (List Nat) := [[w5,w0,w2,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2016]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 16384 in
theorem s31_n_5 : 1 = s31_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 1080317444951510782
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s32_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(13107,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s32_s_0
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def s32_QM : List Nat := [1,256,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s32_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_3 : LevelN true s32_T 3 s32_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide +kernel)
def s32_x_3 := toC16 s32_d_3
set_option maxRecDepth 16384 in
theorem s32_n_3 : 1 = s32_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T : Nat := 12320910682756000508
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s33_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := by
  intro p hp
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s33_s_0
set_option maxRecDepth 16384 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s33_QM : List Nat := [1,2,256,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s33_d_3 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def stop_T : Nat := 14364201102605550
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,1,9),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,2,3,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,7,[5,1,4,3,2],true) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,3,2,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,5,1,3,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,4,3,1,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,7,[0,2,5,4,1],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18374966859414961920,6,[0,1,2,4,5],false) := mkSlice (w := 8) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,7,[2,0,3,1,4],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,4,2,3],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (983055,4,[0,1,4],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (3472328296227680304,4,[0,4,3,5],false) := mkSlice (w := 4) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1347440720,4,[3,1,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1426085120,3,[2,1,4],false) := mkSlice (w := 8) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (858993459,4,[2,0,4,3],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1157442765409226768,3,[4,3,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(6148914691236517205,7,[4,2,3,1,5],false),(12297829382473034410,7,[5,1,4,3,2],true),(281470681808895,8,[0,1,3,2,5],false),(1085102592571150095,7,[0,5,1,3,4],false),(17361641481138401520,7,[0,4,3,1,5],false),(71777214294589695,7,[0,2,5,4,1],false),(18374966859414961920,6,[0,1,2,4,5],false),(4294967295,7,[2,0,3,1,4],false),(18446744069414584320,6,[0,1,4,2,3],false),(1085102592318504960,5,[0,1,3,4],false),(983055,4,[0,1,4],false),(3472328296227680304,4,[0,4,3,5],false),(1347440720,4,[3,1,4],false),(12249977906276641280,5,[1,2,4,5],false),(1426085120,3,[2,1,4],false),(52982716575792,3,[0,3,5],false),(858993459,4,[2,0,4,3],false),(1157442765409226768,3,[4,3,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(0,[(1,2,3)]),(1,[(1,1,3)]),(4,[(1,2,3)]),(3,[(1,2,3)]),(2,[(1,1,2)]),(6,[]),(7,[(1,2,3)]),(5,[(1,2,4)]),(3,[(1,1,2)]),(4,[(1,3,4)]),(8,[]),(7,[(2,2,3)]),(5,[(3,2,4)]),(3,[(3,1,2)]),(4,[(2,3,4)]),(8,[(1,1,4)]),(7,[]),(0,[(1,2,3),(3,4,5)]),(1,[(1,1,3),(3,0,5)]),(4,[(1,2,3),(3,4,5)]),(3,[(1,2,3),(3,1,5)]),(2,[(1,1,2),(3,4,5)]),(0,[(1,2,3),(1,3,4)]),(2,[(1,1,2),(1,1,4)]),(4,[(1,2,3),(1,3,4)]),(9,[(1,1,2)]),(10,[]),(2,[(1,1,2),(2,1,4)]),(0,[(2,3,4),(1,2,3)]),(11,[]),(0,[(1,2,3),(0,1,5)]),(1,[(1,1,3),(0,4,5)]),(2,[(1,1,2),(0,3,5)]),(1,[(1,1,3),(3,4,5)]),(0,[(1,2,3),(3,1,5)]),(2,[(1,1,2),(3,3,5)]),(7,[(1,2,3),(3,0,5)]),(12,[(1,0,1)]),(4,[(2,2,3)]),(1,[(1,1,3),(0,0,5)]),(2,[(1,1,2),(0,4,5)]),(13,[]),(2,[(1,1,2),(3,4,5),(2,0,6)]),(8,[(3,1,4)]),(14,[]),(2,[(2,1,2)]),(15,[]),(16,[]),(0,[(2,2,3)]),(1,[(3,1,3)]),(2,[(3,1,2)]),(2,[(3,1,2),(1,1,4)]),(1,[(1,0,1)]),(0,[(1,3,4)]),(2,[(1,1,4)]),(2,[(2,1,4),(1,2,5)]),(2,[(2,1,4)]),(17,[]),(0,[(2,3,4)]),(1,[(3,0,1)]),(2,[(1,2,4)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,5,6,7,10,11,12,13,14,15,16,17,20,21,28,29,33,35,37,43,48,49,52,53],[0,4,8,9,18,19,22,23,24,25,26,27,30,31,32,34,36,38,39,40,41,42,44,45,46,47,50,51,54,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,32,64,128,1024,2048,4096,8192,16384,32768,65536,131072,1048576,2097152,268435456,536870912,8589934592,34359738368,137438953472,8796093022208,281474976710656,562949953421312,4503599627370496,9007199254740992]
def stop_QM : List Nat := [1,16,256,512,262144,524288,4194304,8388608,16777216,33554432,67108864,134217728,1073741824,2147483648,4294967296,17179869184,68719476736,274877906944,549755813888,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 67 67 274877906943 26 38 274877906944 (ofL [274877906945,18014398509547520,4294967296,281474976711680,67108864,4398046511120,288230376152760320,68719476736,4503599627386880,1073741824,70368744177920,16777216,1099511627780,72057594038190080,17179869184,1125899906846720]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,268435455]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[32,11,47,16,5,12,10,27,35,8,52,60,9,31,46,22],[21,2,43,6,62,13,51,7,56,53,41,38,4,66,29,1],[0,63,18,33,57,3,44,55,25,54,15,67,24,68,49,23],[26,69,70,71,72,48,34,28,30,36,37,61,45,73,58,59],[17,19,20,14,50,39,40,42,78,65,64,77,76,79,75,74]]
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[w169,w5,w0,w6,w1,w3,w12],[w101,0xaaaaaaaa00220022,w0,w2,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 9 [0xe23dadad7b7b1d1d,0]) stop_cfg (LevelN_nil true stop_T 5) rfl rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
theorem stop_n_6 : 2 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w102,w58,w5,w0,w2,w1,w3],[w102,w5,w0,w2,w4,w6,w1,w3],[w102,w5,w0,w2,w6,w1,w3],[w58,w5,w0,w2,w1,w3,w12],[w5,w0,w2,w4,w6,w1,w3,w12],[w5,w0,w2,w6,w1,w3,w12],[w101,w5,w0,w2,w4,w1],[w101,w5,w0,w2,w6,w1],[w101,w5,w0,w2,w6,w1,w3],[w169,w5,w0,w6,w1,w3],[w5,w0,w11,w6,w1,w3],[w5,w0,w2,0xff00ff00ffccffcc,w1,w3],[w5,w0,w2,w15,w6,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 2) (nx := stop_x_6) (decHints stop_P 359 [0xe8ecec80ecc88505,0x51e02ea0e0bcbc2,0x41b98bcb0e02ea1e,0x7c70f60f7c50f411,0x8b5b0ecb5b5b357c,0xe01b2b2b992e88b,0x8c8cbdbd5b5b1e8c,0x2b2b0e88c8c7c0e8,0xc5eab50eab5b50e8,0xe05eeb3d3deb9c9,0x414fc80fab883e9c,0x3c3ccdcd10eab351,0xababddddcb5b5b8b,0xd2b555b5b553c3c,0xb3e3c14555b51e2b,0x1d4d1d4d06fe35b5,0x5d3e71e15ddcdc4d,0xe11e77c2e15ddcdc,0x5b90f5b2d2e25e71,0x77de21e70e51e2b5,0x11e70e7c2bdcdc2b,0xb5b0ecb5b5b5e73e,0x3b3b1e2b0e0558b8,0x50055b5b577110e7,0xe10e51e2b1155b5b,0xfa0f85e917e91e70,0xc11e7b3efb1e18b0,0x7e1c0f80d81efb1b,0x3e1bfdedfded1efb,0x1b002b2b03e0c1e1,0x902b2b01e0c0e00e,0xde21e0c7e15e1b0e,0x1e12e81e500f00f,0x11e51ea1e10e52ea,0xb10f7b10f7b1e57e,0x7b7b03e3b0e16e7,0xe12e01e3b0e00e50,0x5e3b1551e3b2]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
theorem stop_n_7 : 13 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w102,w5,w0,w2,w4,w1,w3],[w82,w5,w0,w2,w4,w1,w3],[w58,w5,w0,w2,w1,w3],[w5,w0,w2,w4,w6,w1,w3],[w5,w0,w2,w4,w1,w3,w12],[w5,w0,w2,w4,w1,w3,w61],[w5,w0,w2,w6,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 13) (nx := stop_x_7) (decHints stop_P 369 [0xe05c5c1e34c4c1e3,0xe3acac1e31c1c332,0xe35e9b441e3d0f11,0x3e9b0f0fe0f6e6c0,0xea0d086d2d2e81e3,0x4b0ea2e04b4b1e32,0x23e31e4b1e9b331e,0x60e11b0e1910e07e,0xbde250e130e15ebb,0xea441e12e81e2bbb,0x42e00ebb2e00eeb2,0xcecbe465e41ebb4e,0x3edb0bcbc0ccecc,0x1edb0bcbc00eccc,0xedb2e00edb000d7d,0x41b998bcb8bcb8b0,0x64c2e18b8b41e10e,0x1b991bcb8bcb8b3e,0x2d8d51e63e4111e4,0x1ac11b1b41e10e45,0x151b951e61c11c2e,0xe61144110e44e61e,0xe520f31e14b4b114,0xc0eb40f30feb0e60,0x3e0b040f30f00fcf,0xfcfc022e38b2e3,0xe4b1e0b7d0eb9d8d,0xe33e00e0b4e01e31,0xe0b12e33e01e0b92,0xe09e22c2cde20e3b,0x1e14e01e2c00e13,0x2c03fe01c4e0acde,0x98bcb8bcb8b0e42e,0xbcb8bcb8b3e62e29,0x6d9d51e60e41b991,0x51e611f91101f1b5,0xf31f121f51e651b9,0xe65541]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
theorem stop_n_8 : 7 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w0,w2,w4,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 7) (nx := stop_x_8) (decHints stop_P 53 [0x4c1c1c5c4c5c4c5c,0x4c5c3e6b4c5c4c5c,0xf7d4ac1c1cac4c5c,0xd8d4b1e6b6d42d20,0x4b1e6b1cac1c44b0,0xb49d4b1e6b4bac1c,0xe6b4b4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s34_T : Nat := 1152376138517843966
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s34_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s34_s_0
set_option maxRecDepth 16384 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11],[0,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048]
def s34_QM : List Nat := [1,4096,8192,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s34_d_4 : List (List Nat) := [[w5,w0,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [2784]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
theorem s34_n_4 : 1 = s34_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def cap_T : Nat := 18432379872606946065
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,2,3,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (17361641481138401520,7,[0,4,3,1,5],false) := mkSlice (w := 4) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,2,4,5],false) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,3,1,5],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (1407396358717445,4,[4,5,1],false) := mkSlice (w := 0) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (281470681808895,8,[0,1,3,2,5],false) := mkSlice (w := 0) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (1085102592571150095,7,[0,5,1,3,4],false) := mkSlice (w := 0) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (1431655765,6,[2,3,1,4],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (56294136361779,4,[0,2,3,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (12297829382473034410,7,[5,1,4,3,2],true) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (13107,3,[2,0,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (12297829379609722880,4,[3,1,2,4],true) := mkSlice (w := 33) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (1229782938247303441,4,[4,2,3,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (286331153,3,[2,4,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (71777214294589695,7,[0,2,5,4,1],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (11574427654092267680,4,[1,5,3,4],true) := mkSlice (w := 5) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (16557098929935,4,[0,1,3,5],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (18446744069414584320,6,[0,1,4,2,3],false) := mkSlice (w := 32) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (52982716575792,3,[0,3,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_19 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,1,3,4],false) := mkSlice (w := 32) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_20 : SliceProp true stop_R stop_T (2852170240,3,[2,1,4],false) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_21 : SliceProp true stop_R stop_T (4042322160,5,[0,3,1,4],false) := mkSlice (w := 4) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_22 : SliceProp true stop_R stop_T (67555025218437360,5,[0,4,5,1],false) := mkSlice (w := 4) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_23 : SliceProp true stop_R stop_T (15728880,4,[0,1,4],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_24 : SliceProp true stop_R stop_T (252645135,5,[0,1,3,4],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_25 : SliceProp true stop_R stop_T (723401728212336640,3,[4,3,1],true) := mkSlice (w := 33) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_26 : SliceProp true stop_R stop_T (168430090,3,[4,3,1],true) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_27 : SliceProp true stop_R stop_T (327685,3,[1,4],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_28 : SliceProp true stop_R stop_T (1095216660735,4,[0,1,2,5],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_29 : SliceProp true stop_R stop_T (6124988953138320640,4,[2,1,4,5],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_30 : SliceProp true stop_R stop_T (1030792151280,3,[0,1,5],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(6148914691236517205,7,[4,2,3,1,5],false),(17361641481138401520,7,[0,4,3,1,5],false),(12249977906276641280,5,[1,2,4,5],false),(5787213827046133840,6,[4,3,1,5],false),(1407396358717445,4,[4,5,1],false),(281470681808895,8,[0,1,3,2,5],false),(1085102592571150095,7,[0,5,1,3,4],false),(1431655765,6,[2,3,1,4],false),(56294136361779,4,[0,2,3,5],false),(12297829382473034410,7,[5,1,4,3,2],true),(13107,3,[2,0,3],false),(12297829379609722880,4,[3,1,2,4],true),(1229782938247303441,4,[4,2,3,5],false),(286331153,3,[2,4,3],false),(71777214294589695,7,[0,2,5,4,1],false),(11574427654092267680,4,[1,5,3,4],true),(16557098929935,4,[0,1,3,5],false),(18446744069414584320,6,[0,1,4,2,3],false),(52982716575792,3,[0,3,5],false),(1085102592318504960,5,[0,1,3,4],false),(2852170240,3,[2,1,4],false),(4042322160,5,[0,3,1,4],false),(67555025218437360,5,[0,4,5,1],false),(15728880,4,[0,1,4],false),(252645135,5,[0,1,3,4],false),(723401728212336640,3,[4,3,1],true),(168430090,3,[4,3,1],true),(327685,3,[1,4],false),(1095216660735,4,[0,1,2,5],false),(6124988953138320640,4,[2,1,4,5],false),(1030792151280,3,[0,1,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_s_0
  · exact cap_s_1
  · exact cap_s_2
  · exact cap_s_3
  · exact cap_s_4
  · exact cap_s_5
  · exact cap_s_6
  · exact cap_s_7
  · exact cap_s_8
  · exact cap_s_9
  · exact cap_s_10
  · exact cap_s_11
  · exact cap_s_12
  · exact cap_s_13
  · exact cap_s_14
  · exact cap_s_15
  · exact cap_s_16
  · exact cap_s_17
  · exact cap_s_18
  · exact cap_s_19
  · exact cap_s_20
  · exact cap_s_21
  · exact cap_s_22
  · exact cap_s_23
  · exact cap_s_24
  · exact cap_s_25
  · exact cap_s_26
  · exact cap_s_27
  · exact cap_s_28
  · exact cap_s_29
  · exact cap_s_30
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(0,0,1),(1,2,5)]),(6,[(1,2,4)]),(7,[]),(6,[]),(5,[(1,1,2)]),(7,[(1,2,3)]),(5,[(0,0,1),(1,2,5),(0,3,6)]),(7,[(0,0,1)]),(8,[]),(9,[(1,1,2)]),(5,[(1,0,2),(0,0,1)]),(5,[(0,0,1)]),(7,[(1,1,2)]),(1,[(1,2,3)]),(1,[(1,0,3),(1,2,3)]),(9,[]),(1,[(1,2,3),(1,0,1)]),(1,[(1,2,3),(1,0,5)]),(3,[(1,1,2)]),(7,[(1,1,2),(0,0,4)]),(1,[(1,1,3)]),(7,[(1,1,3)]),(10,[]),(9,[(1,0,2)]),(9,[(0,1,4)]),(11,[]),(12,[]),(13,[]),(6,[(1,2,3)]),(5,[(1,0,1),(1,1,2)]),(5,[(1,0,1)]),(14,[(1,3,4)]),(14,[]),(5,[(0,2,3)]),(6,[(1,1,4)]),(14,[(1,2,3)]),(9,[(1,1,4)]),(5,[(0,0,3),(1,1,5)]),(15,[]),(5,[(0,0,3),(1,2,5)]),(5,[(0,0,3)]),(16,[]),(5,[(1,1,2),(0,0,3)]),(6,[(1,0,4)]),(3,[(1,0,2)]),(3,[(1,0,1)]),(17,[]),(5,[(1,0,3),(1,1,2)]),(18,[]),(5,[(1,0,3)]),(14,[(1,2,4)]),(5,[(0,0,2)]),(5,[(1,0,2),(0,0,4)]),(5,[(1,0,2),(1,1,2)]),(19,[(1,1,2)]),(5,[(1,1,2),(1,0,2),(0,3,6)]),(7,[(0,0,1),(1,1,2)]),(5,[(1,0,2)]),(5,[(1,0,2),(0,3,5)]),(19,[]),(5,[]),(5,[(0,0,4)]),(5,[(0,1,3)]),(5,[(0,1,2)]),(1,[(1,3,4)]),(5,[(0,2,3),(1,1,5)]),(5,[(0,2,3),(2,0,5)]),(5,[(0,1,3),(1,2,5)]),(6,[(1,2,3),(1,0,4)]),(19,[(1,0,3)]),(5,[(0,1,3),(2,0,5)]),(6,[(1,0,4),(3,3,5)]),(5,[(1,1,3),(1,1,2)]),(14,[(1,0,3)]),(20,[]),(21,[(1,0,3)]),(5,[(1,1,3),(1,1,2),(0,3,6)]),(5,[(1,1,3),(1,1,2),(0,3,6),(2,0,7)]),(5,[(0,0,3),(1,1,3),(1,1,2)]),(5,[(1,1,2),(1,1,3),(0,5,6)]),(5,[(1,1,3),(1,1,2),(0,4,6)]),(5,[(1,1,3)]),(5,[(0,0,3),(1,1,3)]),(5,[(1,1,3),(0,0,5)]),(5,[(1,1,3),(0,4,5)]),(22,[(1,0,1)]),(23,[(1,0,2)]),(5,[(2,0,1)]),(5,[(2,0,2)]),(5,[(2,0,4)]),(5,[(0,1,2),(2,0,5)]),(5,[(0,2,3),(1,1,2)]),(5,[(1,1,2),(0,2,3),(2,0,6)]),(5,[(1,1,2),(0,3,5)]),(24,[(1,0,3)]),(5,[(1,1,2),(0,4,5)]),(5,[(1,1,2),(0,3,5),(2,0,6)]),(5,[(1,1,2),(0,3,5),(1,1,6)]),(5,[(1,1,2),(0,3,5),(1,1,6),(2,0,6)]),(5,[(1,1,2),(0,0,3),(1,1,6)]),(5,[(2,0,1),(1,1,2)]),(5,[(1,1,2),(2,0,4)]),(5,[(0,1,4),(1,2,5)]),(5,[(0,1,4)]),(5,[(0,1,4),(2,0,5)]),(5,[(1,1,4)]),(25,[]),(5,[(2,0,1),(1,1,4)]),(5,[(2,0,1),(3,4,5)]),(5,[(0,2,3),(1,1,5),(0,4,6)]),(5,[(2,0,3),(0,2,3),(1,1,6)]),(5,[(2,0,3),(2,0,2),(0,2,3),(1,1,7)]),(5,[(2,0,2),(2,0,3),(2,4,6),(0,2,3),(1,1,8)]),(5,[(2,0,3),(2,4,5),(0,2,3),(1,1,7)]),(5,[(2,0,2),(0,2,3),(1,1,6)]),(5,[(0,2,3),(1,4,5)]),(5,[(0,2,3),(2,0,3)]),(5,[(0,2,3),(2,0,3),(2,0,2)]),(5,[(0,2,3),(2,0,2),(2,0,3),(2,4,7)]),(5,[(0,2,3),(2,0,3),(2,4,6)]),(5,[(0,2,3),(2,0,2)]),(5,[(1,2,3)]),(5,[(0,0,3),(1,4,5)]),(5,[(0,0,3),(1,3,4)]),(5,[(0,3,4)]),(0,[(2,0,3)]),(9,[(0,0,4)]),(5,[(0,3,4),(2,0,5)]),(5,[(1,3,4)]),(26,[]),(5,[(1,3,4),(0,0,5)]),(5,[(0,2,4)]),(5,[(0,2,4),(2,0,5)]),(5,[(1,2,4)]),(5,[(1,2,4),(0,3,5)]),(5,[(2,0,3)]),(5,[(2,0,1),(2,2,5)]),(5,[(2,0,3),(2,0,2)]),(5,[(2,0,2),(2,0,3),(2,4,6)]),(5,[(2,0,3),(2,4,5)]),(5,[(0,0,4),(1,2,5)]),(27,[]),(5,[(1,0,4)]),(5,[(0,1,3),(1,0,5)]),(6,[(1,2,3),(1,2,4)]),(22,[]),(23,[]),(1,[(1,2,3),(3,4,5)]),(7,[(1,0,2)]),(28,[]),(5,[(1,1,2),(0,2,3),(1,0,6)]),(5,[(1,1,2),(0,3,5),(0,4,5)]),(5,[(1,1,2),(1,2,4)]),(5,[(1,1,2),(1,2,4),(0,3,6)]),(5,[(1,1,2),(1,4,5)]),(5,[(1,1,2),(1,0,5)]),(5,[(1,1,2),(1,0,5),(0,3,6)]),(5,[(1,1,2),(0,3,5),(1,0,6)]),(5,[(1,1,2),(1,4,5),(0,3,6)]),(29,[]),(5,[(0,2,3),(1,0,5)]),(5,[(0,1,4),(1,2,5),(0,3,6)]),(30,[]),(5,[(0,3,4),(1,2,5)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_CP : List Nat := [1629,1,3819,3023,577,2013,2731,2531,522,2178,3892,1479,3868,2356,524,3248,2341,2667,268,1552,262,2828,1934,3051,3697,2533,16,2923,1436,2895,1611,2917,3448896,11448968,7443456,2732745,9318532,11446336,2924608,11445065,11415680,2659017,13060322,3798808,11461449,1593664,2658432,9865442,3855104,11444937,1716352,2659076,1593673,2764928,11448969,2659145]
set_option maxRecDepth 16384 in
def cap_CH : List Nat := [3969088,7413961,11444888,3777225,3162176,7447241,1590089,1589376,3855177,3330889,7709385,3863241,11442249,9345097,4117321,3809408,1732809,2658368,1589312,2654272,7701504,1347648,7639104,14055650,2720768,12722304,823360,2654528,14053700,7705289,7696708,4026692,4493376,4116804,13988164,7786820,8782848,11383497,823364,9314432]
set_option maxRecDepth 16384 in
def cap_H : List (List Nat) := [[2,4,27,7,3,13,0,17,1,9,30,53,5,18,79,146],[10,20,64,59,8,33,48,151,6,23,46,37,21,14,51,98],[25,38,24,65,31,80,70,43,41,28,12,74,78,975,73,29],[91,16,26,150,50,56,45,110,722,4394,86,1616,42,81,100,67],[463,2025,90,68,108,989,861,2811,111,66,32,4533,2795,1712,1629,170],[92,136,39,36,171,99,69,129,2164,3038,3298,77,3120,40,169,174],[175,1447,96,1042,2964,138,1615,1047,2643,1768,1128,176,188,191,209,3354],[2899,1186,190,189,47,239,3493,1181,173,181,182,179,192,232,238,259],[974,2647,1833,172,180,185,186,2696,194,273,279,221,71,197,198,212],[202,211,236,107,247,249,243,2409,1755,1851,2782,178,177,187,183,184],[278,280,210,231,193,233,222,195,196,201,235,228,139,291,93,214],[220,240,253,256,242,250,271,257,252,251,2474,2396,133,3159,399,857],[602,102,76,277,272,295,230,216,234,284,208,227,200,225,290,229],[289,203,213,89,204,241,270,258,248,254,265,22,266,267,263,2672],[126,308,320,1039,1040,345,1070,1113,2649,55,4108,1209,1754,268,2240,276],[281,283,215,286,223,287,224,226,282,207,94,217,244,255,269,260],[237,294,300,298,307,305,304,327,325,324,335]]
theorem capStep {D D' : List EntM} (hD : LevelM cap_T D) (hs : List Nat) (h : loopM cap_T cap_cuts D cap_CH cap_CP D' hs = true) : LevelM cap_T D' := loopM_ok cap_T64 cap_raw cap_cuts_ok hD D' hs h
set_option maxRecDepth 16384 in
def cap_WS : List (List Nat) := [[w1,w0,w3,w2,w4,w5,w6,w7,w8,w9,w11,w12,w13,w10,w15,w14],[w16,w17,w18,w20,w19,w21,w24,w27,w28,w26,w25,w22,w30,w34,w35,w23],[w33,w38,w37,w32,w36,w40,w39,w43,w42,w41,w45,w44,w52,w53,w48,w51],[w49,w50,w47,w56,w31,w55,w66,w67,w65,w62,w63,w64,w74,w73,w69,w70],[w71,w72,w61,w81,w78,w80,w77,w79,w76,w68,w90,w91,w85,w87,w84,w88],[w89,w86,w46,w94,w97,w93,w96,w95,w119,w120,w121,w122,w123,w116,w115,w104],[w105,w106,w113,w110,w111,w114,w107,w117,w118,w112,w108,w109,w103,w156,w151,w154],[w155,w149,w150,w153,w142,w143,w152,w147,w146,w145,w139,w148,w135,w144,w136,w137],[w138,w140,w141,w191,w190,w196,w187,w192,w193,w185,w186,w188,w194,w195,w184,w182],[w183,w181,w177,w178,w179,w180,w176,w189,w132,w170,w171,w100,w172,w173,w174,w175],[0xfcfcfdfd00000000,0xfc00fc54fc00fc54,0xfcfcfdfdccccdddd,0xffccffddccccdddd,0x11051500110515,0xffc0ffd5ffc0ffd5,0x113300001133,0x115500001155,0xc0c0d0d0c0c0d0d0,0xcc00cc44cc00cc44,0xcc00dd00cc00dd00,0xcc00dd55cc00dd55,0xcccccccc00004444,0xccccdddd00000000,0xccccdddd00005555,0xfcfcfdfdfcfcfdfd],[0xff00ff5500005555,0x111011101110111,0x303033303030333,0xabbbabbbabbbabbb,0x505151505051515,0xf0c0f0c0f0c0f000,0xffcca080ffcca080,0xfffff0f0ffccf0c0,0xffffffccfffff0c0,0xffeefaeaffeefaea,0xcccc8080cccc8080,0xcccc8800cccc8800,0xccccc000ccccc000,0xcccccc00cccc0000,0xcccccccccccccc00,0xeeeeeeeeeeee0000],[0xfcfcfcccfcfcfccc,0xfffcfffcffccffcc,0xfcfcfcfcfcfc0000,0xffaaff88ffaaff88,0xfff0ffc0fff0ffc0,0xffffff88ffffff88,0xffffffc0ffffffc0,0xffffc8c8ffffc8c8,0xffffeeaaffffeeaa,0xffffcc88ffffcc88,0xffffccc0ffffccc0,0xffffffccffffff00,0xffffccccffffc0c0,0xffffccccffffcc00,0xffffeeccffffeecc,0xfffffcfc00000000],[0xffffffccff00ff00,0xffffffffffffffcc,0xffffeeeeffffcccc,0xfffff0f0ccccc0c0,0xfffffff0ffffff00,0xfffffcfcffffcccc,0xffffff00cccccc00,0xffffffcccccccccc,0xffffffffcccccc00,0xffffffccffffcccc,0xffc8ffc8ffc8ffc8,0xffccffccffc0ffc0,0xffeeffee00000000,0xfffcfffc00000000,0xeeeeeaeaeeeeeaea,0xfafaeaeafafaeaea],[0xf0f0f000f0f0f000,0xff00ff00cc00cc00,0xff00ff00ff000000,0xffffaa00ffffaa00,0xffffff0000000000,0xffffffffffffff00]]
def cap_d_3 : List EntM := decD cap_WS 256 3 [0x475b808,0x415b848]
set_option maxHeartbeats 0 in
theorem cap_l_3 : LevelM cap_T cap_d_3 := capStep (LevelM_nil cap_T) (decHints cap_H 0 []) (by decide +kernel)
def cap_d_4 : List EntM := decD cap_WS 256 4 [0x415b80820,0x474ac0834,0x414ac4834]
set_option maxHeartbeats 0 in
theorem cap_l_4 : LevelM cap_T cap_d_4 := capStep cap_l_3 (decHints cap_H 4 [0x41f32f32f41f]) (by decide +kernel)
def cap_d_5 : List EntM := decD cap_WS 256 5 [0x414ac083420,0x991014100820,0x980414dc0820,0xc041ce00834,0xc04747c0834,0xc04147c4834,0x47440ac09,0x41440ac49]
set_option maxHeartbeats 0 in
theorem cap_l_5 : LevelM cap_T cap_d_5 := capStep cap_l_4 (decHints cap_H 9 [0x1f760df32f41f91f,0x91f41f570df91f4]) (by decide +kernel)
def cap_d_6_0 : List EntM := decD cap_WS 256 6 [0xc0414105c3420,0xc041c2c083420,0x414a010083420,0x98041410083420,0xd101410083420,0xc047410083420,0xc041c10083420,0xc04147c083420,0xc0414dc083420,0xc041410483420,0x41440ac0821,0x2140416100819,0x414ac584809,0x474ac5809,0x41ce2182c09]
set_option maxHeartbeats 0 in
theorem cap_l_6_0 : LevelM cap_T cap_d_6_0 := capStep cap_l_5 (decHints cap_H 24 [0x1f91f270df68f84f,0xf42f450dfd3f41f4,0x2f03f42f91f32fd3,0x2f3b03f32f670df5,0xe3bb70df3b5]) (by decide +kernel)
def cap_d_6_1 : List EntM := decD cap_WS 256 6 [0x41c10e21809,0xc041c40e009,0xc041c38e009,0xe40c041ce009,0x500c041ce009,0x982510141009,0xc0474407c09,0x98240414dc09,0xc0414407c49]
set_option maxHeartbeats 0 in
theorem cap_l_6_1 : LevelM cap_T cap_d_6_1 := capStep cap_l_5 (decHints cap_H 11 [0x41f250df84f760df,0xf91fd3f52f0470df,274179]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6 : List EntM := (cap_d_6_0 ++ cap_d_6_1)
set_option maxRecDepth 16384 in
theorem cap_l_6 : LevelM cap_T cap_d_6 := (LevelM_append cap_l_6_0 cap_l_6_1)
def cap_d_7_0 : List EntM := decD cap_WS 256 7 [0xc041c2c0818b1,0x414a0100818b1,0x21c0414100818b1,0x2140414100818b1,0xd1014100818b1,0xc041c100818b1,0xc0416100818b1,0xd2c04141008b1,0xc9c041c2c0a21,0xc9c041c100a21,0xcb40414100931,0xca40474100931,0xca4041c100931,0xc041c100819bd,0xc04141008183420]
set_option maxHeartbeats 0 in
theorem cap_l_7_0 : LevelM cap_T cap_d_7_0 := capStep cap_l_6 (decHints cap_H 11 [0x745df560df94f94f,0xb1a70df3b00745df,11]) (by decide +kernel)
def cap_d_7_1 : List EntM := decD cap_WS 256 7 [0xc04144010083420,0xc24041410083420,0xc041410083420,0xc041c1008b821,0xc041440105c21,0xc241410095021,0xc1410095021,0x414bc10480821,0x4168410480821,0xc881410480821,0xc041c10e80821,0x414ac580821,0xc041c402c0821,0xc041c382c0821,0x300c041c2c0821]
set_option maxHeartbeats 0 in
theorem cap_l_7_1 : LevelM cap_T cap_d_7_1 := capStep cap_l_6 (decHints cap_H 48 [0xb32f91fbc52fbbbc,0xf16f42f03f06f1db,0xfbbbbcbc52f84fd3,0xe2fb3e5280df32f,0xf3f3b3b70fe3f99c,0x4f0efcc70df3b04f,0xfb4f41f3b20f68fa,0x20f3b20f20]) (by decide +kernel)
def cap_d_7_2 : List EntM := decD cap_WS 256 7 [0xe40c041c2c0821,0x500c041c2c0821,0xc041c38c00821,0x500c041cc00821,0x41cac100821,0xc041688100821,0xc0415c0100821,0xc0415c4100821,0x41440a0100821,0xc047440100821,0xc041c40100821,0xc041624100821,0xc041d64100821,0xc041d68100821,0x41cbc100821]
set_option maxHeartbeats 0 in
theorem cap_l_7_2 : LevelM cap_T cap_d_7_2 := capStep cap_l_6 (decHints cap_H 45 [0x1c3b2350df13f26f,0x1b0c4f2773b727,0x3f91f273b270df1b,0xf42f0770dfec1df7,0xf931b052f790450d,0x273b279860d]) (by decide +kernel)
def cap_d_7_3 : List EntM := decD cap_WS 256 7 [0x41c3c38100821,0xc04168c100821,0xc069014100821,0x5c81c3c100821,0x50041c3c100821,0xc041dcc100821,0xd6c041c100821,0x1d00c041c100821,0x1140c041c100821,0xe40c041c100821,0x1700c041c100821,0xc881c100821,0xc041439540821,0xc0414407c0821,0xc882414380821]
set_option maxHeartbeats 0 in
theorem cap_l_7_3 : LevelM cap_T cap_d_7_3 := capStep cap_l_6 (decHints cap_H 25 [0x90e01b41b27550df,0x4f46e1df723d5200,0x3f04f0370df73f1,4]) (by decide +kernel)
def cap_d_7_4 : List EntM := decD cap_WS 256 7 [0xc8814380821,0xc041440104821,0xc04148c104821,0xc041c38104821,0xc04c414104821,0x300c041c104821,0xc041c8c1021,0x300c041c381021,0xc041d18100a95,0x24041c3c100861,0x300c24041c1061,0xc24041c100a29,0xc24041c100a2d,0xc0414105c1835,0xc041408d01835]
set_option maxHeartbeats 0 in
theorem cap_l_7_4 : LevelM cap_T cap_d_7_4 := capStep cap_l_6 (decHints cap_H 29 [0xb006ffb014f2212,0x5df2727273d000b0,0xdf0b550df00b7d5,0x1c01ef86]) (by decide +kernel)
def cap_d_7_5 : List EntM := decD cap_WS 256 7 [0x41ca02c081835,0x41c3c2c081835,0x98041c2c081835,0x41ca010081835,0x41c3c10081835,0x98041c10081835,0x980414dc081835,0xc041630081835,0x98800414081835,0xc9c041c081835,0xc240414105c35,0xc24041c2c0835,0x240414a0100835,0x98240414100835,0xc251014100835]
set_option maxHeartbeats 0 in
theorem cap_l_7_5 : LevelM cap_T cap_d_7_5 := capStep cap_l_6 (decHints cap_H 17 [0x4b890df4b4b890df,0xdf41f68f32f68fcb,0xf84f83f23f91f270,868227]) (by decide +kernel)
def cap_d_7_6 : List EntM := decD cap_WS 256 7 [0xc24041c100835,0xc240414dc0835,0xc041410081a35,0xc240414100a35,0xc041410081a39,0xc240414100a39,0xc28041c2c0975,0xc28041c100975,0xc28041c100979,0xc041c1008b819,0x99100414100819,0x98041440dc0819,0x980414dc0819,0xc047414100a3d,0xc0414104808b9]
set_option maxHeartbeats 0 in
theorem cap_l_7_6 : LevelM cap_T cap_d_7_6 := capStep cap_l_6 (decHints cap_H 19 [0x3f16f23f52f450df,0xf4bd58df890dfcb8,0xb7bcbcb890df7b23,0x5d0f07]) (by decide +kernel)
def cap_d_7_7 : List EntM := decD cap_WS 256 7 [0xc0474141008b9,0xc0698141008b9,0xc041c141008b9,0xc24041c1008b9,0xc041c1008b9,0xc041410f4085d,0xc04147c584809,0xc041410f44809,0x414ac104809,0xc041554104809,0xc04747c5809,0xc04162410f409,0xc041c10f409,0xc041ce02c09,0xc041c10e009]
set_option maxHeartbeats 0 in
theorem cap_l_7_7 : LevelM cap_T cap_d_7_7 := capStep cap_l_6 (decHints cap_H 75 [0xdf178f78adf178f1,0x52c01ef2513d2445,0x14ffb0253d2c01ef,0x2e278adffb1e3f01,0xf26e1df12e3f223b,0xa70dfa70df0d0f73,0xadfc4ff3f3b70f1a,0xc4f160df5dfb078,0xf560dfa4f00160df,0xb4f0036f026f560d,0xf560df046f0560df,19]) (by decide +kernel)
def cap_d_7_8 : List EntM := decD cap_WS 256 7 [0x47414ac1009,0xc240414395409,0xc240414407c09]
set_option maxHeartbeats 0 in
theorem cap_l_7_8 : LevelM cap_T cap_d_7_8 := capStep cap_l_6 (decHints cap_H 15 [0xf3bf80df3b3b70f,0xb3bc4f3b3bf3f3b7,0x370df3]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7 : List EntM := (((cap_d_7_0 ++ cap_d_7_1) ++ (cap_d_7_2 ++ cap_d_7_3)) ++ ((cap_d_7_4 ++ cap_d_7_5) ++ (cap_d_7_6 ++ (cap_d_7_7 ++ cap_d_7_8))))
set_option maxRecDepth 16384 in
theorem cap_l_7 : LevelM cap_T cap_d_7 := (LevelM_append (LevelM_append (LevelM_append cap_l_7_0 cap_l_7_1) (LevelM_append cap_l_7_2 cap_l_7_3)) (LevelM_append (LevelM_append cap_l_7_4 cap_l_7_5) (LevelM_append cap_l_7_6 (LevelM_append cap_l_7_7 cap_l_7_8))))
def cap_d_8_0 : List EntM := decD cap_WS 256 8 [0xc640414100819d5,0xf80c0414100819d5,0xc041440100818b1,0xc280414100818b1,0xca40414100818b1,0xcb40414100818b1,0xc0414100818b1,0xca4041410081931,0xd2ca40414100931,0xca40414100931,0xc041558100819d9,0xc28041c100819d9,0xc28041410081a9d,0xd34041410081aa1,0xc280414100819bd]
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM cap_T cap_d_8_0 := capStep cap_l_7 (decHints cap_H 43 [0x1ef42fdb6211efac,0x3f3b8dfdb41f621,0xdf84fd3f52f91fdb,0x9d6211ef42fbc047,0xa0df013b8df047df,0xf1194f7a0df1dfb7,0x7211ef04ffbfbe3,0xafb0d011cc]) (by decide +kernel)
def cap_d_8_1 : List EntM := decD cap_WS 256 8 [0xc0414100819bd,0xcc80414100819dd,0xde0c804141009dd,0xcc804141009dd,0xc041c10089021,0xc041c1008d821,0xc041c10089421,0xc041c10084c1821,0xc04144010081821,0x300c041c10081821,0xc04141048084c21,0xc04741410084c21,0xc041c1410084c21,0xc24041c10084c21,0xc041c10084c21]
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM cap_T cap_d_8_1 := capStep cap_l_7 (decHints cap_H 113 [0xf3f10f8211ef9ccc,0xffb1e511016211ef,0xc5025201cc17211e,0x47df71e07575591,0xeb7793f900d4f52b,0xc7250e07047df09c,0x2b052bf0e0229001,0x6f31b00bc06bb3bf,0x211df50e4f90773,0x3d054bf11f178f01,0x56f526f00588f251,0x211ef55211ef2559,152533]) (by decide +kernel)
def cap_d_8_2 : List EntM := decD cap_WS 256 8 [0xc0414100a3c21,0xc041410480aa421,0xc04141008b821,0xc04141048088421,0x17c0c041410088421,0xc041c10088421,0xc0414100aa821,0xc041410480aac21,0xc0414100ab021,0xc041410098021,0xc04141058085c21,0xc053810085c21,0xc041c10085c21,0x300c0414105c21,0xc04141048087821]
set_option maxHeartbeats 0 in
theorem cap_l_8_2 : LevelM cap_T cap_d_8_2 := capStep cap_l_7 (decHints cap_H 152 [0x51004498f5bb54d0,0xf559211ef235100,0xdf1bb1e4f5fbe4fd,0x3610101040d21211,0x15a8fbbb40df26fa,0x525591c5004b5dfa,0x3511e0413e078bdf,0xd80dfed4b5df5002,0xa36100410e010b0,0x162f1e04400f50df,0xf050b211ef21562f,0xf13f6c01ec0df1f4,0x251e1b0b50e03b8d,0x59951c52e021b1b0,0x2e20aa0e02550b25,1280]) (by decide +kernel)
def cap_d_8_3 : List EntM := decD cap_WS 256 8 [0xc041c10087821,0xc0414100ab421,0xc041410098421,0xc041410098821,0xc0414104ab80821,0xc041412bc0821,0xc04141058480821,0xc04141068480821,0xc04143810480821,0xc0416c010480821,0xc0414a810480821,0x300c041410480821,0x1d00c041410480821,0x500c041410480821,0xc041c10480821]
set_option maxHeartbeats 0 in
theorem cap_l_8_3 : LevelM cap_T cap_d_8_3 := capStep cap_l_7 (decHints cap_H 151 [0x307573b5591c53b0,0x4b5df0351b005141,0x1b005144680df055,0x4b5df55b211ef235,0x351b1e0414b5df00,0x211ef0024b5df502,0x5330b5d211ef20c,0x361b0141d60df3b,0xc0176f1b8f66f5bf,0x6f327bf186f26bf6,0xb4024f00bb22df9,0xdf14f51f0b23f51f,0x49df32c8f1a6faea,0x211ef2070dfd8f07,0x211ef170df51fa0c,0xb04a1f0b00b51fd,0xf960df24f0960df0,0xdf001c3dd8f960d,0xe005f779996]) (by decide +kernel)
def cap_d_8_4 : List EntM := decD cap_WS 256 8 [0xc041410e80821,0xc0414111c0821,0xc047410580821,0xc041c10580821,0xc04147c580821,0xc041410f40821,0xc041c102c0821,0xc04142c0821,0xc041c2c0821,0xc041c10c00821,0xc041438c00821,0x500c0414c00821,0xc041c10680821,0xc24041438680821,0xc041438680821]
set_option maxHeartbeats 0 in
theorem cap_l_8_4 : LevelM cap_T cap_d_8_4 := capStep cap_l_7 (decHints cap_H 242 [0xcd4fe211ef4dc0dc,0x3310f1b1b9c01409,0x45dddf22a0a047df,0x8fed03021b1b2014,0x78ff8f01e8f78f07,0xdf0ad70dfd70df0,0x8bf3d0011f78fd7,0xf772f972f3d33f50,0xbb66f003d72f0b6,0x70df0d0f09f4e8f0,0xc6ffc440a970df9,0x76f50d0100bb05bf,0x11f311f611e015f0,0xe0021df3d0015fa,0xf74c94c25f3d33f5,0xb3e019f3d4c3d09b,0x4c4cfb0e0bb13e0b,0x1e0bb1fb10e00d3b,0xf3d3e0abf1e00dfb,0x3d35f3b4c4c20fd6,0x4c3b3e07c0df3d4c,0x93fe6f45f51c01c0,0x5f93f0bbf793f900,0x24750dfe6f044005,0x144080df55f03e41,0x7722f6f72573b04,0x7f39f2723d29f279,0x44149f3e2cbfcc20,2]) (by decide +kernel)
def cap_d_8_5 : List EntM := decD cap_WS 256 8 [0xc0414fc0821,0x414ac100821,0xc041554100821,0xc041c7c100821,0xc24041440100821,0xc041440100821,0xc041564100821,0xc041568100821,0x414bc100821,0x240414bc100821,0xc2404148c100821,0xc04148c100821,0xc04741438100821,0xc041c1438100821,0x17c0c041438100821]
set_option maxHeartbeats 0 in
theorem cap_l_8_5 : LevelM cap_T cap_d_8_5 := capStep cap_l_7 (decHints cap_H 260 [0x7f17ffb0e0bb17e0,0xfc1e0a1fb100afc1,0xcc3344dbf380df2a,0x69f3b2331e459f3b,0xe4c6f1e42090df2,0x1ef13b16bf3b22e3,0x7bf5cbf942df3f21,0x36101bb01480df3b,0x1c51ceb00bd0f044,0x9f71c79001c1c00b,0xbb013fbc27f001c6,0xfa4f1d30dc0df1b0,0x11eff8f76f009fb8,0xb00dbcfbbc33f192,0xbbc0033f4bbbc40b,0x4f46fa33ebfbc1b1,0x850df65fdc00e4b,0x40ccdca360e40144,0xf4010f45f9211ef,0x3f2a310f4410f011,0xb2330e43bcc33442,0x21e33e4289f279f3,0x3344cc289f3b443b,0x86f4021b23bcc3b,0x8dedf2f6f3b217bf,0x2344321b1b201413,0xf3b37f099f1d070f,0x3b90bb01dbb02f11,0x43b3fbfbbac0b]) (by decide +kernel)
def cap_d_8_6 : List EntM := decD cap_WS 256 8 [0x300c041438100821,0xc24041c38100821,0xc041c38100821,0x300c04158c100821,0xc041ca8100821,0xc06c414100821,0x300c047414100821,0x500c047414100821,0x43c14100821,0xc2404c414100821,0xc04c414100821,0x300c041c14100821,0x500c041c14100821,0x300c04d414100821,0xde40414100821]
set_option maxHeartbeats 0 in
theorem cap_l_8_6 : LevelM cap_T cap_d_8_6 := capStep cap_l_7 (decHints cap_H 179 [0xb02f1c0b4332275f,0x1c24f3b065f9e6f0,0x2f0b0b5211ef1c0,0x91c033f21c25f75f,0x47f0b1c79f71c1c9,0xc7722511f00ad001,0xac020311ef002901,0xdfc8f5011f011f1,0x1f610311ef004198,0x11f00980df011f01,0x1f11f1d070f37f02,0x30f2330e0ac27e0a,0xb02332e0ac233002,0xe21acc8f0a6f0021,0x1b21311ef0201410,0x20d78bdf2300321b,0x1f30b01dbb903320,0x13022aa0b0162f0a,0x20261b21b014]) (by decide +kernel)
def cap_d_8_7 : List EntM := decD cap_WS 256 8 [0xd6c0414100821,0xe400414100821,0x1900c0414100821,0x1940c0414100821,0x2440c0414100821,0x1d00c0414100821,0x1140c0414100821,0x1700c0414100821,0xc882414100821,0xc8814100821,0xc0500100821,0xc053c100821,0xc0538100821,0x41c3c100821,0xc041c3c100821]
set_option maxHeartbeats 0 in
theorem cap_l_8_7 : LevelM cap_T cap_d_8_7 := capStep cap_l_7 (decHints cap_H 275 [0x1404a5780df57f44,0x1b014122a0aa0640,0x1413422a030221b2,0x201413022a021b20,0x2311ef22a0aa21b,0x31b21b20111f4123,0x141170df05f170df,0xfb6fa0aa61ba1ba0,0xa03311ef5da5870d,0x40aa1b043311ef40,0xf401cca5f70dfbbf,0xb23b07f6bb340111,0x36363b1bb1bb83f3,0x33113b1bb196f20e,0x73f229f3b149fbb1,0x13b131fb11bb1332,0x1b0e0440063e00e3,0xb1b2e01e40e0330e,0x840df50e01c16e01,0x62f01c11c10e0255,0x1b0e00b56e0250e0,0xe00b21b1b0e0250e,0xf22747f26e01b1b2,0x2730f20e00cf7230,0xdf701c7272254e0,0x83df1311ef0029ad,629]) (by decide +kernel)
def cap_d_8_8 : List EntM := decD cap_WS 256 8 [0xc0504100821,0xd98041c100821,0x300c24041c100821,0x500c24041c100821,0x17c0c041c100821,0x300c041c100821,0x500c041c100821,0x300c0414104821,0xc04144010081ac9,0xc64041410081861,0x41c3c10081861,0xc54041c10081861,0xc64041c10081861,0x300c041c10081861,0x1200c041c10081861]
set_option maxHeartbeats 0 in
theorem cap_l_8_8 : LevelM cap_T cap_d_8_8 := capStep cap_l_7 (decHints cap_H 118 [0x33585f50e00b56e0,0x200332e0330b50e0,0x290e291e01c7025,0x1ef7057f62f55f1c,0xc3d005f5a60df431,0xf0d8f79a60df1e01,0xe21c235f2275f05,0x1c50b1c01c292920,0xd0dfad0df0b1c19f,0xf22070dfd0f1c90b,0xea030c211ef070d,0xcb24bac8dadf3b00,0x2fcb550dfcb4b34f,0x3df02f0b433df0b0,0x583dfcb43]) (by decide +kernel)
def cap_d_8_9 : List EntM := decD cap_WS 256 8 [0x440c041c10081861,0x300c041c101861,0xc24041c14100861,0x300c240414100861,0xc24041c100861,0xc54041410081acd,0xc240414100a29,0xc240414100a2d,0xc0414100ad01835,0xc0414106c081835,0xc041c402c081835,0xc041c142c081835,0xc041c2c081835,0x41440a010081835,0x414a010081835]
set_option maxHeartbeats 0 in
theorem cap_l_8_9 : LevelM cap_T cap_d_8_9 := capStep cap_l_7 (decHints cap_H 87 [0xa3f18b2706df0b8b,0xb02f0b8b8dcb1cb,0xb0e1c51c0ba3fac,0x4f0b1ca3f0b02f0b,0xdc10f67fcc433df3,0xdfa9f448211ef10f,0x6311ef45311ef850,0x311ef549df7311ef,0xb1cf11c8df113bf8,0xcfabeb6f0df12b14,0xdfab77f8b68f1ab2,0x4b7bcb7b95f4b5f0,0x5d4b7b4b87f4b3bf,0x9311ef4b270df95f,19403]) (by decide +kernel)
def cap_d_8_10 : List EntM := decD cap_WS 256 8 [0x9804144010081835,0xc041c4010081835,0xc04164810081835,0xd10041410081835,0xc24041410081835,0xc28041410081835,0xcb4041410081835,0x98041410081835,0xc041c10081835,0xc041440dc081835,0xc0414dc081835,0xc80041440081835,0xc800414081835,0xc24041440100835,0xc240414100835]
set_option maxHeartbeats 0 in
theorem cap_l_8_10 : LevelM cap_T cap_d_8_10 := capStep cap_l_7 (decHints cap_H 112 [0xb4ba5f7b890dfb9f,0xa311ef4b13bf95fa,0x2fbb3bf12bc9f3cf,0x1b311ef36f1197f6,0x7ba7f4b4b1b311ef,0x3bf3cf4b890dfb7f,0x11efa5f7b7bc7f7b,0xa5f12b17b7bd7f93,0xb8b450df1ab44feb,0xefd9fab2b9311efa,0xefcb2b1b9f2b4211,0xfb7f7ba7f82b4211,0xf2b4b0e2b14cf13b,0xc7dfd7f2b2bcbe7,0xbbbc4b2bb5f2b1bc,0x1c4cf46f87fbc44f,0xe9fbc44fbbc7fc9f,0x4f1dbbbbbc9311ef,46330]) (by decide +kernel)
def cap_d_8_11 : List EntM := decD cap_WS 256 8 [0x300c041c10081925,0x440c041c10081925,0xc280414100ad5,0xc041c2c0975,0xc041c100975,0xc280414100979,0xc041c100979,0xc0415e8084c1a,0xc04141008b819,0xc041440105c1a,0xc54141009501a,0xc041c5808d01a,0xc041c2c08d01a,0xc04144008d01a,0x30041c2c08781a]
set_option maxHeartbeats 0 in
theorem cap_l_8_11 : LevelM cap_T cap_d_8_11 := capStep cap_l_7 (decHints cap_H 96 [0x706df922df922df,0xb1d311efc311ef51,0x2a0dfab16e02501d,0x2e0ab1ab18b3bf9f,0x2a0df0af17e08b3b,0xf10af10e08b3b1af,0xef2af108b3b2e00a,0xfc0141d311efc311,0xb2afb90dfeb17e0a,0xb2e0eb1eb10e08b3,0x4d14d2e14d1518b3,0xb97fe63df19c2bf8,0xb5f2b02]) (by decide +kernel)
def cap_d_8_12 : List EntM := decD cap_WS 256 8 [0xc0542d808cc1a,0xc041c2c08cc1a,0xc041c2d1c081a,0xc041d1858081a,0xc041410f40819,0xc2805024c081a,0xc28041d9c081a,0xc28050650081a,0x41c40a02c081a,0x41ca02c081a,0x41c3c402c081a,0x41cbc2c081a,0x41c3c382c081a,0x44041ca82c081a,0x28043c142c081a]
set_option maxHeartbeats 0 in
theorem cap_l_8_12 : LevelM cap_T cap_d_8_12 := capStep cap_l_7 (decHints cap_H 29 [0x1010e0101018b8b,0x3b1cf15f11f815f0,0xc3b3b5f0df7c7c3b,0x963df1e7]) (by decide +kernel)
def cap_d_8_13 : List EntM := decD cap_WS 256 8 [0xc055c142c081a,0x41cc43c2c081a,0x28041c3c2c081a,0x9c041c3c2c081a,0x80041c3c2c081a,0x144041c3c2c081a,0x30041c3c2c081a,0x44041c3c2c081a,0xc041cc42c081a,0xc041d5c2c081a,0xcec041c2c081a,0xd08041c2c081a,0xd34041c2c081a,0xd48041c2c081a,0xcb4041c2c081a]
set_option maxHeartbeats 0 in
theorem cap_l_8_13 : LevelM cap_T cap_d_8_13 := capStep cap_l_7 (decHints cap_H 11 [0x3df706dfaa5df0e0,0xc623df529df1e058,13047]) (by decide +kernel)
def cap_d_8_14 : List EntM := decD cap_WS 256 8 [0xdec041c2c081a,0xd44041c2c081a,0xc28041e54081a,0xc64055960081a,0x1a028041560081a,0xc28041cfc081a,0xc28041e58081a,0xc0415c010081a,0xc0415c410081a,0x41c40a010081a,0xb40414a010081a,0x41c3c4010081a,0xc041de810081a,0xb61c041410081a,0xc041edc10081a]
set_option maxHeartbeats 0 in
theorem cap_l_8_14 : LevelM cap_T cap_d_8_14 := capStep cap_l_7 (decHints cap_H 19 [0xdf0e03af0e0706df,0xf7041f7b95f7c501,0xf3be311ef623dfd9,145]) (by decide +kernel)
def cap_d_8_15 : List EntM := decD cap_WS 256 8 [0x41c3d1810081a,0xa4041c3c10081a,0x9c041c3c10081a,0xdf0041c10081a,0xee0041c10081a,0xcb4041c10081a,0xee4041c10081a,0xc04144230081a,0xc9c041c40081a,0xc9c041c38081a,0xe40c9c041c081a,0x500c9c041c081a,0xe40c80041c081a,0x300c28041c2c1a,0x44041c148c101a]
set_option maxHeartbeats 0 in
theorem cap_l_8_15 : LevelM cap_T cap_d_8_15 := capStep cap_l_7 (decHints cap_H 37 [0xf0aa5df003b6df00,0x7fcb2b0042f700f3,0xf77f2b037df68fe,0x7faa5df20f037df2,0x2df3bf7faa5df7cf,0xf38d5df7c7cf7f43,41645]) (by decide +kernel)
def cap_d_8_16 : List EntM := decD cap_WS 256 8 [0x44041c8c101a,0xc2404141008b9,0xc04141008b9,0xc047014100a5e,0xc24041440105e,0xc2414100952,0xc04147c104809,0xc24041c10e80a,0xc2404147c5809,0xc24041410f409,0xc041410f409,0xc28041da42c0a,0xc24041c402c0a,0xc24041c382c0a,0x300c24041c2c0a]
set_option maxHeartbeats 0 in
theorem cap_l_8_16 : LevelM cap_T cap_d_8_16 := capStep cap_l_7 (decHints cap_H 158 [0x88f1022439df78b2,0x4d14d1bb4d5b40df,0x311df1bb1e4f54d2,0x556f4bf1bb10d211,0x1fb11bb1255b40df,0xffb250d1b40df1bb,0x2fb4e513fe9fe63d,0xd0f0e0b50b73f83f,0xb66f40b0bbbbe4f,0x27fd4f99cdbf21e,0x970df3b8df0970df,0x1ef0440a0e03b8df,0xb8df00f4f15f0f31,0xf05d0e0115f11f13,0xb8bf01bb1d11dfd0,0x1bb10d5d15f15ff,0x5ffb1010d11f5d11,0x3df15ffb0101bb11,0x2cf3b20f68ff9f07,0x3b20f963df20fd6f,0x35f20f25f]) (by decide +kernel)
def cap_d_8_17 : List EntM := decD cap_WS 256 8 [0xe40c24041c2c0a,0x500c24041c2c0a,0xe609c041c2c0a,0xc24041c38c00a,0x500c24041cc00a,0xc240415541009,0xc0474147c1009,0xc24041c7c1009,0xc28041da8100a,0xc28041da4100a,0xc240415c0100a,0xc240415c4100a,0x24041440a0100a,0xc24041c40100a,0xc24041d64100a]
set_option maxHeartbeats 0 in
theorem cap_l_8_17 : LevelM cap_T cap_d_8_17 := capStep cap_l_7 (decHints cap_H 85 [0x2ff7f7c0df62ff7f,0x50df16faa5df19f6,0x80df3b39f55fe6f3,0x3d0f3b30e1bb03b4,0xfe80df0098f70fcc,0xb0bb0e70f0e8f078,0x11f0e059f3b70f1b,0xe1c01c1c000b1c,0xf073df2af073df0e,0xdc0df801df1b01a,0xdfec0df601df01b0,0xdfebf87f273b270,0xfa9f933f44f79045,101]) (by decide +kernel)
def cap_d_8_18 : List EntM := decD cap_WS 256 8 [0xc24041d68100a,0x24041cbc100a,0x24041c3c38100a,0xcb52c0414100a,0xcec041c70100a,0xd08041c70100a,0xc06e81d18100a,0x2405c81c3c100a,0x5024041c3c100a,0xc24041dcc100a,0xcec04f01c100a,0xd0804f01c100a,0xc256c041c100a,0x1140c24041c100a,0xe40c24041c100a]
set_option maxHeartbeats 0 in
theorem cap_l_8_18 : LevelM cap_T cap_d_8_18 := capStep cap_l_7 (decHints cap_H 42 [0x3b2745f67f9860df,0x4f27550df79f3b27,0xcf003f04f3b047f3,0x62ff7f0cf62ff7f5,0xdf062ff7f0ad0df,0x6f02b9df57f62fbd,0x9bf62f0f7fb]) (by decide +kernel)
def cap_d_8_19 : List EntM := decD cap_WS 256 8 [0x1700c24041c100a,0xd2ca4041c100a,0xe609c041c100a,0xc88241c100a,0xc882414380a,0xc24041c8c12,0x300c24041c3812]
set_option maxHeartbeats 0 in
theorem cap_l_8_19 : LevelM cap_T cap_d_8_19 := capStep cap_l_7 (decHints cap_H 38 [0xf0aa5dfe3fbbf62f,0x229f3b77273d5206,0x273d49f07f40e215,0xdf0c5dff6f3b2727,0x75fa3f0b762b]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8 : List EntM := ((((cap_d_8_0 ++ cap_d_8_1) ++ (cap_d_8_2 ++ (cap_d_8_3 ++ cap_d_8_4))) ++ ((cap_d_8_5 ++ cap_d_8_6) ++ (cap_d_8_7 ++ (cap_d_8_8 ++ cap_d_8_9)))) ++ (((cap_d_8_10 ++ cap_d_8_11) ++ (cap_d_8_12 ++ (cap_d_8_13 ++ cap_d_8_14))) ++ ((cap_d_8_15 ++ cap_d_8_16) ++ (cap_d_8_17 ++ (cap_d_8_18 ++ cap_d_8_19)))))
set_option maxRecDepth 16384 in
theorem cap_l_8 : LevelM cap_T cap_d_8 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_8_0 cap_l_8_1) (LevelM_append cap_l_8_2 (LevelM_append cap_l_8_3 cap_l_8_4))) (LevelM_append (LevelM_append cap_l_8_5 cap_l_8_6) (LevelM_append cap_l_8_7 (LevelM_append cap_l_8_8 cap_l_8_9)))) (LevelM_append (LevelM_append (LevelM_append cap_l_8_10 cap_l_8_11) (LevelM_append cap_l_8_12 (LevelM_append cap_l_8_13 cap_l_8_14))) (LevelM_append (LevelM_append cap_l_8_15 cap_l_8_16) (LevelM_append cap_l_8_17 (LevelM_append cap_l_8_18 cap_l_8_19)))))
def cap_d_9_0 : List EntM := decD cap_WS 256 9 [0xc280414100819d5,0xc280414100819d9,0xc041410089021,0xc04141008d821,0xc041410094c21,0xc041410089421,0xc041410084c1821,0xc04141008841821,0xc04141058081821,0x300c041410081821,0xc041c10081821,0xc24041410084c21,0xc041410084c21,0xc24041410088421,0xc041410088421]
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM cap_T cap_d_9_0 := capStep cap_l_8 (decHints cap_H 520 [0xbcc40b5cdb5c55c,0xb8db9e11effc11ef,0x2c5c2c541f0b32f0,0xf94f05b2c4af2c5b,0xccd0fae11effc11e,0x406b06b6a5b004f,0x6e8f01e640e63060,0xb13f014430e66d0e,0xb01011e4043356d1,0x8460f06b066b631,0xe600e649f0e63060,0xf83f010e430e6bd0,0xf440bb433bdbd10,0x64e063301010e46,0xe600e600e600e60,0xe400330ead0e0440,0x406b06b6331e01,0xe640e6b8f0e6306,0xf273f0144e0f0e60,0x3301011e404332e0,0x106468651df14d05,0x114d44d410e44d40,0x3f4d11efa140f100,0x10e061610e019c2,0xa180f14101010e01,0x880161df10e09c0,0x40e0bb41e064604,0xa16c16c0114f104,0x3a3a0b1fa21482f0,0x96f0a063633a3a3a,0x3e0a9a1ba0141f0f,0xe083f0e013f3e02b,0x9eb23f0073f0e094,0xe0eb7990e096f70e,0xb44a91dfbb4d0993,0xdbb4d140f1b00bbb,0xf25f4d11efa3004,0x14d24d141bb4d54,0xd4f5b91dfbbe6fbb,0xbb1bb10d24c6f141,0x23140f51b1d11df0,0x5fd6f14d11ef44bf,0x41414bb125540f53,0xbb00b00250d140f1,0xa30e01d0180f1b4,0xf1d0e020e010580f,0x69f01000b055f0eb,0xf23180f51b141bb1,0x25580f599f00b188,0x2501010b10b101]) (by decide +kernel)
def cap_d_9_1 : List EntM := decD cap_WS 256 9 [0xc041410085c21,0xc24041410087821,0xc041410087821,0xc041410480821,0xc24041410580821,0xc041410580821,0xc041410c00821,0xc24041410680821,0xc041410680821,0xc04147c100821,0xc24041438100821,0xc041438100821,0xc04158c100821,0xc240414a8100821,0xc0414a8100821]
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM cap_T cap_d_9_1 := capStep cap_l_8 (decHints cap_H 648 [0xb6d006b06b006b6b,0x6f01d540bbb56b06,0x56d591b6d1b8bf07,0xd1b65f050b556f23,0xd1b033f45f256d56,0x3b06d1b0201b0b26,0xe390f1b00334330b,0xba1f3b590f3b001,0x5bd0df301e33b3b3,0x343e33b3b0b3b79f,0xb590f31b359f01e,0xb5d3590f547f3b5,0x6b02e33b50e30b5,0xb051f6b00f91df6b,0x7f055fb6fd4f6b6,0x821df29f79f1e51f,0x1dec0df49bfbb19f,0xf651f91b51f51f00,0xf057ff4fcbf3ad0d,0xf051f09f05f51f51,0x1dfbb0051f51f0bb,0xd9fbb001a1df402a,0x6c08f1b033f6c0bb,0x2f00a30e0bb0108f,0xd01d00bb0bb016c8,0xfbbd8fbb0057f005,0x486f00a6f403a1d,0x14bb1a5fbbbb10d,0x6c1b10d5d0e6c24f,0x16c410066fbb316c,0xe46b06c6c01014bb,0xccbb16b040044000,0x10f34f01a3f41e7f,0xb100bb10da1fbdbd,0xbb15bfcc31bdcc1,0x10f010167f41bd41,0xf3344da1df33b0bd,0x333b2c1f3b97fe9,0xb000e31dbfc1f31b,0xdf3cc3d0f3b141b,0x416f0df30105f238,0xf412cf3310e343b1,0xe32c1f2a9f3b1b5,0x16bfc1f331b10131,0xc1f0e313b14414bb,0xea1df0e0f91df6b0,0xb447c0df1e46b044,0xb0bc80df0b95f00,0x4001d4e40a6f4d0f,0xb445f0df344641b,0xf4400e4d0f0b0ac0,0x44dc0bfd4cf4d11e,0x91b401d97f4a3fdc,0x477f34004a7fdc44,0xe4b6fdcdcacdc70f,0x4c9fdc487fdc4401,0x501dfc7f0b4d11ef,0x5f3e444f0b0bfd0b,0x31e491b44041d44b,0xd0b5dacfd0b44d7f,0xad2e01d070f1ae0f,0xd0e0bb0601df3b0e,0x30e01b070f1ad101,0x392f0e0acadad5e0,0x1b014330261f02bf,0xf9d11ef2e030161f,0xc0bbf092f092f361,0x92f0100801df300a,0x23af013cf331ac13,0xac10141310e3261f,0x11ef00161f31b131,0x61f339d]) (by decide +kernel)
def cap_d_9_2 : List EntM := decD cap_WS 256 9 [0xc047414100821,0xc041c14100821,0xc04d414100821,0xd980414100821,0x300c240414100821,0x500c240414100821,0x17c0c0414100821,0x300c0414100821,0x500c0414100821,0x10c0c0414100821,0xc24041c100821,0xc041c100821,0xc041c1410081861,0xc28041410081861,0xc54041410081861]
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM cap_T cap_d_9_2 := capStep cap_l_8 (decHints cap_H 525 [0x3d11ef0ea1df2e0,0xf1e087fc6f0e037f,0xf9f3b0e37f00dc0d,0x37f37f00bb0086f0,0x92f0601b4e01af3b,0x6fce037f3b0092f3,0xb9f3b0e999f0c7fd,0x90075f0bb0e024f0,0xe03af0e090b7f3b9,0x99002af31e091b1,0xaf0b00f8f1e044ae,0x2e01e40098f0b0b5,0xb0030e000f1b00f,0x6b33006b06b05af,0x32e0f239f02ac230,0xe0f205d33311df0e,0xb3030033023340e3,0x3d0fae0f33e0f31,0xba0da45fa2cd27fa,0x9a1ba01da601df4b,0x401e40a0e4f2aa3a,0x680dfa0b18f421df,0xb01da70f467fa0e4,0x11df4aa3400f00f1,0xf033006b06b00402,0xdf069fc9f0d8d11e,0xa7bf3ba30efbf521,0xb0da3fbf0d00df4f,0x3001d3b030fbf4ab,0x1df29f2631b3fbfa,0xa02a33f9fad0fa82,0xd26cfb9f244f2f4f,0xbb2a3cd298f0d32c,0xcd230a1d2a3cd24a,0xe409facd29cd1b2,0x7f0b1e404a341afa,0x8f4a30b18f0ba8fb,0x41d4a318f0b5e4c,0xe05d0dbe0441b4a3,0xd1e00cf0a30ea2f0,0xf2e01cf0bb0a35d0,0x1df3e01b0a39d11e,0xf00e94cf25f3e0fa,0xf0990e027f3b0065,0x997e0421df3b0034,0x95f007f0e039f0,0x9501df35f521df09,0x905cff6f6cf47f0e,0xf021df099a8fa9f9,0x5f2b180e2b1990ab,0xb1231dfeb4ebebc,0x12b2bcb02fbe11ef,0xcf0bcb8d7cf0b2b8,0x5c185c57bcbaccb8,0xef0b0bdc40b167df,0xcf1815c18bdf9e11,0xfd9d9d89d9d7b0b8,0x19d8cf0bfd7cfdc4,0xa0fde11efce11ef8,31660]) (by decide +kernel)
def cap_d_9_3 : List EntM := decD cap_WS 256 9 [0x300c041410081861,0x440c041410081861,0xc041c10081861,0xc240414100861,0xc04144010081835,0xc041410081835,0xc28041410081925,0x300c041410081925,0x440c041410081925,0xc041c10081925,0xc0414100979,0xc041c2c081892,0xc041c106c0892,0xc28047014100892,0xc041c70100892]
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM cap_T cap_d_9_3 := capStep cap_l_8 (decHints cap_H 342 [0xdc49cf18fdf187b2,0xee11efacfcbe21df,0x7b7b181b1ffe11ef,0xd7b87bdf9df27b0b,0xd7b0b7bbcfdc4edf,0xf11ef7b1cb8171ff,0xebae2b21f1f11ef0,0xbeb6af1eeb2b2beb,0xdf0b0b02f0b0e2be,0x21df0b4e2bacfe21,0xf0bf21dfb21dfcbd,0xb6af231df0bce4bc,0xe49cf0bdc0b0bfd0,0xb5dacdc70ffd0b6,0xdf2b841df1dcacfd,0xdf141df19bc5ff31,0xb17bbc7af119bc41,0x9ba41df2e11ef0e9,0xdfdcfbcccf0c7af1,0x1df17be31df4bd31,0xc2b1941df9b1183,0x641df7b4b241dfbc,0xf1e19b1931dfc5f1,0xb9b17b1d41df341d,0x7b4becfbcccf0c19,0xb41df9b12e11ef11,0xb7bbc0c10c19b9b1,0x62c2cdb2c18b2fd,0x1ef5e11ef0bdd02c,0xaa3a18aa301816e1,0x1efe41df0dddd6dd,0xeca430dfa0181ee1,0xecec3ec18ecdf9df,0xbafcf0dddd6eddd,0x1ef0f11ef013813a,0xdd5e02bce021f2f1,0x41df70b430df2b10,0x2b12b103f11ef0e,0x1010e04010fcf72e,0xdf5a0df451df0141,0x1014141017b4b351,0x7c1671df0e17b4b0,0x310df07c0e08af00,0x7df8afa67df8af55,0x56dfc5f1e078afa6,0x5f1bb1df107d7dfe,0xe06007c5f00c]) (by decide +kernel)
def cap_d_9_4 : List EntM := decD cap_WS 256 9 [0xc04f01c100892,0xc24041c100892,0xc28041c100818da,0xc24041c1008da,0xc28041c1008194e,0xc28041c10081a66,0xc280470141009f6,0xdac04141009f6,0xc041c2c081896,0xc041c106c0896,0xc28047014100896,0xc041c70100896,0xc04f01c100896,0xc24041c100896,0xc64041410084c1a]
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM cap_T cap_d_9_4 := capStep cap_l_8 (decHints cap_H 121 [0x1c52e0771c1df0af,0x3f2e070575500f91,0x560fec2dfd81df11,0xceb7793f9000a1df,0xe0760f60f060f09,0x54f014af54f0183f,0x2f555b54afcc02c0,0xdf10011f51df12cc,0xdf50ec9df3e0771,0xdf011062e0dd2031,0xaf71e060dd0e0cb1,0x251e0dd002c1df00,0xf2e0dd00229001c7,0x210073]) (by decide +kernel)
def cap_d_9_5 : List EntM := decD cap_WS 256 9 [0x41c3c10084c1a,0xc04f01c10084c1a,0xc24041c10084c1a,0xc54041c10084c1a,0xc64041c10084c1a,0xc041c1438084c1a,0xc54041438084c1a,0xc041c38084c1a,0x500c041c084c1a,0xc28041c14104c1a,0xc28041c104c1a,0xc041c100a681a,0xc041c2c08841a,0x41c3c1008841a,0xc041c100a6c1a]
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM cap_T cap_d_9_5 := capStep cap_l_8 (decHints cap_H 124 [0x4b224b1e2720207,0x23f0100f052154f,0xf2a0f105a0f12d01,0x51dffc2df211966d,0xdf0e5966df55a0f5,0x722b2bab966df966,0xd590df4b22b270e2,0xdf295531f1d7adf2,0x8af3e021522b590,0x9af1e02512150e10,0xd2d8b1871df0e100,0x274b209af0e012f2,0x50e12e02d12f2d0e,0x22d2d21]) (by decide +kernel)
def cap_d_9_6 : List EntM := decD cap_WS 256 9 [0xc041c1009801a,0xc0414100aec1a,0xc0414100af01a,0xc0414100a5c1a,0xc04141058085c1a,0xc053810085c1a,0xc041c10085c1a,0x300c0414105c1a,0xc0414100af41a,0xc04141009501a,0xc04145808d01a,0xc05f8141008d01a,0xc041c141008d01a,0xc05f81008d01a,0xc041c1008d01a]
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM cap_T cap_d_9_6 := capStep cap_l_8 (decHints cap_H 245 [0x2d2150e109af2d00,0x505060012f2d52d1,0xe52361b00518851,0x4af0e06c99df2fb,0x506502361b1e0810,0x5c91dfc2f5814df0,0x1b5361b00518143f,0x381df10c2f02551b,0x82fc99df751df01,0x251b1b0b500c2f3e,0x92b1008af4e021b0,0x23202a200250b255,0x5108f5c99df05062,0x506552311b005188,0x885143fe91df59c0,0x51b1b531151b0051,0xc2efb4851df2fb1e,0x51dffc18bbdf0fb4,0x2b0cbfbaaf50ffbb,0xd0190fbfb50f50f5,0x2b0e505052fbaaf2,0xfb5550f2b520e52b,0x52550e951505012b,0x22ba51df52b]) (by decide +kernel)
def cap_d_9_7 : List EntM := decD cap_WS 256 9 [0xc0414100af81a,0xc041c1009fc1a,0xc041c2c08781a,0x30041c141008781a,0x305404141008781a,0x30041c1008781a,0xc041c1009841a,0xc041c1009881a,0x414106808cc1a,0x414a81008cc1a,0xc0470141008cc1a,0xc0540141008cc1a,0xc041c141008cc1a,0x3004141008cc1a,0xc05401008cc1a]
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM cap_T cap_d_9_7 := capStep cap_l_8 (decHints cap_H 175 [0x311b00518192f506,0x109af2d00551b1b5,0xf2d52d0b2d25592b,0x4b143f3b3b010012,0xe7cc51df971df7c,0xffc9df327bfcbdf,0xcbdf543f5fcbdf2a,0x159af0172c51df5f,0x22b4b252b25597,0x22d2d25592b109af,0x43f814dff0f064f0,0xf28f2d2f8289f0e2,0x814df92f7b3e2328,0x4f0230f2253f243f,0xdf01054f62e236,0xd901227b85f527bf,0x3543f5fc9df227b2,0x52255fc9dffc9df,0x21e50b543f5814df,0x22d51df20e585f]) (by decide +kernel)
def cap_d_9_8 : List EntM := decD cap_WS 256 9 [0xc041c1008cc1a,0xc0414100afc1a,0xc041c1410e8081a,0xc28041410e8081a,0xc54041410e8081a,0xc041c10e8081a,0xc2804141270081a,0xc041c14111c081a,0xc540414111c081a,0xc041c111c081a,0xc04141300081a,0xc041440106c081a,0xcc80414106c081a,0xd340414106c081a,0xca40414106c081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM cap_T cap_d_9_8 := capStep cap_l_8 (decHints cap_H 152 [0xe592b143f59af01,0x622e51df2550b99,0x50f2351b1e0810e,0x1aa7df028f252d0,0xefdb61b2cbdf3106,0xf011a0f09c1b2411,0x2b079c10a1df310d,0x760fab77d81df907,0x1b31060112f061b9,0x172eb2dd011a0f02,0x67f51df7029072b,0x3001812265ed2dd,0x616a69df22ed1bed,0x450c2f931df30e0,0x8fc2f0554afe56df,0x9c6c60f00]) (by decide +kernel)
def cap_d_9_9 : List EntM := decD cap_WS 256 9 [0xc28041c106c081a,0x440c041c106c081a,0x41c3c1058081a,0xc28041c1058081a,0xc80041c58081a,0xc05024c081a,0xc2804159c081a,0xc041d9c081a,0xc050650081a,0x41c3c102c081a,0xc28041c102c081a,0xc041c14402c081a,0xc041c402c081a,0xc041c14382c081a,0xc041c382c081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_9 : LevelM cap_T cap_d_9_9 := capStep cap_l_8 (decHints cap_H 184 [0x9af78af0995a67df,0x681df23e021f02ed,0xd30dfb81df24b74b,0xf1590df0b1dfcb00,0xaf2b172fab60f138,0xd30dfcb061dfcb9a,0x1dfb00df0e0119e0,0xdf1e01e1fcfc26,0xdf361df042cdbfcb,0x9e0afc01db1fbf30,0xdf361dfc30dfab1,0x2e0ab1ab10e08bd3,0xe04b8b9e08bc30df,0xbfcfc461df6a0df0,0xcfc2e0fc64ffc4b8,0x61df4b681df24e0f,0x4b7cc81df24b79,0x51b1df071df4b82f,0x12b182f38f1590df,0xf01abebb31df4b3b,0x91df8b68f1ab5a1d,0x561dfa71df20fab2,0xdf761df8b661df7c,0x4b3b0101c31dfa31,0x20f156a1df01abeb,0x82f02bab2391df8b,0x2b861df7c2b2b20f,614879]) (by decide +kernel)
def cap_d_9_10 : List EntM := decD cap_WS 256 9 [0xc041ca82c081a,0x43c142c081a,0xc28041c142c081a,0xc9c041c142c081a,0xc80041c142c081a,0x300c041c142c081a,0x440c041c142c081a,0xc2804142c081a,0x41c3c2c081a,0xc041c3c2c081a,0xc28041c2c081a,0xc9c041c2c081a,0xc80041c2c081a,0xc041c2c081a,0x300c041c2c081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_10 : LevelM cap_T cap_d_9_10 := capStep cap_l_8 (decHints cap_H 201 [0x117c471df192f1e0,0xa61df00b71df153f,0x7c0050f04ba1f9e0,0xc0e0b61dfc90df4b,0x4b7c2e04ba1fa1f7,0xdfab0b61df014c01,0x12b4b0fbfb01356,0xdf014b0112f4b0fb,0x21f0c61df4b01a61,0xb1dbfb4c4c014cdb,0x61df4b9e08b7c01d,0x1dfc90dfd61df7c7,0xf7cf61df4b4b7ce6,0x7c471df7c5e0171d,0xdf7c4b7c4b1271df,0xf371df7cbaf00c71,0xf4c590df014c4a1d,0xc4ca71df1791df20,0xab60f8b7ce61df04,0xc291df0aa1df014c,0xdfab1a71dfa51df4,0x1df04c4c491df356,0x14cab60f8b7c8bf6,0x691df92ba51df2b0,0x19e02b7c071df04c,0xb1ab18b7c4c20fab,0xa1df8b7c8b7c2e0a,0xcc51df791df8b017,0xb0471df271df8b17,0x8b20f8]) (by decide +kernel)
def cap_d_9_11 : List EntM := decD cap_WS 256 9 [0xe40c041c2c081a,0x500c041c2c081a,0x440c041c2c081a,0xc041e54081a,0xc6404141200081a,0xdb0041600081a,0xc6428041560081a,0xc28041560081a,0xc041d60081a,0x44041c141068081a,0x44041c1068081a,0x4404143868081a,0xc041c3868081a,0xc280414fc081a,0x10c0c280414fc081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_11 : LevelM cap_T cap_d_9_11 := capStep cap_l_8 (decHints cap_H 169 [0xb4bab018a1dfab7c,0x4b4bd2f7c1491df8,0x19a1dfab78b20f0,0xd2f71591df2b4b2b,0xed4c8b2b20f04b4b,0x8b10e8be51df8b01,0x7c20f0571df371df,0xdf1a0dfab19e021f,0xab1ab10e08b7cd71,0x5db60f2108b7c2e0,0x5c5c1dd2df5a14df,0x14cdbf71dfe71df,0x8b3b01db1fb4c4c,0xe08b3b4c20fab19e,0xdf8b3b2e0ab1ab10,0xed264f71f8b37891,0xb8b9722991df7272,0xf2dd9df4b22cc222,0xb2bab3e25eb2eb28,0x17f081df0117f222,0xbaf31fafc01db1fb,93]) (by decide +kernel)
def cap_d_9_12 : List EntM := decD cap_WS 256 9 [0xc041cfc081a,0xc041e58081a,0x300c041d2810081a,0x440c041d2810081a,0x41440a010081a,0xc0416484010081a,0xc2404144010081a,0xc2804144010081a,0xcb404144010081a,0xc041c4010081a,0xc0415e810081a,0xc5404170410081a,0x41c14bc10081a,0x280414bc10081a,0x540414bc10081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_12 : LevelM cap_T cap_d_9_12 := capStep cap_l_8 (decHints cap_H 230 [0x81dfe90dfab18e0,0xab1ab10e08bd30df,0xab18e08bd30df2e0,0xe08b7c181df3a0df,0xdf8b7c2e0ab1ab10,0x2dfe41df012ddec2,0x17df9dfa14dfddec,0xf3b34bc5ffcf21f0,0x81df5d4b7b4b4b1d,0xac4b4b7b4b270df4,0x277481df5d4bcb4b,0xfe31dfd31df581df,0xf141df4b3b0101c5,0xbc00f06bbc5f921d,0x281df1b010751df,0xc968df14f341df13,0xcecf5bdb11b91dbb,0x4b581dfbc38f1dbb,0xb5b1df01eb91fdcf,0xb2b0ab08b450df1a,0x481df38f9ab2b2ba,0xdccf7af681df8b77,0x50f551dfa90df069,0x808cb9d80781df10,0xc4f11ef4f11efa31,0xf7d09d1b0a90dfb,0x3b273b7477531dfa,0x273737784b3b0e2b,0xf31f5b4231f3b23b,0x5b385c0e231f18fd,0x3b289f3b7d43b3b2,0xa0f23b7d389d]) (by decide +kernel)
def cap_d_9_13 : List EntM := decD cap_WS 256 9 [0x41cbc10081a,0xc041c148c10081a,0xc0708148c10081a,0xc5404148c10081a,0x4404148c10081a,0xc041c8c10081a,0xc04170c10081a,0xc6404143810081a,0x41c3c3810081a,0xc54041c3810081a,0xc64041c3810081a,0x300c041c3810081a,0x1200c041c3810081a,0x440c041c3810081a,0xdac04155810081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_13 : LevelM cap_T cap_d_9_13 := capStep cap_l_8 (decHints cap_H 166 [0x20e72b2b8b1df7e7,0xe70e2b861df2b772,0x7117370100e13b22,0xf7d021b18fdf3b3,0x891df0e2ed187dfa,0x9df1e2187df991df,0x7189f22dd9df1bdd,0xab2b10e722ab1201,0x215ed20622e72907,0x221b882380122812,0x8cfac3b819118bdf,0xfcb4b29b1df07f0f,0x77cbcb961df2550d,0x1dfcbcb20681dfcb,0x3b0781df90b02fb2,0xab9ab02f7cf0ba0f,0x772d21dfcba0f3b0,0xbaf0ab7abe21df2b,0xdf9df220b8bf21df,0x4f4afbcf21f2b27]) (by decide +kernel)
def cap_d_9_14 : List EntM := decD cap_WS 256 9 [0xc64055810081a,0x44041ca810081a,0xc2805001410081a,0xc2806741410081a,0xc2807101410081a,0xc2806781410081a,0xc28053c1410081a,0xc041d181410081a,0xc05181410081a,0x41cc43c1410081a,0x28041c3c1410081a,0x144041c3c1410081a,0x30041c3c1410081a,0x44041c3c1410081a,0x28043c1410081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_14 : LevelM cap_T cap_d_9_14 := capStep cap_l_8 (decHints cap_H 127 [0xed20e71df2da0f95,0x953fa61df72292f2,0xfdb82f01b2f01db2,0xb2f1db01b2f2411e,0xf01db8bbdf01db01,0xb01fb0061df001b2,0xf2bfb0fb06eb60fc,0xb80fb02bfb182b50,0xe2cdffb02b082bf,0x2b61df24b12fa31,0x21f020bedf74b022,0x274b03024b12f022,0x231f31f03231f020,0x5b3025bac0e25b]) (by decide +kernel)
def cap_d_9_15 : List EntM := decD cap_WS 256 9 [0x4404c41410081a,0xc2805041410081a,0xc041d5c1410081a,0xc055c1410081a,0x440c05401410081a,0xcec041c1410081a,0xe04041c1410081a,0xd08041c1410081a,0xcc8041c1410081a,0xd48041c1410081a,0xc9c041c1410081a,0xc88041c1410081a,0xd44041c1410081a,0xf80c041c1410081a,0x4430041c1410081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_15 : LevelM cap_T cap_d_9_15 := capStep cap_l_8 (decHints cap_H 152 [0x30f221b5e2cb2ed3,0xb0564f05db31f31f,0xed20620201c61df5,0x300e202012812152,0xf02302271f21b002,0xb1b01102cbb1df21,0xf01c97df1ab0301,0x9df0eccb1df30fb1,0xb03022010bedf1ec,0x10bedf4b2055011a,0x356df1ab0305570,0x3b1ab3b4b02bfb01,0x10bedf4b3023b01,0x15b018b021f30227,0x9dd9df2328b12f0]) (by decide +kernel)
def cap_d_9_16 : List EntM := decD cap_WS 256 9 [0xc2807141410081a,0xc28067c1410081a,0xf18ec041410081a,0xde4041410081a,0xde0c8041410081a,0xf1cc8041410081a,0xf20041410081a,0xf2534041410081a,0xf28041410081a,0xf2c041410081a,0xfa80041410081a,0xf3148041410081a,0x3148041410081a,0xf34041410081a,0xf38041410081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_16 : LevelM cap_T cap_d_9_16 := capStep cap_l_8 (decHints cap_H 141 [0xbdf01b2f1db1e7df,0x2add2112c001db8b,0x261b018130220206,0x65151150f0a4f120,0xf12301811b855050,0x2301811b055065f3,0xb50f50f850f55065,0x9df543f523018111,0xf53350bedf4b22dd,0x60e5221f20b0e543,0x353f015c811b8550,0xdf28f811b0550652,0x232010be]) (by decide +kernel)
def cap_d_9_17 : List EntM := decD cap_WS 256 9 [0xdf028041410081a,0xf3c28041410081a,0xcb428041410081a,0x34028041410081a,0x1a028041410081a,0x65a028041410081a,0xf4428041410081a,0x1140c28041410081a,0x1200c28041410081a,0x3480c28041410081a,0xdf0041410081a,0xf4c041410081a,0xd2ca4041410081a,0xcb4a4041410081a,0xf50041410081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_17 : LevelM cap_T cap_d_9_17 := capStep cap_l_8 (decHints cap_H 106 [0x284f5bdbdbe3f36f,0x25b33b285c0e25b4,0x71df5b302ac1e203,0xb05df7df5db31f2f,0xdba5db9dbdf131f5,0xdf0610fdbdb01b1b,0x6fcc5b301809cd81,0xf5b0018122062dd4,0xdf08f03f0e108f60,0x62d3f4b1fbfbab1,0x1b0128281fb23822,10273]) (by decide +kernel)
def cap_d_9_18 : List EntM := decD cap_WS 256 9 [0xf5488041410081a,0xcb4041410081a,0xf58041410081a,0xc65b0041410081a,0xf80db0041410081a,0xf5c041410081a,0xf6054041410081a,0x3640c54041410081a,0xf68041410081a,0x300c64041410081a,0x500c64041410081a,0xf80c64041410081a,0xc88281410081a,0xc54881410081a,0xc28050010081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_18 : LevelM cap_T cap_d_9_18 := capStep cap_l_8 (decHints cap_H 148 [0xbc38f06bc60f113b,0x33881df0880db0fb,0xb0181206252f42fa,0xc3b8db81fdb5b885,0x6241f8db5bdb32fa,0x220211b018123020,0x221ba0f0021ba0f,0xb5b005b018122062,0xa1f3b2fd2f103398,0x522ed5b05b5b28b8,0xf35b11db3b5b1db2,0xdf3bcba2ddf11ead,0x17ddfadf0e13b851,0xb1b9061b30e1a0f1,0x5b301b2f41261df1]) (by decide +kernel)
def cap_d_9_19 : List EntM := decD cap_WS 256 9 [0xc28041c7010081a,0x300c041c7010081a,0x440c041c7010081a,0xc28053c10081a,0xc076c10081a,0xc041d1810081a,0xc053810081a,0xc05f810081a,0x41cc43c10081a,0x5c81c3c10081a,0x41c3c10081a,0x28041c3c10081a,0x80041c3c10081a,0x144041c3c10081a,0x30041c3c10081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_19 : LevelM cap_T cap_d_9_19 := capStep cap_l_8 (decHints cap_H 232 [0x2f1b361df154fc5f,0x4f0138b2154f701b,0x901521f0171b8b15,0xe02501b2fdb1db55,0x1e10e020e50e0118,0xdb1df0160f251e0,0x4c904c02b52b4ceb,0xf4c8b7ab02b20f2b,0xb58e0e2cdfa81d,0x21b1b0e0251b1b0e,0x2b58e01b1b1e00b,0xe2b50e020e50050f,0x2277cb2077251e00,0x1df0770e2d61dfcb,0xbcb4bd2f77cb22eb,0x72277cb28e0cb204,0x2072007730f20e07,0xf00e27cb2e61df1e,0xdfcbcb2cb0730f60,0xb7cbdd2df230f071,0x1e20727ed0a81dfc,0x21f77cb2cb171df7,0x71df275cb0727022,0x22baf7072cb22]) (by decide +kernel)
def cap_d_9_20 : List EntM := decD cap_WS 256 9 [0x50041c3c10081a,0x44041c3c10081a,0xc041cc410081a,0xc041dcc10081a,0xc28050410081a,0xc077010081a,0xc041d5c10081a,0xc054010081a,0x440c054010081a,0x7741c10081a,0xc2804f01c10081a,0x300c04f01c10081a,0x440c04f01c10081a,0x300c04d41c10081a,0x440c04d41c10081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_20 : LevelM cap_T cap_d_9_20 := capStep cap_l_8 (decHints cap_H 225 [0x2f71cb2207fb1df7,0x72edcb204bcb4bd,0x1029cb2371df70e2,0x471df2b17728d201,0x1df01eb20e700729,0x2b4b704b02b54b0c,0x4b091df9d2f7c0e,0x31f03531f8b4bab0,0xb5461df5b55931f,0x2b58e05b35b0564f,0x2b50e020e50050f0,0xd201252e02b64f2b,0x2702571df2b1225e,0x50e00b58e01e2900,0xb64f20b50e020e,0x28b252902ed2252e,0xdd1e021f250220b2,0x2770e02277cb24e0,0xd71df754f772e0cb,0x4f0778b754f72099,0x82f12f21f0278b75,0x17df9df282f2d012,8688]) (by decide +kernel)
def cap_d_9_21 : List EntM := decD cap_WS 256 9 [0x7781c10081a,0x300c06081c10081a,0x440c06081c10081a,0xcec041c10081a,0xe04041c10081a,0xd08041c10081a,0x300c24041c10081a,0xcc8041c10081a,0xd34041c10081a,0xd48041c10081a,0xdac28041c10081a,0x1b40c28041c10081a,0x10c0c28041c10081a,0x1200c28041c10081a,0xca4041c10081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_21 : LevelM cap_T cap_d_9_21 := capStep cap_l_8 (decHints cap_H 205 [0x770e022772b2b8e0,0xf07782f772e02b2b,0xdf521f027df9df82,0x1df79050501511c1,0x3f11c7570552b167,0x81df59ceb093f019,0x981df93f7901abd,0x201212c1dfdd21e7,0x71df252ec9df7ed0,0xf790770222b1eb7,0x50501596f0292070,0x25220552911ab90e,0x2f92d2d02d52d015,0x52520552b1871df1,0x971df7595543f015,0x4f5955705572b10b,0x81df0543fec9df9,0x9baf181df055bbaf,0x7df72fc97df60f09,0x8f572f07c1df01c5,0x1df072f72f901ab3,0x8b78bb8]) (by decide +kernel)
def cap_d_9_22 : List EntM := decD cap_WS 256 9 [0xc9c041c10081a,0xc88041c10081a,0x300c80041c10081a,0x1200c80041c10081a,0xdec041c10081a,0x300c54041c10081a,0x500c54041c10081a,0x1a0041c10081a,0xd44041c10081a,0x300c64041c10081a,0x500c64041c10081a,0x1900c041c10081a,0x1940c041c10081a,0x1140c041c10081a,0xe40c041c10081a]
set_option maxHeartbeats 0 in
theorem cap_l_9_22 : LevelM cap_T cap_d_9_22 := capStep cap_l_8 (decHints cap_H 225 [0x1df08c1df014c60f,0x6dfab1ab38f54c39,0x2b4c591df90ab035,0x1df278b78bc81df0,0x7911ab2522ed019c,0xd2dfcbcb90e7023b,0xdd2df2b21e2df2bd,0xf1e2dfbafe2cdfab,0xf25292f01210e81d,0x90770222b18db71d,0xfd2f2d0292a0f12f,0xe04b53f756df0ba0,0x730f20e07722cb29,0x2252ed0120e72e07,0xe702272b1cbc71df,0x779a0f8b900721f0,0x4b7b2fa0fd2fab0,0x11ab7552ab0153f2,0x7050164f22920227,0xab2920222b164f8b,0xcbab8b5ab014c1df,0xb4b70ab0b5adfab1,0xab015c1df7c8b904,0xd2f7c1691dfab8b5,0x8b902b4b70ab0]) (by decide +kernel)
def cap_d_9_23 : List EntM := decD cap_WS 256 9 [0xf80c041c10081a,0x4430041c10081a,0xc80041440081a,0xcc8041438081a,0xc88041438081a,0x500cc80414081a,0xc041c148c101a,0xc041c8c101a,0x300c041c38101a,0xc2804c414101a,0x300c28041c14101a,0x300c28041c101a,0xc24041c1410084e,0xc24041c10084e,0xc24041438084e]
set_option maxHeartbeats 0 in
theorem cap_l_9_23 : LevelM cap_T cap_d_9_23 := capStep cap_l_8 (decHints cap_H 232 [0xbed270222b18b012,0xdd9df290e28b2528,0xb11bc60f968df992,0xb2b87b2bb51dffb2,0x4b7bcb4c2b191df1,0x5fc2dfb41dfa41df,0xc5c551855fc2df54,0xd4ac1df2990df525,0xe24282cb1e21522e,0x115c35c2153f5c80,0x118edf1e13b18fdf,0x18fdf713b170e171,0x70e1891df187df37,0xb1ab171bc1df7171,0x20e7221e71ab1aba,0xdf7f0f991df2e73b,0xb966df212cb8bcc1,0xb77abfcbdf7cbcb8,0xac12acfcb0b8b8dc,0x5b25b11b11b25b12,0xbd76df2d7adf12f3,0x293e2cb791df7295,0xf2513d2d00597975,0xd551c525000e59d6,0x2df2e535f25f2523,0xdffc2df166df55fc,0xe41fc2]) (by decide +kernel)
def cap_d_9_24 : List EntM := decD cap_WS 256 9 [0x500c240414084e,0xc24041c100886,0xc240414100982,0xc2404141058085e,0xc24053810085e,0xc24041c10085e,0x300c240414105e,0xc0414137c08d2,0x3024041410087a,0xc24041c10087a,0xc240414100986,0xc24041410098a,0xc280414120c0a,0xc041c120c0a,0xc24041410e80a]
set_option maxHeartbeats 0 in
theorem cap_l_9_24 : LevelM cap_T cap_d_9_24 := capStep cap_l_8 (decHints cap_H 238 [0xc500f153f42231e2,0x2f0e2d52d2500591,0x100f1e04499f1e01,0xf52d0042100500f,0x13b1df1f8f001e5,0x2f008fc2fd91df6c,0x1b0251e1b0b533f8,0xc576f1e02c2f001b,0x8af00550b2559951,0xa00e2a32265f2e02,0x4420e500551e445f,0xd76df534fb0e550f,0xc9dfd76df55d76df,0x3b75505591c5522f,0xf00514447f3b757,0x550f42305500f1b0,0xdf53f42814df31f5,0x51b1e041c8f680,0xf231f31f50050f23,0x45b2f0e50cf0028,0xe5310df100250141,0x10df1310df19e020,0xdc9c0a1df4252e03,0xdc10f1b1b9c0140,0x49fdc460f33]) (by decide +kernel)
def cap_d_9_25 : List EntM := decD cap_WS 256 9 [0xc240414111c0a,0xcec0414106c0a,0xd080414106c0a,0xc24041c10580a,0xc24041c102c0a,0xc041da42c0a,0xc2404142c0a,0xc24041c2c0a,0xc24041c10c00a,0xc24041438c00a,0x500c240414c00a,0xc24041c10680a,0xc24041438680a,0xc240414fc0a,0xc2404147c1009]
set_option maxHeartbeats 0 in
theorem cap_l_9_25 : LevelM cap_T cap_d_9_25 := capStep cap_l_8 (decHints cap_H 305 [0x1b2014432e7edf22,0xc2fb8fadd300221b,0x2fc2f0c2f55e56df,0x34af41e52ce6adfc,0x1e2ecddc2fc2f522,0xdf5034af07edf443,0xf72f08f972f3d5b1,0xf004c1df71e0c57d,0xb1df524f1e03d072,0x1e04c94c6a1df3d5,0x4c3d82f005c1df7,0xb1f6f1e09a1df3d0,0xb3b4a1df2a0df00a,0xf08b3b9e0ab1ab18,0x4c4cfb0e0bb1151d,0x10e0fb10e00d3b00,0xd75f0e00dfb4e0bb,0xb004c4c20f5a1df3,0xf3d0e04c3d7a1df3,0xcf0e04c3b6e08a1d,0x93fba1df7b1df55,0x93f06c1df793f90,0x4f0e0ca1dfec2df0,0x4124750dfba1df53,0xfca1df2a3fdc4404,0x400f1d2f344080d,0x7722bc1df72567fa,0x71c3d079c1df2790,0xe25a9f3b3b272d2f,0xc228f0e412ac1df2,0xffb0e0bb1b5f97fc,0xffb100afc0017f17,0xf0e0afc4e0a10008,0xf0bfa1df00b2e41c,0xd0f0b6b06b0bc80d,0x1e4002e401a1df4,0xf0b0ac6b0e00b4e4,27600]) (by decide +kernel)
def cap_d_9_26 : List EntM := decD cap_WS 256 9 [0xc280415a8100a,0xc041da8100a,0xc041da4100a,0xc28041780100a,0xc24041440100a,0xc24041564100a,0xc24041568100a,0x240414bc100a,0xc2404148c100a,0xc24041c1438100a,0x300c24041438100a,0xc24041c38100a,0x300c2404158c100a,0xc24041ca8100a,0xcec047014100a]
set_option maxHeartbeats 0 in
theorem cap_l_9_26 : LevelM cap_T cap_d_9_26 := capStep cap_l_8 (decHints cap_H 284 [0xf1dbfb5a0df0b1df,0x12cb2f4914df914d,0xeb1351df2cafc010,0x8b3b0b1dfb90df00,0x8b3b9e0eb1eb13e0,0xa0df000af1451df0,0xaf13e08b3b1b1df2,0x1df08b3b9e00af10,0x1015b2fdb10e525,0x1df11bb051df2c25,0xdd91dfbcfbbc5b,0x1df4bbbbbc1c40bb,0xb1dfbc1b1bbc005b,0x41df1da334b1df02,0xfdc0a5fd9fd41dfc,0x10e40dc850df6b1d,0xccee9dfdca360e40,0x7b1df1a7fdc731df,0xf01dc10f40dc10f,0x31dfcca30410f441,0x1df3b23344e7fdc6,0x3e35e4cc2289f28b,0xb21d7f77fcc3b3b2,0x133218fdf2bc1df3,0x234430221b1b2014,0xbb01dbb02f2cfe9f,0xc7f231dfac0b3b90,0xf9cf0b43322cc1df,0xdf0b02f0b0b1c544,0x2ba1df1c6a1dfcc1,0xb1df1c991c05b1df,0xdf0b1c8b1df71c06,0x501df4cf6af1c9b1,0xdf4f11efad054f01,0x2953f01c77225601,0xbb1df3af092f22e0,0xc12c11410f00df2c,50]) (by decide +kernel)
def cap_d_9_27 : List EntM := decD cap_WS 256 9 [0xd08047014100a,0x24043c14100a,0xc2404c414100a,0x300c24041c14100a,0x500c24041c14100a,0x300c2404d414100a,0xc25e40414100a,0xc256c0414100a,0xe40240414100a,0x1900c240414100a,0x1940c240414100a,0x2440c240414100a,0x1140c240414100a,0x1700c240414100a,0xde0c80414100a]
set_option maxHeartbeats 0 in
theorem cap_l_9_27 : LevelM cap_T cap_d_9_27 := capStep cap_l_8 (decHints cap_H 270 [0x91df930dfeccb1df,0x1ec110bedf44dd1c,0xf2330e0ac2033ec,0x336e0ac2331e023,0x141331e21ac2af0e,0x30030221b1b23020,0x32020d12f3cf2bf2,0x1d53fd2fbbb9f903,0x2fb7f00f0a1f30b0,0x2302298f0b0100f8,0x20261b21ba01dd41,0x5780df3c1dfe4fa2,0xf00f4a014404aa,0xdd30e2211df0ea06,0xa3000e21b21b0141,0x53f41134522311df,0x253f200f00f1b201,0x14128f305224bfa0,0x288fa0228f21b201,0x21b20192f4123052,0xc1dfbb56fa02231b,0xdffc1a5da5870df4,0xaa1b041a40a09db,0xa5f70df6c1df66fa,0xf00f40192f401cc,0x11fb2e55bfa04a30,0x26fb4f252012cc]) (by decide +kernel)
def cap_d_9_28 : List EntM := decD cap_WS 256 9 [0xd2ca40414100a,0xc882414100a,0xc240500100a,0xc24053c100a,0xc240538100a,0x24041c3c100a,0xc24041c3c100a,0xc240504100a,0xc2598041c100a,0x300c24041c100a,0x500c24041c100a]
set_option maxHeartbeats 0 in
theorem cap_l_9_28 : LevelM cap_T cap_d_9_28 := capStep cap_l_8 (decHints cap_H 259 [0x1ab1dffbfb7c1df,0x6fafb0d1d011fbcc,0xf3b1ac1dfbb106f1,0x332e91df23b29c1d,0x3b1331fb1bb11bb1,0x6bfdbf2e363313b1,0xe033000e1b0e044,0xe01b1b4e0440044,0x5840df50e01c1e8f,0x1c1001c10e02500,0xd11df0e0252e000f,0xe025000e1b0e00b5,0xb1b4e00b2001b1b0,0x2279b1df28bf0e01,0x20e0eb1df700230f,0x225abf5e0270030f,0xe029fb1df701c727,0xb5021df0e027baf2,0xe03300585f50e00,0x334e0364f3000b5,0xdd1c70025259f0e,0x39f0ec9df002292e,0x27a1df750e2cc1df,0x27f022929200e21c,0x1c9a1df1c50b26cf,0x1df0bd2f71cca1df,0xc00f00f900c1dffb,0xa8f421df03c1df1]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9 : List EntM := ((((cap_d_9_0 ++ (cap_d_9_1 ++ cap_d_9_2)) ++ ((cap_d_9_3 ++ cap_d_9_4) ++ (cap_d_9_5 ++ cap_d_9_6))) ++ ((cap_d_9_7 ++ (cap_d_9_8 ++ cap_d_9_9)) ++ ((cap_d_9_10 ++ cap_d_9_11) ++ (cap_d_9_12 ++ cap_d_9_13)))) ++ (((cap_d_9_14 ++ (cap_d_9_15 ++ cap_d_9_16)) ++ ((cap_d_9_17 ++ cap_d_9_18) ++ (cap_d_9_19 ++ cap_d_9_20))) ++ (((cap_d_9_21 ++ cap_d_9_22) ++ (cap_d_9_23 ++ cap_d_9_24)) ++ ((cap_d_9_25 ++ cap_d_9_26) ++ (cap_d_9_27 ++ cap_d_9_28)))))
set_option maxRecDepth 16384 in
theorem cap_l_9 : LevelM cap_T cap_d_9 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_9_0 (LevelM_append cap_l_9_1 cap_l_9_2)) (LevelM_append (LevelM_append cap_l_9_3 cap_l_9_4) (LevelM_append cap_l_9_5 cap_l_9_6))) (LevelM_append (LevelM_append cap_l_9_7 (LevelM_append cap_l_9_8 cap_l_9_9)) (LevelM_append (LevelM_append cap_l_9_10 cap_l_9_11) (LevelM_append cap_l_9_12 cap_l_9_13)))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_14 (LevelM_append cap_l_9_15 cap_l_9_16)) (LevelM_append (LevelM_append cap_l_9_17 cap_l_9_18) (LevelM_append cap_l_9_19 cap_l_9_20))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_21 cap_l_9_22) (LevelM_append cap_l_9_23 cap_l_9_24)) (LevelM_append (LevelM_append cap_l_9_25 cap_l_9_26) (LevelM_append cap_l_9_27 cap_l_9_28)))))
def cap_d_10_0 : List EntM := decD cap_WS 256 10 [0xc041410081821,0xc240414100821,0xc0414100821,0xc041410081861,0xc041410081925,0xc041c1410081892,0xc28041410081892,0xc54041410081892,0xc041c10081892,0xc0414106c0892,0xc047014100892,0xc240414100892,0xc041c14100818da,0xc280414100818da,0xc540414100818da]
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM cap_T cap_d_10_0 := capStep cap_l_9 (decHints cap_H 603 [0xf66b06008406b090,0xd3f66b084f66b091,0xf6b042f66b0966b0,0x38c8c904f003f452,0x303094349016f06f,0xb00e22df6b06b08c,0xf3fd4f94f6b06b6,0x6b046f6b8c8c933f,0xf6b8c9013f69fa4f,0x6f00999f23f6b073,0x55f6b8c9025f6b0d,0xf6b96f6b26f6b6b0,0xe3fdc0df6b8c7c0d,0xc8c976f19f36fc6f,0x9e6f83fec0dfb4f8,0x8f35f8c9ebf14f8c,0xcf1e488449e88c9f,0xffdc8f65f8d88440,0xd79ffd4e847fcb45,0x63e861e87bffdcb8,0xf66b066b068866b0,0xf630df9bf01880b0,0x6f301013e805f357,0x7138f10e0700e1b,0x6b00607f0e063f0,0x10174f9df014f9df,0xdb033001b0101010,0x5c1dfd71df5b5b5c,0x9f9e6df50e5b51b,0xf9df5ce7df6b5065,0x141e2f268df1b54,0xe06066d11e0115b3,0x6b0060063f007d10,0x7103f2f1001056d0,0xe717e1df5912b1,0x49f0e01a94dfcbf0,0x1770e5eb101b8f01,0x750770571eb1029f,0x6122df1e6c0f6466,0x6df1de7df463f40e,0x63f563f63fcbf09e,0x9fadf363f39e6df5,0xe404036b056b0e04,0x2df3e64663301011,0x6b0107f01440e6d3,0x4014043309ff00df,0xe633016b0101011e,0x5f0e6f42df01e640,0xbb8f014430e66d6d,0xe404336b0556d1,0xb0331b016b0e0144,0x60e070127f191f6,0x8f0071091df10e06,0x10ab0101eb006004,0x10f01017d1f810,0x71dfdb421dfdb033,0x8a1dfdb6db6bd1be,0x48fdb5b5bdb2b1df,0xf9c86f130df06bd,0x5bd1fd1f81d1fdb1,0x11ef0521df15b301,0xd72adf1dc11ef0dc,0x7d10e060672adfb,0x9cbd09d06048f0,0x3f2f107d8101d1f]) (by decide +kernel)
def cap_d_10_1 : List EntM := decD cap_WS 256 10 [0xc041c100818da,0xc2404141008da,0xc2804141008194e,0xc041c1008194e,0xc24041410094e,0xc041c10081a66,0xc280414100819f6,0xc041c1410081896,0xc28041410081896,0xc54041410081896,0xc041c10081896,0xc0414106c0896,0xc047014100896,0xc240414100896,0xc0414106c084c1a]
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM cap_T cap_d_10_1 := capStep cap_l_9 (decHints cap_H 582 [0x1df79100716cf771,0x48f2b0e010e718e,0xf9ceb2b10124f010,0x71d1f2b10ab17786,0x2df0e677077093f7,0x430e6bd0e600e6f1,0x6bbdbd10f24f010e,0xf804d1f440bb4330,0xe3010e010e4d1fd1,0x5cdba8f5b84f6b00,0xb09a1df065b6ad1b,0xadcaf81f5bc0f5b5,0x1ad9ca6fc0fc0f06,0x90e070e0705b3014,0xc0f2e0c0f1e070e0,0x77a6f9ceb12e0c0f,0xe6772e071eb10e0,0x4400e600e600e60,0x40033c0f000ead0e,0xd3f0e0334e044004,0xe070e090e070e070,0x7d8f9ceb12e0caf7,0x5b772e071eb10e07,0xb51bf71df5b5cdb9,0x5575f55b5f6f55b5,0xdf15b34a0df1411b,0xe06060e0700e1821,0x7f0e0b0f0191df10,0x101daf0e06b0066,0x5b03300201010101,0xb5cdb94fdf294fdf,0x25b65b621b081df5,0x2062a3fb0f23b1df,0x1410e2daf5b5b6b,0xf10011921df15b3,0xb00600b0f1e0606e,0x100102e0f0daf006,0x2b1718cf77103f2f,0x4f019e1df7910071,0x97f01a9f00b0f013,0xcf17722eb1daf700,0xe6770770271eb105,0x44222df0e6c0f642,0xb0f04332234f01,0x11e4043036b06b6b,0x32df2e642e633010,0x30df6b0167f0144e,0xe4b0f0140433a3f9,0xe60e3016b0101011,0xe600e640e6022df0,0x2e0f297f0144e0f0,0xb0f00e404336b06b,0xb300e3016b0e0144,0xf463f44010642f6,0xa1d21df1001144dc,0x43a4df74f9c74f44,0x414d24d5118]) (by decide +kernel)
def cap_d_10_2 : List EntM := decD cap_WS 256 10 [0xc041c1410084c1a,0xc24041410084c1a,0xc28041410084c1a,0xc54041410084c1a,0xc041c10084c1a,0xc041438084c1a,0x500c0414084c1a,0xc0414100a681a,0xc0414106c08841a,0xc2404141008841a,0xc2804141008841a,0x300c04141008841a,0x440c04141008841a,0xc041c1008841a,0xc0414100a6c1a]
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM cap_T cap_d_10_2 := capStep cap_l_9 (decHints cap_H 579 [0xb11e02df14110101,0xa5f4b1291df1001a,0x1ab1177fa54df0e1,0xb5f58b195f14b81e,0x4d40106468b4b24b,0x114d4d5f4410e4,0xdf44a1001e140f1,0x4d21148414d59c6f,0xd12dfdb2cdb52f4d,0x181dfdbdb4d4574f,0xdfdb52db51b9c1df,0xbe2f55e9f77f5ce6,0xf010125b5f1281d,0x1e140f1000e144,0x8f540f95f1a7f4b1,0xf114b81e1b5f58f5,0xe12dfab01718b2f2,0xf0df15f0df0e19c1,0x1df591f0f1f02df6,0xbe7f2bef1df271be,0x2b12bab125e9f552,0x8b1cf2d9f5d7f2b1,0x884a53df49b0e425,0xb19b1144012df1e4,0x53df19b9b1502df9,0xf5ce6df55e7fa5fa,0xb1a7f14e8182a53d,0x112df3e49b0e4257,0x702df9b19b118844,0xe81e2d7f4b19b31,0x88228188be1f14b1,0x863f6b0049b10064,0x1160e8046b041008,0xf91df0e1ac1df010,0xe52cf010e83c0e1,0xfc0f62501013e82,0x110c0f09e6df100c,0xdf0074fa1e21df14,0x2050e0174f74fb94,0x5f11e01010e06160,0x10e010180f14101d,0x3f0020e01059c00a,0xb5cdb01574f2c5b0,0x5581f5ce7df25b51,0x325010b1e2f80bdf,0xeaf22322b1f2012a,0x10b1807df25bbcdf,0x4b20101f2ec32520,0x23c221213c22321b,0xf250120b1225222f,0xe01b94df010071e5,0x2b1ab101212df010,0xff1df271ce1df591,0x55a54df50ba54df1,0xb10b1087f1bbcdf2,0x10061250c7f2050,0x180e1016b010e010,0xe11a1df0e166101,0x120e50c9f00e13c,0x250102e1]) (by decide +kernel)
def cap_d_10_3 : List EntM := decD cap_WS 256 10 [0xc04141009801a,0xc041410085c1a,0xc04141008d01a,0xc5404141009fc1a,0xc04141009fc1a,0xc041c141008781a,0xc2804141008781a,0xc5404141008781a,0x3004141008781a,0xc041c1008781a,0xc04141009841a,0xc04141009881a,0xc04141008cc1a,0x440c04141008cc1a,0xc041410e8081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM cap_T cap_d_10_3 := capStep cap_l_9 (decHints cap_H 679 [0xf04008874f040064,0x9b010111e804312d,0xe83c0e12a1df0e1,0x558f5a54df044f01,0x2501012e818258f5,0xb63f6b00596d0065,0x1506b6d01b6b0e06,0xc1df0801df01580b,0x50b53c235651b1bc,0xaf1af256d51bf9f0,0x1b0201b0b26d1b03,0x8446b812df04646d,0x9f153e84440f1e48,0x9b51b5dc1df098fb,0xfb7f58f51e83c235,0x3e83cf82540f55e4,0x9d12e025cb240f5,0xb1df7d0c91b80f1e,0xe080f80f0e058fe,0x6502f2f500a90df,0x50280f050e09c050,0x51b59080f01580b1,0xf050b58f53c2350c,0x580f55a54df0311d,0x2050b20b50a90df2,0xb1b3f3b737701250,0x3b5391df90077152,0xb4b3b7b0b4b788f,0x5b73373b51e73b57,0x5cdbb3f5b35e2f5b,0x1b9d1dfb81df5b5b,0x7df5b1e5e2fe2f5,0x15b35b3b55b0b58,0x7d19d1b3f7d33b,0xf3b007d37d390f1b,0x7d0b7b7d56f3b590,0xe37d337d7df2f53b,0x33912df4e3807df0,0x7df55a1df4e3b3f,0x5f4f88f807df50b8,0x4b20b50b7b807df5,0x775253c4b256f53c,0x3f77a12df752e750,0xb5de1df5952b775b,0x50b4bf4b7f4f7550,0x464750e73b50e70b,0x2df1e4883a4df440,0xdf04b4b151e844b1,0xb2356a1df51b5ad1,0xf5566f4b58f50e89,0xe1f24b54e83c25e2,0x9c74f050065253c,0x80b1502c12df050e,0x7a1df51b5304b015,0x5bf050b58f50c235,0xb507b3c25e2f550,0x652504b2053cf1f2,0xc0b9c3a4df9c509c,0xff0f290f90f5e8f9,0xdfd11df1580b15b3,0x35351b5cd1df0021,0x59f8bf50b59990f2,0xb7b3cabf2590f55,0xbf290f53cdbf20b5,0x1f23a4dfec3253c6,0xdfe81df227b23c20,0x23c1e2992331bdd1,0xe5f253c223c223c2,0xe466f12df1e646e6,0x3421df9c6cf27f10,0xcc1b9c0cc1180e43,0x44d1f1e41e32b1df,0xe31521df1]) (by decide +kernel)
def cap_d_10_4 : List EntM := decD cap_WS 256 10 [0xc04141270081a,0xc0414111c081a,0xc041410586c081a,0xc280414106c081a,0x300c0414106c081a,0x440c0414106c081a,0xc041c106c081a,0xc2404141058081a,0xc2804141058081a,0xc041c1058081a,0xc80041458081a,0xc04159c081a,0xc041c14102c081a,0xc041c102c081a,0xc041c142c081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM cap_T cap_d_10_4 := capStep cap_l_9 (decHints cap_H 600 [0xa8f9c1e044660be6,0xe01b092e0804033,0xf6e6331e01e41e03,0xf14466022df1e6b0,0xe394fdf228cf821d,0x1df21b20a1180e40,0x31921df13e41e33b,0x40c0f2e0663f400e,0x8141e0110017cf1,0xa1f21df10fc06c0,0x2c9e6df55b14c3f0,0x74f74f206562cc0f,0xb94fdf220df9cbcf,0x62c91b2c2c81f2cd,0xa301412c5b02c069,0x6363ac0fa9fadf33,0xfaf0f3394fdff0f0,0x410306361e3a2af0,0xfec63f33af0fa01,0xcaacf063601f3ecc,0xc71fa3a4df3a4df9,0xf301f3ec1bec22fe,0x130ec0b21df2ec01,0xdfcbf00e5f330134,0x9ceb9c034f7e0a94,0xe094e0ab0f0f7bcf,0xeb7eb220df2e070,0xb41e064604acf72e,0x361df104d5f41e0b,0x6c72adf103af6c01,0xf00a10e010172adf,0xfc0100181044c3,0xdbf22dfdb2cdb16f,0x9cfdb461dfdb046c,0xdfdb1db16c1b6c6c,0xbfa1dfdb8b1dfaa1,0xdb81db16cc3f81fd,0xdfab0071018bfc01,0x322df010e0ab1032,0xbab1661dfabab101,0xfab918b4b9cf72f2,0xab1002dfab712f1d,0x72f2bab16af2b180,0xe48b72f0231df4b0,0x48486c1e49b4d1f0,0xc6af8d1402df9b14,0xb1b17b5d83cf86c6,0xc7b10e86c1cb9b19,0x4009b04048fc86c6,0xf731df019b1046b0,0x1017bfc631dff30d,0x8e07bfc01019b19b,0xab0101d31df10c1,0xab014b1491df10e,0xb01014b1341df13e,0xb00710104ba1f00f,0xdf011e0ab1132dfa,0x1661dfabab101422,0xa31df4ce31df2bab,0xb713f1dfab918b4b,0xab1c3f02b0102dfa,0xcfcf2bab1b41df2b,0xe08b4c0931df4b04,0x4c087f0b31df100f,0x100ab0ecf3b141df,0xdf0e04c04b1241df,0x7af4b1e04c0e0f31,0xdcf3b00]) (by decide +kernel)
def cap_d_10_5 : List EntM := decD cap_WS 256 10 [0xc04142c081a,0xc041c2c081a,0xc2804141200081a,0xc5404141384081a,0xc041c141068081a,0xc2804141068081a,0xc5404141068081a,0x4404141068081a,0xc041c1068081a,0xc04143868081a,0xc0414fc081a,0x10c0c0414fc081a,0xc2804152810081a,0x300c04152810081a,0x440c04152810081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_5 : LevelM cap_T cap_d_10_5 := capStep cap_l_9 (decHints cap_H 544 [0x1622df01009b0101,0x1df4cc41df019b10,0x9b19b19b017b4b64,0xf0ab029f7b4c0101,0xcf722df04c00522d,0x941df4cc31dfab05,0xba41dfabd41df4bf,0xcf841df04ce41dfa,0xfdb2cdb051df4c0c,0xdbd0f155a4df232d,0xdb51b991dfdb1e59,0xdf12351df5db5db2,0x1861df15e025251,0x4b10c10e0a90df6c,0xa1ff2f1010e06c0,0x1d61df113b141101,0x1711711cb802df,0x1ab11591df1001e1,0x7f1f13b1f5f7181e,0x51df73373b22eadf,0xaf2db5b5b425bdb7,0xa91dfdb5b1e2faff,0xdb1db13c1df2db1b,0x5f5bdb81db9b1df2,0x15b335b2f1f3b1f,0xf3bcbf61df0e143b,0xdfc1f11017d3b2c1,0xf7d181e1001e14c1,0x1f3c1ff1ff2f11f5,0xf3e301f1e3f1f7df,0xaf71f2071df2e3c1,0xf0e2851df751df2a,0xf20e71f31b1e32db,0x1f3c2c1f2871f271,0x2df7170e1017171f,0xdf7171df771771b2,0xe722a51df2b1902,0xbab14f1df7910771,0xe73b2f5f72b72b12,0xdf1e4882e4851df2,0xdfcb19b9b10e4c22,0xdf9b0e12cb0e2a51,0x1f7b1cb14e818602,0xdf010e0101aaf22f,0xfd51df019b101d22,0x9b1013cfcb51df17,0xb1ce03cfc01019b1,0xafcc51df17f0e07,0x1e0af1f17b11e04b,0x2c0017f0afc0bffc,0x2c062c2c48fdb5b,0x1430df0b0b2c5b0f,0x2c81f85a4df5a4df,0x2c81512c1bf1b1bf,0x3a57f2ca3012c5b8,0xb0fb0f6b0faa48f3,0xaeaf8133f51dfa20,0xdfa018a812133a2,0xec48f33ec05faa43,0xb0fb0f601fb0fec,0xdf13a0ba061dfec2,0x4fec22f85a4df5a4,0xc81211e3ecc4f1bc,0xb6fece5f330138e]) (by decide +kernel)
def cap_d_10_6 : List EntM := decD cap_WS 256 10 [0xc041d2810081a,0xc04144010081a,0x414bc10081a,0xc04148c10081a,0xc041c143810081a,0xc2804143810081a,0xc5404143810081a,0x300c04143810081a,0x440c04143810081a,0xc041c3810081a,0xc2804155810081a,0xc280414a810081a,0x440414a810081a,0xc041ca810081a,0x300c04178810081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_6 : LevelM cap_T cap_d_10_6 := capStep cap_l_9 (decHints cap_H 621 [0x10b0f4e048f2b2e0,0x70b430df002cf02b,0xe02b12b10e0f51df,0x61df74e070e092,0x19b17cf4f9df19bf,0x361df0e10261df61,0x119b19b17b1332df,0x461dfbcbc661df0c,0xb1180e9b117b7b4b,0x819b9b1402df9b19,0x1df1bbc90661df0c,0x33161df4b8b1df56,0xdf7bbc0c10c13c7b,0xf3e48844bd0dfad0,0xf961df4b3388632d,0x33e8a61df89fc61d,0x13faf1b61df89f1e,0x31732df30e10360e,0xf171dfd61df19b11,0xe3faf22902df802d,0xf11319b0e189b111,0x339b1df21b20e61d,0xdf0e31f61df13388,0xebeb01eb4f9df071,0xf10b1a5f832dfeb4,0x9bd31df12b2bcb02,0x9b002b0c12bcb2b8,0x1df72b2b98089b0c,0xbcb8d571df0b2b96,0x2b7bcbaccb371df0,0xc5b130dfce7df65f,0xdfce6dfdb5dc40b2,0xcfafc0cdf0e0bce7,0x1b5c5c81f289b515,0x5b5c85c89b99b5c9,0xb0b371df15ca61df,0xfdc4fd019d45f5c7,0x71df0bfd571df1a7,0x9d91b9d01cb819d3,0xd808761dfa90df9d,0xf2f0b19db61df7d9,0x3f0ffaf79f9d7bac,0x71df8b2dc4932dfa,0xf7b0bfafa02dfcb7,0xf2b1feaf89b212b1,0x18a8339ba33b1fb1,0x7b47fb1f7b0b7b7b,0xf71f2dc401ffdec3,0x271ffd7b0b7b971d,0xc4fcb22f89b21aaf,0xf2cba33cbfdc4f1b,0x7b0b7b1cb8a8271d,0xeb2bebeb7bfcbe5f,0x32df1eeb02b72b2b,0x2f0b2be7f2bebeba,0xba02df771df0b0b0,0xba51df2e2be31df2,0x2b92b02b661df2b2,0xdf0b2b2bc61df71e,0xb871df471dfcb671,0x52c5bc8f2b971df0,0x15cdb0e595a71df1,0x1df581f525b51b0b,0xf1cdf0125b5b25b7,0xb5b0e2b02df5b25b,0x15b121be1fac15cd,0xf5b81f01fb1df25b,0x301f3e35b335b20b,0x3cb2f1cdf3361f1e,0x2c71df22f2a81df3,0x222f22f0e326bf0e,0x2f231b3e1f3c261f,0x11e0710101022f22,0x8d1f1cdf01c32df0,0x1710e7227d1df771,0x1f718d10f31df12b,0xe7077027f1df791e,0x232f0f12a3c71df0,0xc23c223223c17b1e,3619]) (by decide +kernel)
def cap_d_10_7 : List EntM := decD cap_WS 256 10 [0x440c04178c10081a,0xc05001410081a,0xc06741410081a,0xc06781410081a,0xc2804701410081a,0x300c04701410081a,0x440c04701410081a,0xc053c1410081a,0x41c3c1410081a,0xc041c3c1410081a,0x43c1410081a,0xc04c41410081a,0xc05041410081a,0xc28041c1410081a,0xc80041c1410081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_7 : LevelM cap_T cap_d_10_7 := capStep cap_l_9 (decHints cap_H 619 [0x27b4e23c101f2ec3,0x22f0e2933231b3c1,0x44660be6e5f223c2,0x3d71df1b0010e010,0x1e4809b040e0403,0xb0010e010e010e01,0xe0446606e601e631,0x33e71dfc20df0011,0xe4809b0400c3f040,0xe010010dc11ef001,0x6e6b0f1e6330010,0xf190df0011e04466,0x4809b040e033081d,0x30010e010010e01e,0x2ccaf81f5b2c09f3,0xc56c1dfa3f06f6f6,0xf2cdbf00dfe30df2,0xf1b1bf01412c631d,0x32c5b02c01512c1b,0xdf06363acaf33a3a,0x141a7ba8b33a27c1,0xdfa0a012133a20,0x1f3eccaf33ec3af,0xe8faec28c1df0636,0x13413ec7bec71fa,0x330ec01211e3ec1b,0xe010114e066e0e5f,0x3b181df840df0080,0xb010e034cdf0107b,0x10e010e0101e1809,0xee07b840df0010e0,0xf481df70c7f0cb4b,0x700231df0581df30,0xcb30f007af04b04b,0x681df70030f0e070,0x1df70c7028e030f0,0x704b0a1f2b104b78,0xe0770020e07704b,0x881df71e02691df9,0xbf32df03030e0303,0x30f330d1df04bcb4,0x3cb30f3304b981df,0x362e131133030f30,0x18d8d131042df310,0x3b02df227d1df0c1,0xc11318d188d1e11e,0xb23310c197d1df00,0xa81df5e3fb1df21,0xe04b05d4b4e066e,0xb033b81df85f004b,0x35d85f809b010e04,0xeadf31e085f03f1f,0xf3300331e01b0e02,0x2c5b6c1dfa6f4f9d,0x2df9981f577f019,0x1df141dfdb0b9cfc,0x900c51992b15c64,0xf0902e91b90f1df2,0xb1df981df5b581d,0xeb4ebebd1f791df7,0xd2b2bb7f10b2b019,0x189b341df12b6af8,0xc2b1992b863df9,0xb281df91bcb8d02b,0xbcbaccb880381df2,11127]) (by decide +kernel)
def cap_d_10_8 : List EntM := decD cap_WS 256 10 [0x300c041c1410081a,0x500c041c1410081a,0x440c041c1410081a,0xc067c1410081a,0xc2804d41410081a,0x300c04d41410081a,0x440c04d41410081a,0xcec041410081a,0xe04041410081a,0xf90041410081a,0xd08041410081a,0x300c24041410081a,0xcc8041410081a,0xd34041410081a,0xc2a80041410081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_8 : LevelM cap_T cap_d_10_8 := capStep cap_l_9 (decHints cap_H 652 [0x1142dfa37c1df77,0xc02dfbbcdfeaf2cb,0xecf8b2e1df8b788f,0xb78f1df22b1b1f7b,0xf0c1df208b00c218,0xdf0a0330ca33781d,0xeb4eb77791df9891,0x2b4b10b4b01242df,0xbf5f712b89b4b10e,0x18be1f7e1f9f1df0,0xb1c1df0b02b00c2b,0x2b98804b2b4ba334,0x20101f9ec38c1df7,0x791df8bf891df22f,0xb7bdcf71f3e1df8b,0xf722f992b1751dfc,0x1b08b00c218bc71d,0xf2c81dfa33881df9,0x64e0e5f990a0d81d,0x8a0df0011e0114e0,0x34cdf01033a91df,0x10e01e1809b010,0x40b2c5b330080e01,0xf81fdb0b0b5c50b0,0x5c1bf1b1bf0181c3,0x37b0b5c5b85c8151,0x1f22e1df04342dfa,0x181c3feaf8b7b0bb,0xb7b8a8121a3b1f20,0xdf0401f5afec37b0,0xf71f7b0b7bcb23e1,0xf0122f8171fc3f22,0x1a334b5afc4f1bc4,0xdf66e5f7b0b8a812,0x6d0e6d32df1e6122,0xdf38f1446696d1e6,0x433956d556d1b7e1,0xb91df116d14484e,0xbd2e641e62e31b31,0x91df10e4669bd1e6,0xffbbdbd10f8e1df0,0xe49b4332b1dfcc4c,0xc1172adfbd10e484,0x601e6c0f665e310c,0xd0e04466901e600e,0x4003300501df00ea,0x36e044804072adf4,0xf721ef00303329df,0xf66222df66f721ef,0x6e0f0e6e32df66b0,0x4daf301f669e0f1e,0xe0f29e1df191df14,0x4333b1df2601df22,0x11e0fb3fdf14485e,0xd5f33a3a3a6e310a,0xf0fae1df0a063633,0xeaf41a8b33a1afa2,0x1df2a33a9a1ba01a,0x1d21df106fa0a0c9,0xd91df6140f40f2e,0x2df9b17b16bc42df,0xf5be1df291df150,0x9b0e19b125958554,0xf1702df9b189b11,0x7b257b10e91df114,0xf2e1e21df13c235,0x14b100a1df6180f8,0x5580f5ce1df0c10b,0xb110b0e1259580f,0xc100c110c110b18,0xf5b35b5b53c23525,0xb55cdb595b0e5b3,0x1b5b3b5ea1df5b5b,0x3a1df5b0e5]) (by decide +kernel)
def cap_d_10_9 : List EntM := decD cap_WS 256 10 [0xd48041410081a,0xdac28041410081a,0xdb028041410081a,0xc6428041410081a,0x1b40c28041410081a,0x300c28041410081a,0x500c28041410081a,0x10c0c28041410081a,0xf80c28041410081a,0xca4041410081a,0xc88041410081a,0x300c80041410081a,0xc5794041410081a,0xdec041410081a,0x300c54041410081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_9 : LevelM cap_T cap_d_10_9 := capStep cap_l_9 (decHints cap_H 535 [0x5b3f33036390f6e3,0xf5de1df391df50b,0xb5a1df339590f559,0xe380b15cb0b50b4,0x4a1df1590fb3fdf5,0xf55b2cc0f2c57e30,0xdf320dfee1df275,0xa71df2cdbccd0f22,0xf2c2c5ba5b2c81f0,0xb2c5bcc40bd1f41,0xb1df0b351df5db0e,0xb5cbb1df0b5c81fa,0xdf932f5c5cba1df5,0x251df0e92c5b04a0,0x51df451dfdbab1df,0xf3bb71df581f95c5,0xca1df5bda1df2c1d,0xdaf5b5b062c1b1df,0xb3f390dff0ffe1df,0xdb5b412ce2fe2f5b,0x1f2c5bf1cdf012c,0x35b5bb3f3b3f2c1b,0xc5ba3294fdf002c3,0x2d02dfc02df2faf2,0xf2807df5b580bdf2,0x1df20c1df25cdbb1,0x233923352921b20b,0xb22c5ba40b5b3c2,0xb215c5ce2fe2f50e,0xf1c1df1f5f5bdb89,0xc1bf1bf1b5c81fe1,0x1a2f885c4b5c5a35,0xa2fa2f0f1df2c5b0,0xf5d10b1dfe2fe2f5,0x5cb51dfc51dfdbf1,0x3a2f1b0bf5b81f01,0x5b2001b1df4b5d5a,0xcdbbb1df1e22c5ba,0x5b51b1df22c1df25,0x1d1f1f21df13a1df,0x7e9df6c72adf6c1e,0x16bd42df04b1df61,0xe6c2f1df0c19b17b,0x8b1df5b1df2affb0,0xb189b119b1e17b4b,0xc6c0c100c810c119,0x32e1313c7b3fb7b6,0xf310361e42dfc1f3,0x591df1602df9b101,0x2bf23c1df224f1df,0x9b0e19b1339b1df2,0xc1dfc1f133189b11,0x3382e3107b1df114,0x1dfb1fcc4a3cdd1f,0xf28b7b7b0bb1f25f,0x1feaf87b817b863d,0x3dfc63df1b7b7b1b,0xa86b1df2fba37bc6,0xf7d61f0f1cdf2e08,0xf0a1f9d17d02db1d,0x1f0c1b0e0f2f20e1,0x36161f33e1310e06,0xdf0c18d1f1cdf310,0xf2211df2261f27f1,0x118d61f0e133fb1d,0x3100c110c113188d,0x2cd8f1df01a3cd5e,0x1b1f8b7d56f0c1df,0xd1bcd01f2f2eaf9d,0xb1df2a90dfa3cd9c,2572]) (by decide +kernel)
def cap_d_10_10 : List EntM := decD cap_WS 256 10 [0x500c54041410081a,0xc64041410081a,0x1900c041410081a,0x1940c041410081a,0x1140c041410081a,0x1200c041410081a,0xf80c041410081a,0x3980c041410081a,0x4430041410081a,0xc050010081a,0xc041c7010081a,0xc053c10081a,0x41c3c10081a,0xc041c3c10081a,0xc050410081a]
set_option maxHeartbeats 0 in
theorem cap_l_10_10 : LevelM cap_T cap_d_10_10 := capStep cap_l_9 (decHints cap_H 608 [0x9f1df4b01a418f7d,0x9d9d4b1c1df0b18f,0x1ff2f0b1f5f7d181,0xd2e8df2e8df1b01e,0x4b9d4bae1f3e1f9,0x71dfb5f1e067e088,0xc1df3b0e90e03,0x1c1df3b809b01099,0x1a1003300990e090,0xa61ae1f1742dfa2e,0xb0e2ef1df4b19b10,0x19b119b0e1328224,0xa11ae1f14b189b1,0xa2e1a13c21b23c22,0xb10a61af1f1842df,0x224b0e2ff1df0c17,0x11af1f17b0e1324b,0x3c220a11a110c18a,0xfa1e19b1a13c21b2,0x9b9b10a61fc1a42d,0x1df870df002df0c1,0xb0e13ca4b3cafcfa,0x119b46cdf9b11cb9,0xc0a81a110c180e9b,0xb0069e03ca1b3caf,0xb1dff90df0e07b8,0x9b010a77b8b00a7,0xa5b001b0a7070e08,0x60e5bcda5ba5ba5b,0x202df791df27b20a,0x2a5b7b27b8b25b22,0x25b0a12a5bcd28a1,0xa2f0e07b8b0069e0,0xb8b1e039f0a7da2f,0xe0809b010af1f7d7,0xa3cda3a3a3a3a7d2,0xdf891df27b2a301f,0x7b8b23cabf0e2302,0x2f2cd2a2a71f27b2,0x2286adf3c1b2a2a2,0x466f42df5e62993c,0xdf4335c1df1b9014,0xf031b01011e40531,0x67f2e0caf062e007,0xa30df0e0c9f0eb10,0xf0ab07c1df76c1df,0x60eb1eb12e0731d,0x1df74e070e090e06,0x1052df010e01018c,0xc1df840df9019b10,0x19b19b109b17b4b9,0x707077b840df010,0x71df1cf252df070e,0x71d1df30fec1df74,0xf30f0ccf931df50f,0x7030f3d1df72d1d,0x77352df071e07707,0x7227d1df0e7cb200,0xdf4b2b0e74d1df0e,0x75d1df0e7cb20841,0x70bf70e02bf1df79,0xf030e03036d1df0e,0x5f904bcb4b03452d,0x831df4b339d1df8,0x85f32eadf3cb85f,208947]) (by decide +kernel)
def cap_d_10_11 : List EntM := decD cap_WS 256 10 [0xc04f01c10081a,0xc04d41c10081a,0xc06081c10081a,0xc24041c10081a,0xc28041c10081a,0xc80041c10081a,0xc54041c10081a,0xc64041c10081a,0x1b40c041c10081a,0x300c041c10081a,0x500c041c10081a,0x10c0c041c10081a,0x1200c041c10081a,0x440c041c10081a,0xc24041410084e]
set_option maxHeartbeats 0 in
theorem cap_l_10_11 : LevelM cap_T cap_d_10_11 := capStep cap_l_9 (decHints cap_H 594 [0xa9f1e0caf4e049f0,0x1df0a0dfeb5f0df0,0xdf0ab1e00e1df7fd,0xeb7eb0a0df00151,0xf700ed1df71e093e,0xf044f02b1ce01e1d,0x2e1df0e0b00a54d,0xb0e02b12b10c3f01,0x1df0b0070e095e09,0x1df0e0b2b2bce03e,0x3e01e2bc3f02b05e,0xdf0b004e1df71e09,0x5e024f0e0b8f06e1,0xb6f0df0097f0d5f9,0xae1df700f9f00e9e,0x7e0eb700ab0990e0,0x6fbcf504f0e07099,0x750e9fd1dfd8f0b8,0xe9f5fe1df20ee1df,0x31dfd02df250e90b,0xb0bab5990b941dfa,0xdf1d1df203e90b22,0xbeb202df275991f1,0xb0e9ebeb2bd1f2be,0xb990e2bebeb02b72,0xb5f1df0b2b2be4f2,0x863df0e92bb41df2,0x2bbc1df2b990e2b,0x2b996f1df2d1dfcb,0x571df95fce02b2b7,0xa54df0311df00e9,0xab0990e08f1df3b0,0xf2f1b009f1df3b00,0x9fee070992e091e0,0xcf1df3b0e9671dfd,0x651df0ab0990e0,0xe0f2f900df1df3b,0xaf7ae0af1df70099,0xf7fe1dff0febf0fd,0xe7eb8b2e0707b3,0xf77009001f778e07,0xf70e1df7f51df7f0,0xf0f1e7652dfae1d,0x2df22a02df771df2,0xdfd41df8b7f4f7d0,0xbab28b75f1df25e1,0xb4d1df7cf1df22b8,0x2df2708b7d1df28,0x2b77eb7202df2923,0x2b1e7752dfeb7eb7,0xb8b70b0b2bd7f2b0,0x71e2bfcf0e2b66f2,0xdf7df1df0bf5f72b,0x702b8d1df2b8b5d1,0xcb8bce02b2b92b8b,0xbf08b70f1dfd90df,0x8b2eadf7cb8b3e05,0xbf33e0d51df0ab0,0x8bee0908b70031e0,0x71f1dff90df871df,0x8b76f1df8b0e08b,0x70bf73e0e51df0ab,0x61df7acf700908b,0x7701f770e91e1df7,0x2df2799971df208b,0xdf8b202df259f230,0x851df7996e1df051,0xd1df7992b8bab28b,0xf0e908bbd1df28b6,0xb1052df0bb1bb1e5,0x16b0bb4dbb140f51,0xf14012df4742df23,0xd5540f5f02dfe02d,0x2df4141414bb1254,0xd2250d14d140f111,0xe3f94f4]) (by decide +kernel)
def cap_d_10_12 : List EntM := decD cap_WS 256 10 [0xc240414100886,0xc24041410085e,0xc24041410087a,0xc0414120c0a,0xc24041410580a,0xc24041410c00a,0xc24041410680a,0xc0415a8100a,0xc24041438100a,0xc2404158c100a,0xc240414a8100a,0xc24041c14100a,0xc2404d414100a,0xc25980414100a,0x300c240414100a]
set_option maxHeartbeats 0 in
theorem cap_l_10_12 : LevelM cap_T cap_d_10_12 := capStep cap_l_9 (decHints cap_H 712 [0x1d180f51b141bb1,0x2df00b1842df2310,0xb1012505580f5021,0x225010e010b1010,0x1d540bbb536ff3f,0xb6d1b152df0512df,0xb5942df2356d591,0xb06d56d1b612df05,0x12df712df2563f06,0xe01b0b206b6d1b04,0x6f6b06b6d1b026b0,0xb3452df01e340e34,0xf3b50b500e390f31,0x2df33b5590f5a12d,0x30ba1f0b50b5d391,0xb4fa4f4e30e3b50e,0x490dfe12df014101,0xb010e017b4bd12df,0xb4b0101414101016,0x14bb1332dfbbbb17,0x412df0e6c322df0,0x6c7e9df6c1b10d5d,0x316b0bb0bb17e9df,0xc41c3f040a42dfbb,0x101d0014bb10bb16,0xb183f13f05d6c6c0,0x1922df41532dfccb,0x6bbdbd10f822df0,0xdcc1b100bb10da1f,0x410bb1b42dfcc31b,0x1a22df4148f040bd,0xf6b06bbd10f010e0,0x22df41732df33173,0xb22c1f2b22df3b1c,0xc1f331b101310e33,0x1414bb10331e42df,0xf313b13b1f5f30e4,0x3f380df33c1f33f1,0xf032df01014114f2,0x9b17b4bf22df5a0d,0x1016b01004141010,0x2df4bbf6b7b4b010,0xba32df832df0b401,0x932df0bdc0b0bfd0,0x4c22df44922df3e4,0x2df0e491b44041d4,0xb44632df3440443,0xcfd0b5dacdc70ffd,0xf1c6fd4f0cf4dca,0xc0f000ead2e01d07,0x1d0e0bb0b32df3b,0x30e01b070f100ad1,0xf00adad0e0caf5e0,0x1d6f0f721eff721e,0x32df01042df331ac,0x141310e302261f2c,0xf31b1e1f3101ac10,0x330bf32e01003161,0x35f25ff1cdf0361f,0x212df0832dfe02df,0xdf0142df3b000e90,0x622df0bb0e0322,0x4e090242df3b0099,0xf35e091b1e0c32df,0x4419f0e09900f32d,0xb5af0b00312df1e0,0xc3f040342df0b000,0x5f1bd5f4e0440044,0xf0e05af0b0034e0d,0xe0f2552df02ac2e6,0x336b06b642df0e32,0xf06b40e3e0f205d,0xb3036b1e0330233b,0xdaf300e0f33e0f31,0x42df2932df255f6b,0x712df22cd2652df1,0x2342df0d3912df3a,0xfcd24abb2a3a0dcd,0xcd230a1d2a3ab32d,0x42df2a3cd29cd1b2,0xec0df69f0a4]) (by decide +kernel)
def cap_d_10_13 : List EntM := decD cap_WS 256 10 [0x500c240414100a,0x10c0c240414100a,0xc24041c100a]
set_option maxHeartbeats 0 in
theorem cap_l_10_13 : LevelM cap_T cap_d_10_13 := capStep cap_l_9 (decHints cap_H 115 [0xdf242df0b4112df4,0x4a3a0b0b18f0b752,0xe4a22df5e4b12df,0x1f3a70f18f0bf5f3,0xfd5f1b4a3041d4ae,0x9f04542df4a344d5,0xea2f0e05d0debf9,0xd0d1e0c12df0a300,0x22df0bb0af1f3005,0x6e01b0a30bf36e0d,0xe9a32dff02dff8f,0x652dfa12df0612df,0x2df990722df422df,0x99752dfb22df082,0xf990252df352df0e,0x76f33f0552d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10 : List EntM := (((cap_d_10_0 ++ (cap_d_10_1 ++ cap_d_10_2)) ++ ((cap_d_10_3 ++ cap_d_10_4) ++ (cap_d_10_5 ++ cap_d_10_6))) ++ ((cap_d_10_7 ++ (cap_d_10_8 ++ cap_d_10_9)) ++ ((cap_d_10_10 ++ cap_d_10_11) ++ (cap_d_10_12 ++ cap_d_10_13))))
set_option maxRecDepth 16384 in
theorem cap_l_10 : LevelM cap_T cap_d_10 := (LevelM_append (LevelM_append (LevelM_append cap_l_10_0 (LevelM_append cap_l_10_1 cap_l_10_2)) (LevelM_append (LevelM_append cap_l_10_3 cap_l_10_4) (LevelM_append cap_l_10_5 cap_l_10_6))) (LevelM_append (LevelM_append cap_l_10_7 (LevelM_append cap_l_10_8 cap_l_10_9)) (LevelM_append (LevelM_append cap_l_10_10 cap_l_10_11) (LevelM_append cap_l_10_12 cap_l_10_13))))
def cap_d_11_0 : List EntM := decD cap_WS 256 11 [0xc041410081892,0xc0414100818da,0xc04141008194e,0xc041410081896,0xc041410084c1a,0xc04141008841a,0xc04141008781a,0xc0414106c081a,0xc04141058081a,0xc04141068081a,0xc04152810081a,0xc04143810081a,0xc0414a810081a,0xc04701410081a,0xc041c1410081a]
set_option maxHeartbeats 0 in
theorem cap_l_11_0 : LevelM cap_T cap_d_11_0 := capStep cap_l_10 (decHints cap_H 732 [0x41df311df1e680e6,0xf6630e6821df0e68,0xf6604f1e69b3df06,0xf6d16f42f1446694,0x60e3103f13e43352,0xdf0e64bf0e607f0e,0x72df81e630e6921,0xfe3f148466a4f1e6,0xf8489b433f3fbd46,0x60e3136f1484b87d,0x68cf0e680e649f0e,0xf0c1e621adf6630e,0xf01446613f66073d,0x11e40433b4fad26,0xe680e6b8f0e63301,0x6f66b21df0e688f0,0xf66d6f66472df66c,0x23f144079df36625,0xf13e43314fe0fd4f,0x1df9b6b1640e3196,0xdf19f4148435f406,0xf5bf9b19b17b4c51,0x31d21df9b9b1a41d,0xdf1899f8141df9b,0x17b4be6f40f69f7c,0x55f1dc0df818189b,0xbf16b1617b40f7b1,0x14b1d51dff8f2e1e,0xc31e21df0c91819b,0xc45f0c8d1241df0,0x8d0e176f4b33f80f,0x365f80f0c10c14b1,0xcbcdf33f51df7e36,0x3d41df8bf1e380e3,0xbd0df4bcb4bbcf0e,0x4b3b6f357f90f9bf,0x5f90f0e3cb90f4b,0xb069b3df06f662e3,0xc6f66b06021adf66,0x20dff6f0ebf435f0,0xc0809b6ba6f324f3,0xf6b0336b096b6b00,0x320df434320df086,0x6b16486f4d8f3030,0x5f41489b4461df9b,0xcf9b9b17b4161df7,0x5cf6c34f0c189b14,0x31931df9b9b17b4b,0x4b3df0c88341df9b,0xc0c10c189b1a3f81,0xf3414843164347b6,0x1601df331334361d,0x5fc1fd7fd9f177f8,0xf331421df1310e3a,0x9df30e8189b1a31d,0xf339fbdf31a7f15f,0x6072df8666b06e7,0xe80472df66b066b,0x30df44f0188ec0df,0xe80c4e8c7f387f6,0x8c9f301018830e89,0xf1e4886884844d3f,0x3af8d899f844561d,0x81afcb801dffd2bf,0x1e890e80c8877f3e,0xb8df9ffd88501df3,0x60e13184f82affdc,0xbdf31761df30e131,0xc1d11df3318d163,0x81310e3b9f61f98f,0xf3315fadf318d0e1,0xd3df30c30c1d31d,0x666b06004f6b7f33,0xd6f66b06073df0c,0x6b079f1941df0141,0xb101f4f356fe30df,0x10141418067f6b9,0x2f66f36b0316b091,0x941df026f00e3f04,0x23f861df096b060,0x90c45f0c3af7c0df,0x34f0c59fbd0dfabf,0x1cfb5f9ba9ffcf0,0x9939fd9f021df98,0x99aaf098f0c451df,0xf0e8f3dbf6bf7af0,0x27f9ec]) (by decide +kernel)
def cap_d_11_1 : List EntM := decD cap_WS 256 11 [0xc04d41410081a,0xc24041410081a,0xc28041410081a,0xc80041410081a,0xc54041410081a,0x1b40c041410081a,0x300c041410081a,0x500c041410081a,0x10c0c041410081a,0x440c041410081a,0xc041c10081a,0xc240414100a]
set_option maxHeartbeats 0 in
theorem cap_l_11_1 : LevelM cap_T cap_d_11_1 := capStep cap_l_10 (decHints cap_H 570 [0x61df048868008804,0x8847f8fcf0188049,0xc886cf4b521df5af,0x89801011e84b3df0,0x94f6a8f5af8830e,0x6b013f66b0a4f66b,0xf6b025f62f5df966,0xc8c9151df0f8f419,0x75f7cf36b07bf6b8,0xc00943809b6b490,0xf6b6b0338c3036b0,0x4f87ff3f24f52f32,0xacf673f8c8c956fb,0x801dfe6f6af14f6b,0xf98c9251dfabf33f,0x9521df5cf531df57,0xf8231df9b6f0df8c,0xf0c3cf8c9631dfa5,0x8c9731dfb9f7af9c,0x44dcf831df3f21df,0x88688c1e48b87df8,0x51df021df8d0e844,0x31dfcb88c8f88c93,0xe8f72df90e8a3f8b,0x8c9cb8d880c88c90,0x90e036f003f8838,0x9f55f096f6b0608c,0xcf8c8c9451df00cf,0x1df05f7af0ad0df0,0xf809b95f8c900ce3,0xf73df90c9f31dfa7,0x1df03c31df8c900c,0xf3666b0606060664,0xf651df04b47b079d,0xe3cbcdf36af390d,0x803343347b07b6b0,0x36b030063bdf304b,0xa6f36b033cc01ef3,0x61df7cf3f4f3c7f3,0x6f1af7b6b3c60e3b,0x531dfcd751df59f7,0x31df7b6cf7b3b6f3,0x1dfcd83c9b7b3c3b,0x3ecf3c0ce4f3c3e3,0x844dcf3c9cdccf3c,0xe86844c61df1e484,0x51df39f4b8dc0df0,0xbbf83c3631df18f8,0x31df18f5f9df36e8,0xc3880c83c5fadf3f,0x1df030e030388983,0xccb7b6b06003d6,0x4b3c3731dfa2faaf,0xf3cb7b00cecf029f,0xe9f2cf9b7b3c9fbd,0xc30d3df30c300c80,0x3d8f3641df09a2f3,0xef338c8c366f3c9f,0xf2af7b6b3c63cc01,0x3c38c9b51df27f65,0x7bdcf3ccbf09fccf,0x9b7b3ce7f38c9a8f,0x11df3cb7f38c983c,0x6df393641df3c0c2,0x3f44f46ff6f16f25,0x61df151df9e41df8,0x92bf69f651dfd4fe,0x97f751df9bf251df,0x351df9051df5f0df,0xdf551df9851dfd7f,0xdf9a51dfb41dfc41,0x1df561dfc51dfb51,0xc8c9e61df861dfd5,0x1dff51df6be51df8,0xf8c9961df161dfb6,0xc61df361df6b261d,0xf761df6b661df8c9,0x1f6ba61df8c9d61d,37364]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_11 : List EntM := (cap_d_11_0 ++ cap_d_11_1)
set_option maxRecDepth 16384 in
theorem cap_l_11 : LevelM cap_T cap_d_11 := (LevelM_append cap_l_11_0 cap_l_11_1)
def cap_d_12 : List EntM := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM cap_T cap_d_12 := capStep cap_l_11 (decHints cap_H 32 [0xf91f04f41f03f32f,0x83f84fc6fa4f8cf3,0xcd4f36f42f94fd3f,0x46f16f73f52fb4f8,0x13f8c23f06f26f8c,0x96f8c14fe3f]) (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := cap_l_12

def T_raw : Nat := 18432379872606946065
def wit : Circuit := ⟨[⟨.or, [3,1]⟩, ⟨.and, [4,1]⟩, ⟨.or, [4,0]⟩, ⟨.and, [2,3]⟩, ⟨.or, [1,9]⟩, ⟨.not, [10]⟩, ⟨.not, [8]⟩, ⟨.or, [2,12]⟩, ⟨.and, [13,5]⟩, ⟨.or, [6,12]⟩, ⟨.or, [11,7]⟩, ⟨.or, [14,16]⟩, ⟨.and, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 1) (p2 := 9) (p3 := 11) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_129117__k13_aux

theorem PEqualNP.Outside.V_meta_129117__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432379872606946065 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432379872606946065 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_129117__k13_aux.upper, PEqualNP.Outside.V_meta_129117__k13_aux.lower⟩
