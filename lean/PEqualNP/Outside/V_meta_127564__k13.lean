import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127564__k13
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
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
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
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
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
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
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
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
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
      rcases hd with h | ⟨h, _⟩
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
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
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
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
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
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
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
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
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
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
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
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0:=0xcccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xff00ff00ff00ff00
def w3:=0xffff0000ffff0000
def w4:=0xaaaaaaaaaaaaaaaa
def w5:=0xffaaffaaffaaffaa
def w6:=0xf000f000f000f000
def w7:=0xcc88cc88cc88cc88
def w8:=0xf000f000f000f0
def w9:=0xaa00aa00aa00aa
def w10:=0x3322332233223322
def w11:=0xcccc0000cccc0000
def w12:=0xfaa0faa0faa0faa
def w13:=0xc0c0c0c0c0c0c0c0
def w14:=0xff000000ff000000
def w15:=0xcc00cc00cc00cc00
def w16:=0xfffff0f0fffff0f0
def w17:=0xcc00cc00cc00cc
def w18:=0xff000000ff0000
def w19:=0xccc0ccc0ccc0ccc
def w20:=0xf0f00000f0f0000
def w21:=0xf0fff0f0f0fff0f0
def w22:=0xf000f000f000f00
def w23:=0xff0f0000ff0f0000
def w24:=0xf0f00000f0f0
def w25:=0x3322ffaa3322ffaa
def w26:=0xffccffccffccffcc
def w27:=0xcccc0000cccc
def w28:=0xf0f00000f0f00000
def w29:=0xcccccc00cccccc
def w30:=0xf000f0f0f000f0f0
def w31:=0x3300ff003300ff00
def w32:=0x3f2a3f2a3f2a3f2a
def w33:=0xc0c0c0c0c0c0c0c
def w34:=0x30f030f030f030f0
def w35:=0xfff00000fff0000
def w36:=0xccdd0000ccdd0000
def w37:=0x3f003f003f003f00
def w38:=0x3030f0f03030f0f0
def w39:=0xfcccfcccfcccfccc
def w40:=0xf0ff0000f0ff0000
def w41:=0xfff0fff0fff0fff0
def w42:=0x3030303030303030
def w43:=0x3300330033003300
def w44:=0xfaaafaaafaaafaaa
def w45:=0xc000c000c000c000
def w46:=0xf0f0f000f0f0f0
def w47:=0xf0550000f0550000
def w48:=0xffff00f0ffff00f0
def w49:=0xffffff00ffffff00
def w50:=0xeeeeaaaaeeeeaaaa
def w51:=0xf0000000f0000000
def w52:=0x3070307030703070
def w53:=0xffaa0000ffaa
def w54:=0xcccc0c0ccccc0c0c
def w55:=0xffff0faaffff0faa
def w56:=0xf0a0f0a0f0a0f0a
def w57:=0x5555000055550000
def w58:=0xccff0000ccff0000
def w59:=0xeeaaeeaaeeaaeeaa
def w60:=0xfafafafafafafafa
def w61:=0xffffaaaaffffaaaa
def w62:=0xffaaaaaaffaaaaaa
def w63:=0x5050505050505050
def w64:=0xc0ff0000c0ff0000
def w65:=0xff000000ff00
def w66:=0xcfcf0000cfcf0000
def w67:=0xffff0f00ffff0f00
def w68:=0x3f3f00003f3f0000
def w69:=0xff00ff00ff00ff0
def w70:=0xc0ccc0ccc0ccc0cc
def w71:=0xcc00cccccc00cccc
def w72:=0xff000f00ff000f00
def w73:=0x33ff000033ff0000
def w74:=0xafaaafaaafaaafaa
def w75:=0xcc0ccc0ccc0ccc0c
def w76:=0xf000ff00f000ff00
def w77:=0xf030f030f030f030
def w78:=0xccee00aaccee00aa
def w79:=0xeaeaeaeaeaeaeaea
def w80:=0xfffafffafffafffa
def w81:=0xffa0ffa0ffa0ffa
def w82:=0x3333000033330000
def w83:=0x5500550055005500
def w84:=0xaaa0aaa0aaa0aaa
def w85:=0xf322f322f322f322
def w86:=0xff003300ff003300
def w87:=0xee00aa00ee00aa
def w88:=0xfcfcfcfcfcfcfcfc
def w89:=0xfff0f000fff0f0
def w90:=0xc0d50000c0d50000
def w91:=0xccaaccaaccaaccaa
def w92:=0xf300f300f300f300
def w93:=0xff0fff00ff0fff00
def w94:=0xffff3f2affff3f2a
def w95:=0xcccc00cccccc00cc
def w96:=0xff00f000ff00f000
def w97:=0xcf0f0000cf0f0000
def w98:=0xf050f050f050f050
def w99:=0x3377000033770000
def w100:=0xc0d0c0d0c0d0c0d0
def w101:=0xcc000000cc000000
def w102:=0xccfcccfcccfcccfc
def w103:=0xfcfcf0f0fcfcf0f0
def w104:=0xffc0ffc0ffc0ffc0
def w105:=0xf00ff000f00ff00
def w106:=0xc0f0c0f0c0f0c0f0
def w107:=0xaaffaa00aaffaa
def w108:=0xc0cccc00c0cccc
def w109:=0xc0ccc0c0c0ccc0c0
def w110:=0xcc0c0c0ccc0c0c0c
def w111:=0xccfc00f0ccfc00f0
def w112:=0xffffccccffffcccc
def w113:=0xff00aa00ff00aa
def w114:=0xc880c880c880c88
def w115:=0xccc0c0c0ccc0c0c
def w116:=0x2a2a2a2a2a2a2a2a
def w117:=0xc0c00000c0c00000
def w118:=0xccccc0c0ccccc0c0
def w119:=0xeeeeeeeeeeeeeeee
def w120:=0xccc0cc00ccc0cc
def w121:=0xff00f000ff00f0
def w122:=0x2222aaaa2222aaaa
def w123:=0xc0eac0eac0eac0ea
def w124:=0xc0ffc0c0c0ffc0c0
def w125:=0xccffccccccffcccc
def w126:=0xff330000ff330000
def w127:=0xc0ccccc0c0ccccc
def w128:=0xccccccc0ccccccc
def w129:=0xfff00f00fff00f0
def w130:=0x22aa22aa22aa22aa
def w131:=0x3faa3faa3faa3faa
def w132:=0xbfaabfaabfaabfaa
def w133:=0xc0c0ccccc0c0cccc
def w134:=0xcc880000cc880000
def w135:=0xcf8f0000cf8f0000
def w136:=0xff0cff0cff0cff0c
def w137:=0xffccff00ffccff00
def w138:=0xfaaffaa0faaffaa
def w139:=0xfcc0fcc0fcc0fcc
def w140:=0x8c8c8c8c8c8c8c8c
def w141:=0xf0c0f0c0f0c0f0c0
def w142:=0xf0f000f0f0f000f0
def w143:=0xf0f0fcfcf0f0fcfc
def w144:=0xffccccccffcccccc
def w145:=0xaaaaaa00aaaaaa
def w146:=0xccc00cc0ccc00cc
def w147:=0xf0f0a0a0f0f0a0a
def w148:=0x4444444444444444
def w149:=0xa0f0a0f0a0f0a0f0
def w150:=0xbbaaffaabbaaffaa
def w151:=0xc000ccccc000cccc
def w152:=0xc8c8c8c8c8c8c8c8
def w153:=0xf000fcccf000fccc
def w154:=0xf0a0f0a0f0a0f0a0
def w155:=0xf0ccf0ccf0ccf0cc
def w156:=0xff22ffaaff22ffaa
def w157:=0xff50ff50ff50ff50
def w158:=0xfff0f0f0fff0f0f0
def w159:=0xffff3322ffff3322
def w160:=0xaaaaffaaaaaaffaa
def w161:=0xc0c0f0f0c0c0f0f0
def w162:=0xcf00cf00cf00cf00
def w163:=0xf0f03030f0f03030
def w164:=0xfcf0fcf0fcf0fcf0
def w165:=0xffaa0000ffaa0000
def w166:=0xffffc0c0ffffc0c0
def w167:=0xffffffaaffffffaa
def w168:=0xf0ccfc00f0ccfc
def w169:=0x322032203220322
def w170:=0xfcf00cc0fcf00cc
def w171:=0x3020f0f03020f0f0
def w172:=0xc080c080c080c080
def w173:=0xcccc8888cccc8888
def w174:=0xf0fcf0fcf0fcf0fc
def w175:=0xff55ff00ff55ff00
def w176:=0x50005000500050
def w177:=0xcc0ccc00cc0ccc
def w178:=0x3000300030003000
def w179:=0x33cc33cc33cc33cc
def w180:=0x8888888888888888
def w181:=0xa0a0a0a0a0a0a0a0
def w182:=0xaf00af00af00af00
def w183:=0xc044c044c044c044
def w184:=0xccc0ccc0ccc0ccc0
def w185:=0xcccc00c0cccc00c0
def w186:=0xcccc0ccccccc0ccc
def w187:=0xcfcccfcccfcccfcc
def w188:=0xcfff0000cfff0000
def w189:=0xf000f050f000f050
def w190:=0xf010f050f010f050
def w191:=0xf0f0fff0f0f0fff0
def w192:=0xf5f5f0f0f5f5f0f0
def w193:=0xfc88fc88fc88fc88
def w194:=0xfcccfcfcfcccfcfc
def w195:=0xff00ffccff00ffcc
def w196:=0xff0c0c0cff0c0c0c
def w197:=0xff2aff2aff2aff2a
def w198:=0xffff0f0affff0f0a
def w199:=0xffff0000ffff00
def w200:=0xa0a0a0a0a0a0a0a
def w201:=0xcff0c0c0cff0c0c
def w202:=0xf0f0f000f0f0f00
def w203:=0x30ff303030ff3030
def w204:=0x33003f0033003f00
def w205:=0x33f300f033f300f0
def w206:=0x3f2affaa3f2affaa
def w207:=0x8c888c888c888c88
def w208:=0xc000c0c0c000c0c0
def w209:=0xc0cc00ccc0cc00cc
def w210:=0xcc888888cc888888
def w211:=0xccc8ccc8ccc8ccc8
def w212:=0xcccccc00cccccc00
def w213:=0xcfaacfaacfaacfaa
def w214:=0xcfeecfeecfeecfee
def w215:=0xfc00fc00fc00fc00
def w216:=0xffcfccccffcfcccc
def w217:=0xffff3030ffff3030
def w218:=0xffff3300ffff3300
def w219:=0xea00ea00ea00ea
def w220:=0xee00ee00ee00ee
def w221:=0xfcfcfc00fcfcfc
def w222:=0xc000c000c000c00
def w223:=0xf0000000f000000
def w224:=0xfff0ccc0fff0ccc
def w225:=0x3033303030333030
def w226:=0x3330fff03330fff0
def w227:=0x3333f0f03333f0f0
def w228:=0x5000500050005000
def w229:=0xccd8ccd8ccd8ccd8
def w230:=0xeaaaeaaaeaaaeaaa
def w231:=0xf3003300f3003300
def w232:=0xf3770000f3770000
def w233:=0xf3ff0000f3ff0000
def w234:=0xfaaaffaafaaaffaa
def w235:=0xff00cc00ff00cc00
def w236:=0xff0fcc0cff0fcc0c
def w237:=0xffaa00aaffaa00aa
def w238:=0xffaaafaaffaaafaa
def w239:=0xffaafaaaffaafaaa
def w240:=0xffcc00ccffcc00cc
def w241:=0xffeeffaaffeeffaa
def w242:=0xffff0050ffff0050
def w243:=0xffff30f0ffff30f0
def w244:=0xf0000000f000
def w245:=0xc000c000c000c0
def w246:=0xccf0fc00ccf0fc
def w247:=0xccffcc00ccffcc
def w248:=0xfa00fa00fa00fa
def w249:=0xfc00f000fc00f0
def w250:=0xcfc0cfc0cfc0cfc
def w251:=0xe0a0e0a0e0a0e0a
def w252:=0xf0affaa0f0affaa
def w253:=0xf0ff0f00f0ff0f0
def w254:=0xfaa00aa0faa00aa
def w255:=0x3070f0f03070f0f0
def w256:=0x30f0303030f03030
def w257:=0x3333003033330030
def w258:=0x3c3c3c3c3c3c3c3c
def w259:=0x3ffa3ffa3ffa3ffa
def w260:=0x8888cccc8888cccc
def w261:=0xa0aaa0aaa0aaa0aa
def w262:=0xbbaabbaabbaabbaa
def w263:=0xc0f000f0c0f000f0
def w264:=0xcc00ff00cc00ff00
def w265:=0xcc0c0000cc0c0000
def w266:=0xcc88cccccc88cccc
def w267:=0xcc8ccc8ccc8ccc8c
def w268:=0xcccc0044cccc0044
def w269:=0xccdd0c88ccdd0c88
def w270:=0xcf000f00cf000f00
def w271:=0xcf8a0f0acf8a0f0a
def w272:=0xcfcfcccccfcfcccc
def w273:=0xdcdc5050dcdc5050
def w274:=0xf000ffaaf000ffaa
def w275:=0xf0aa00aaf0aa00aa
def w276:=0xf0aaf0aaf0aaf0aa
def w277:=0xf0f5f0f0f0f5f0f0
def w278:=0xf0fef0faf0fef0fa
def w279:=0xf300ff00f300ff00
def w280:=0xfaaaaaaafaaaaaaa
def w281:=0xfaeafaeafaeafaea
def w282:=0xfbaafbaafbaafbaa
def w283:=0xfc00fcfcfc00fcfc
def w284:=0xfc0cfc0cfc0cfc0c
def w285:=0xff00fff0ff00fff0
def w286:=0xff223322ff223322
def w287:=0xff30ff30ff30ff30
def w288:=0xffaabbaaffaabbaa
def w289:=0xffcc0000ffcc0000
def w290:=0xffeaffeaffeaffea
def w291:=0xffff00ccffff00cc
def w292:=0xffff3070ffff3070
def w293:=0xfffff000fffff000
def w294:=0x55000000550000
def w295:=0xaa0aaa00aa0aaa
def w296:=0xccc0c000ccc0c0
def w297:=0xfc00fc00fc00fc
def w298:=0xff002a00ff002a
def w299:=0xffcccc00ffcccc
def w300:=0xf0fff000f0fff00
def w301:=0xfcc00cc0fcc00cc
def w302:=0xfcf00000fcf0000
def w303:=0xfff0aaa0fff0aaa
def w304:=0xffff0f00ffff0f0
def w305:=0x2222222222222222
def w306:=0x3000303030003030
def w307:=0x303030f0303030f0
def w308:=0x3033f0f03033f0f0
def w309:=0x3303000033030000
def w310:=0x3322222233222222
def w311:=0x33223f2a33223f2a
def w312:=0x33aaffaa33aaffaa
def w313:=0x33ccffcc33ccffcc
def w314:=0x33ff30f033ff30f0
def w315:=0x3f2a2a2a3f2a2a2a
def w316:=0x3fcc3fcc3fcc3fcc
def w317:=0x4400440044004400
def w318:=0xc080f0f0c080f0f0
def w319:=0xc0aac0aac0aac0aa
def w320:=0xc0c4c0c4c0c4c0c4
def w321:=0xcc000c0ccc000c0c
def w322:=0xcc00cc88cc00cc88
def w323:=0xcc08cc08cc08cc08
def w324:=0xcc88ffaacc88ffaa
def w325:=0xccaa00aaccaa00aa
def w326:=0xcccc0c08cccc0c08
def w327:=0xcccccc88cccccc88
def w328:=0xccfc0000ccfc0000
def w329:=0xccff00f0ccff00f0
def w330:=0xcfdf0f0acfdf0f0a
def w331:=0xcfff00f0cfff00f0
def w332:=0xe0e0a0a0e0e0a0a0
def w333:=0xeeeeeaeaeeeeeaea
def w334:=0xeeeeeeaaeeeeeeaa
def w335:=0xefaaefaaefaaefaa
def w336:=0xf0050000f0050000
def w337:=0xf0303030f0303030
def w338:=0xf0c0ffccf0c0ffcc
def w339:=0xf0f0f000f0f0f000
def w340:=0xf0f50000f0f50000
def w341:=0xf3a23322f3a23322
def w342:=0xf3f30000f3f30000
def w343:=0xf5f0f5f0f5f0f5f0
def w344:=0xfcccffccfcccffcc
def w345:=0xfcf8cc88fcf8cc88
def w346:=0xff003f00ff003f00
def w347:=0xff0f3302ff0f3302
def w348:=0xff30fff0ff30fff0
def w349:=0xff33f030ff33f030
def w350:=0xff3f0000ff3f0000
def w351:=0xffc0ffccffc0ffcc
def w352:=0xffcc0f0cffcc0f0c
def w353:=0xffccf0c0ffccf0c0
def w354:=0xffccfcccffccfccc
def w355:=0xfff00000fff00000
def w356:=0xffffcc00ffffcc00
def w357:=0xc0c00000c0c0
def w358:=0xcc000000cc00
def w359:=0xccaa0000ccaa
def w360:=0x44004400440044
def w361:=0xa0f0f000a0f0f0
def w362:=0xaaa0aa00aaa0aa
def w363:=0xcf00cc00cf00cc
def w364:=0xee00ea00ee00ea
def w365:=0xeeeeee00eeeeee
def w366:=0xf0c0f000f0c0f0
def w367:=0xfafafa00fafafa
def w368:=0xff00c000ff00c0
def w369:=0xff00cc00ff00cc
def w370:=0x8aa08aa08aa08aa
def w371:=0xaaa00aa0aaa00aa
def w372:=0xc08cc880c08cc88
def w373:=0xc0c00000c0c0000
def w374:=0xcaa0caa0caa0caa
def w375:=0xccc0c8c0ccc0c8c
def w376:=0xcd80cd80cd80cd8
def w377:=0xe0e0a0a0e0e0a0a
def w378:=0xeee0aaa0eee0aaa
def w379:=0xeee0eee0eee0eee
def w380:=0xf0a0a0a0f0a0a0a
def w381:=0xf0f000c0f0f000c
def w382:=0xf3f00000f3f0000
def w383:=0xfaa00000faa0000
def w384:=0xfaafffa0faafffa
def w385:=0xfcccfcc0fcccfcc
def w386:=0xfcf00c00fcf00c0
def w387:=0x22222a2a22222a2a
def w388:=0x2a222a2a2a222a2a
def w389:=0x2e2a2e2a2e2a2e2a
def w390:=0x2e2e2a2a2e2e2a2a
def w391:=0x2eaa2eaa2eaa2eaa
def w392:=0x3000f0f03000f0f0
def w393:=0x3000ff003000ff00
def w394:=0x3010f0503010f050
def w395:=0x3020ffaa3020ffaa
def w396:=0x3030707030307070
def w397:=0x3030f0303030f030
def w398:=0x3050305030503050
def w399:=0x3070000030700000
def w400:=0x30ff30f030ff30f0
def w401:=0x30fff0f030fff0f0
def w402:=0x3232fafa3232fafa
def w403:=0x32fa32fa32fa32fa
def w404:=0x3300770033007700
def w405:=0x3300f3003300f300
def w406:=0x3300ffaa3300ffaa
def w407:=0x3322ff2a3322ff2a
def w408:=0x3322fffa3322fffa
def w409:=0x3333332233333322
def w410:=0x3333ff003333ff00
def w411:=0x33a2ffaa33a2ffaa
def w412:=0x33eeffaa33eeffaa
def w413:=0x33f3000033f30000
def w414:=0x33ff22aa33ff22aa
def w415:=0x3700370037003700
def w416:=0x3ccc3ccc3ccc3ccc
def w417:=0x3cfc3cfc3cfc3cfc
def w418:=0x3f0033003f003300
def w419:=0x3f00ff003f00ff00
def w420:=0x3f2f00003f2f0000
def w421:=0x3f3f2a2a3f3f2a2a
def w422:=0x4040404040404040
def w423:=0x5555505055555050
def w424:=0x5555550055555500
def w425:=0x5f005f005f005f00
def w426:=0x7300730073007300
def w427:=0x80aa80aa80aa80aa
def w428:=0x8800880088008800
def w429:=0x88cc88cc88cc88cc
def w430:=0x8ccc8ccc8ccc8ccc
def w431:=0xa0a0f0f0a0a0f0f0
def w432:=0xa2a2a2a2a2a2a2a2
def w433:=0xaaaafaaaaaaafaaa
def w434:=0xaaeaaaeaaaeaaaea
def w435:=0xaaff0000aaff0000
def w436:=0xaaffaaaaaaffaaaa
def w437:=0xaeaaaeaaaeaaaeaa
def w438:=0xaeaeaeaeaeaeaeae
def w439:=0xafaf0000afaf0000
def w440:=0xafafaaaaafafaaaa
def w441:=0xc00cc00cc00cc00c
def w442:=0xc080ffaac080ffaa
def w443:=0xc0c0c0ccc0c0c0cc
def w444:=0xc0c0ffeac0c0ffea
def w445:=0xc0cc0000c0cc0000
def w446:=0xc0ccccccc0cccccc
def w447:=0xc0d00000c0d00000
def w448:=0xc0d00050c0d00050
def w449:=0xc0d0fffac0d0fffa
def w450:=0xc0eec0eac0eec0ea
def w451:=0xc0f0c0c0c0f0c0c0
def w452:=0xc0ffc0f0c0ffc0f0
def w453:=0xc322c322c322c322
def w454:=0xc4c4c4c4c4c4c4c4
def w455:=0xc888c888c888c888
def w456:=0xccccfcccccccfccc
def w457:=0xccdd0050ccdd0050
def w458:=0xccddccccccddcccc
def w459:=0xcceec0eacceec0ea
def w460:=0xccfcfcfcccfcfcfc
def w461:=0xccff0c0cccff0c0c
def w462:=0xccffc0f0ccffc0f0
def w463:=0xcf0fcc00cf0fcc00
def w464:=0xcfce0f0acfce0f0a
def w465:=0xcfcfc0c0cfcfc0c0
def w466:=0xcffccffccffccffc
def w467:=0xcfff0faacfff0faa
def w468:=0xcfff0ffacfff0ffa
def w469:=0xeaeaaaaaeaeaaaaa
def w470:=0xee00ee00ee00ee00
def w471:=0xeeaaaaaaeeaaaaaa
def w472:=0xeeaaffaaeeaaffaa
def w473:=0xeeeaeeeaeeeaeeea
def w474:=0xf0003000f0003000
def w475:=0xf000f0c0f000f0c0
def w476:=0xf00f0000f00f0000
def w477:=0xf030f0f0f030f0f0
def w478:=0xf0550050f0550050
def w479:=0xf055f050f055f050
def w480:=0xf0a0f0f0f0a0f0f0
def w481:=0xf0f00050f0f00050
def w482:=0xf0f030f0f0f030f0
def w483:=0xf0f0c0c0f0f0c0c0
def w484:=0xf0fff0faf0fff0fa
def w485:=0xf3ccf3ccf3ccf3cc
def w486:=0xf3f0f3f0f3f0f3f0
def w487:=0xf3f23322f3f23322
def w488:=0xf3f2fffaf3f2fffa
def w489:=0xf3f3f0f0f3f3f0f0
def w490:=0xfa00fa00fa00fa00
def w491:=0xfc3cfc3cfc3cfc3c
def w492:=0xfcfc0000fcfc0000
def w493:=0xfcfef0fafcfef0fa
def w494:=0xfcfff0f0fcfff0f0
def w495:=0xfeaafeaafeaafeaa
def w496:=0xff00aa00ff00aa00
def w497:=0xff0a0f0aff0a0f0a
def w498:=0xff0eff0aff0eff0a
def w499:=0xff0f3000ff0f3000
def w500:=0xff0f3300ff0f3300
def w501:=0xff0ff000ff0ff000
def w502:=0xff22ff2aff22ff2a
def w503:=0xff3f3030ff3f3030
def w504:=0xffaaeeaaffaaeeaa
def w505:=0xffaf0000ffaf0000
def w506:=0xffcccfccffcccfcc
def w507:=0xffff00aaffff00aa
def w508:=0xffff3000ffff3000
def w509:=0xffff3f00ffff3f00
def w510:=0xffff3faaffff3faa
def w511:=0xffffccaaffffccaa
def w512:=0x33cc000033cc
def w513:=0x3f2a00003f2a
def w514:=0xc000c000c000c
def w515:=0xf0000000f0000
def w516:=0x3000f0003000f0
def w517:=0x30f0f00030f0f0
def w518:=0x33303000333030
def w519:=0x3c003c003c003c
def w520:=0x3f0000003f0000
def w521:=0x88cc880088cc88
def w522:=0xa0cca800a0cca8
def w523:=0xaa88aa00aa88aa
def w524:=0xc000cc00c000cc
def w525:=0xc0c0c000c0c0c0
def w526:=0xc0f0f000c0f0f0
def w527:=0xcc000000cc0000
def w528:=0xeaeaea00eaeaea
def w529:=0xf0000000f00000
def w530:=0xf030f000f030f0
def w531:=0xf0fcfc00f0fcfc
def w532:=0xf0fff000f0fff0
def w533:=0xf200fa00f200fa
def w534:=0xf5f0f000f5f0f0
def w535:=0xffccaa00ffccaa
def w536:=0x3020f0a03020f0a
def w537:=0x30c030c030c030c
def w538:=0x332033203320332
def w539:=0x404040404040404
def w540:=0x500050005000500
def w541:=0x505000005050000
def w542:=0x8aa00aa08aa00aa
def w543:=0xc08cccc0c08cccc
def w544:=0xc0a0c0a0c0a0c0a
def w545:=0xc0e000a0c0e000a
def w546:=0xc4ccccc0c4ccccc
def w547:=0xcaaccaa0caaccaa
def w548:=0xcae00aa0cae00aa
def w549:=0xcc80cc80cc80cc8
def w550:=0xcfc0c0c0cfc0c0c
def w551:=0xe0e0e0e0e0e0e0e
def w552:=0xeaa0eaa0eaa0eaa
def w553:=0xeeeeeee0eeeeeee
def w554:=0xf0300000f030000
def w555:=0xf0c0f0c0f0c0f0c
def w556:=0xf0f0c0c0f0f0c0c
def w557:=0xfaa0aaa0faa0aaa
def w558:=0xfccffcc0fccffcc
def w559:=0xfff0f000fff0f00
def w560:=0xffff0000ffff000
def w561:=0xfffff000fffff00
def w562:=0x222222aa222222aa
def w563:=0x222a222a222a222a
def w564:=0x22aaeeaa22aaeeaa
def w565:=0x2322232223222322
def w566:=0x2322afaa2322afaa
def w567:=0x2aaa2aaa2aaa2aaa
def w568:=0x3000f0003000f000
def w569:=0x3020f0a03020f0a0
def w570:=0x3030ff303030ff30
def w571:=0x3030ffba3030ffba
def w572:=0x303f3030303f3030
def w573:=0x30f000f030f000f0
def w574:=0x30f030fc30f030fc
def w575:=0x30f0f0f030f0f0f0
def w576:=0x30f0fcfc30f0fcfc
def w577:=0x30fc30f030fc30f0
def w578:=0x30fcf0fc30fcf0fc
def w579:=0x30fff0fa30fff0fa
def w580:=0x31f530f031f530f0
def w581:=0x3222322232223222
def w582:=0x3222faaa3222faaa
def w583:=0x3232323232323232
def w584:=0x3300f3f03300f3f0
def w585:=0x3322772233227722
def w586:=0x3330333033303330
def w587:=0x3332333233323332
def w588:=0x3333ffaa3333ffaa
def w589:=0x33f033f033f033f0
def w590:=0x33ff330033ff3300
def w591:=0x33ffcc0033ffcc00
def w592:=0x33fff0f033fff0f0
def w593:=0x33ffff0033ffff00
def w594:=0x33ffffaa33ffffaa
def w595:=0x3722372237223722
def w596:=0x3c3cfcfc3c3cfcfc
def w597:=0x3cf03cf03cf03cf0
def w598:=0x3f000f003f000f00
def w599:=0x3f003f0c3f003f0c
def w600:=0x3f00ffcc3f00ffcc
def w601:=0x3f0a3f0a3f0a3f0a
def w602:=0x3f0cff0c3f0cff0c
def w603:=0x3f0f00003f0f0000
def w604:=0x3f0f33003f0f3300
def w605:=0x3f0fff003f0fff00
def w606:=0x3f0fff0a3f0fff0a
def w607:=0x3f1500003f150000
def w608:=0x3f2a00003f2a0000
def w609:=0x3f2a0f0a3f2a0f0a
def w610:=0x3f2fffaa3f2fffaa
def w611:=0x3f303f303f303f30
def w612:=0x3f330f003f330f00
def w613:=0x3f3b0f0a3f3b0f0a
def w614:=0x3f3f30303f3f3030
def w615:=0x3f3f3f003f3f3f00
def w616:=0x3f3fc0c03f3fc0c0
def w617:=0x3f3ff0f03f3ff0f0
def w618:=0x3f3fff003f3fff00
def w619:=0x3f7f00003f7f0000
def w620:=0x3fc03fc03fc03fc0
def w621:=0x4444000044440000
def w622:=0x5050000050500000
def w623:=0x50dcdcdc50dcdcdc
def w624:=0x50f050f050f050f0
def w625:=0x5454545454545454
def w626:=0x5500000055000000
def w627:=0x5550555055505550
def w628:=0x7030703070307030
def w629:=0x7070303070703030
def w630:=0x7700330077003300
def w631:=0x8888cc888888cc88
def w632:=0x88aa00aa88aa00aa
def w633:=0x88cccccc88cccccc
def w634:=0x8a8a8a8a8a8a8a8a
def w635:=0x8c008c008c008c00
def w636:=0x8c8c88888c8c8888
def w637:=0x8c8ccccc8c8ccccc
def w638:=0x8caa8caa8caa8caa
def w639:=0xaa00aa00aa00aa00
def w640:=0xaa00ff00aa00ff00
def w641:=0xaaaaeaeaaaaaeaea
def w642:=0xaaaaeeaaaaaaeeaa
def w643:=0xaaaaeeeeaaaaeeee
def w644:=0xaaaafafaaaaafafa
def w645:=0xaaeeaaaaaaeeaaaa
def w646:=0xaaeeaaeeaaeeaaee
def w647:=0xaaeeeeeeaaeeeeee
def w648:=0xaafaaafaaafaaafa
def w649:=0xaeaeaaaaaeaeaaaa
def w650:=0xaeeeaeeeaeeeaeee
def w651:=0xafaaaaaaafaaaaaa
def w652:=0xafaaffaaafaaffaa
def w653:=0xb0b0b0b0b0b0b0b0
def w654:=0xb0f0b0f0b0f0b0f0
def w655:=0xbaaabaaabaaabaaa
def w656:=0xbaaaffaabaaaffaa
def w657:=0xbabababababababa
def w658:=0xc000cc00c000cc00
def w659:=0xc000f000c000f000
def w660:=0xc000f0f0c000f0f0
def w661:=0xc000ff00c000ff00
def w662:=0xc004c004c004c004
def w663:=0xc0800000c0800000
def w664:=0xc0c000c0c0c000c0
def w665:=0xc0c08080c0c08080
def w666:=0xc0c0c000c0c0c000
def w667:=0xc0c0c4c4c0c0c4c4
def w668:=0xc0c0ccc0c0c0ccc0
def w669:=0xc0c0ccc8c0c0ccc8
def w670:=0xc0c0ffc0c0c0ffc0
def w671:=0xc0c40044c0c40044
def w672:=0xc0e000a0c0e000a0
def w673:=0xc0ea00aac0ea00aa
def w674:=0xc0ff00aac0ff00aa
def w675:=0xc0ff00f0c0ff00f0
def w676:=0xc0ff80aac0ff80aa
def w677:=0xc0ffc0eac0ffc0ea
def w678:=0xc4c0c4c0c4c0c4c0
def w679:=0xc4c4c0c0c4c4c0c0
def w680:=0xc800c800c800c800
def w681:=0xc8aac8aac8aac8aa
def w682:=0xc8c88888c8c88888
def w683:=0xc8c8ccccc8c8cccc
def w684:=0xc8ccc8ccc8ccc8cc
def w685:=0xc8ff0000c8ff0000
def w686:=0xcaaacaaacaaacaaa
def w687:=0xcc0000cccc0000cc
def w688:=0xcc000c00cc000c00
def w689:=0xcc008800cc008800
def w690:=0xcc00c000cc00c000
def w691:=0xcc00cc0ccc00cc0c
def w692:=0xcc00cc44cc00cc44
def w693:=0xcc00ccc0cc00ccc0
def w694:=0xcc00fcf0cc00fcf0
def w695:=0xcc04cc04cc04cc04
def w696:=0xcc0ccc00cc0ccc00
def w697:=0xcc0ccccccc0ccccc
def w698:=0xcc40cc40cc40cc40
def w699:=0xcc440044cc440044
def w700:=0xcc44cc00cc44cc00
def w701:=0xccaa88aaccaa88aa
def w702:=0xccc0c0c0ccc0c0c0
def w703:=0xccc0cc00ccc0cc00
def w704:=0xccc0ccccccc0cccc
def w705:=0xccc0fff0ccc0fff0
def w706:=0xcccf0000cccf0000
def w707:=0xccdcccdcccdcccdc
def w708:=0xccdd0c08ccdd0c08
def w709:=0xccddcc88ccddcc88
def w710:=0xcceacceacceaccea
def w711:=0xcceeccaacceeccaa
def w712:=0xccf0ccf0ccf0ccf0
def w713:=0xccfc0cfcccfc0cfc
def w714:=0xccfe00faccfe00fa
def w715:=0xccff0c00ccff0c00
def w716:=0xccff0c0accff0c0a
def w717:=0xccffcc00ccffcc00
def w718:=0xccfffcfcccfffcfc
def w719:=0xccffffccccffffcc
def w720:=0xcddd0000cddd0000
def w721:=0xcececececececece
def w722:=0xcf0f8a0acf0f8a0a
def w723:=0xcf0fce0acf0fce0a
def w724:=0xcf8acf8acf8acf8a
def w725:=0xcfc0cfc0cfc0cfc0
def w726:=0xcfcc0f00cfcc0f00
def w727:=0xcfcf00c0cfcf00c0
def w728:=0xcfcf0f00cfcf0f00
def w729:=0xcfcfcf00cfcfcf00
def w730:=0xcffacffacffacffa
def w731:=0xcffecffecffecffe
def w732:=0xcfff0f00cfff0f00
def w733:=0xcfff0f0acfff0f0a
def w734:=0xd050d050d050d050
def w735:=0xd0d0d0d0d0d0d0d0
def w736:=0xd1d10000d1d10000
def w737:=0xd1d50000d1d50000
def w738:=0xd5d5c0c0d5d5c0c0
def w739:=0xdc50dc50dc50dc50
def w740:=0xdcdcdcdcdcdcdcdc
def w741:=0xdcdd0000dcdd0000
def w742:=0xe000e000e000e000
def w743:=0xe000eeeee000eeee
def w744:=0xe0e0e0e0e0e0e0e0
def w745:=0xe0ee00eee0ee00ee
def w746:=0xee0e0e0eee0e0e0e
def w747:=0xeeee0000eeee0000
def w748:=0xf000a000f000a000
def w749:=0xf000c000f000c000
def w750:=0xf000f030f000f030
def w751:=0xf000f0d0f000f0d0
def w752:=0xf000f300f000f300
def w753:=0xf000f500f000f500
def w754:=0xf000fc00f000fc00
def w755:=0xf000fc0cf000fc0c
def w756:=0xf010f010f010f010
def w757:=0xf0300000f0300000
def w758:=0xf030f000f030f000
def w759:=0xf030fcfcf030fcfc
def w760:=0xf0333030f0333030
def w761:=0xf050f000f050f000
def w762:=0xf0553050f0553050
def w763:=0xf0703070f0703070
def w764:=0xf0753070f0753070
def w765:=0xf0a00000f0a00000
def w766:=0xf0c0f000f0c0f000
def w767:=0xf0cc00ccf0cc00cc
def w768:=0xf0ccfcccf0ccfccc
def w769:=0xf0ccffccf0ccffcc
def w770:=0xf0f000c0f0f000c0
def w771:=0xf0f0a0a0f0f0a0a0
def w772:=0xf0f0fcf0f0f0fcf0
def w773:=0xf0f0fcfaf0f0fcfa
def w774:=0xf0fc0000f0fc0000
def w775:=0xf0fc00ccf0fc00cc
def w776:=0xf0fcf0f0f0fcf0f0
def w777:=0xf0fcfcfcf0fcfcfc
def w778:=0xf100f100f100f100
def w779:=0xf2f2f2f2f2f2f2f2
def w780:=0xf300f000f300f000
def w781:=0xf333f000f333f000
def w782:=0xf3370000f3370000
def w783:=0xf3fcf3fcf3fcf3fc
def w784:=0xf4f4f4f4f4f4f4f4
def w785:=0xf500f000f500f000
def w786:=0xf888fcccf888fccc
def w787:=0xfafa0000fafa0000
def w788:=0xfafaaaaafafaaaaa
def w789:=0xfaff0000faff0000
def w790:=0xfc00f000fc00f000
def w791:=0xfc0cfcfcfc0cfcfc
def w792:=0xfccc0cccfccc0ccc
def w793:=0xfcccf000fcccf000
def w794:=0xfcccf0ccfcccf0cc
def w795:=0xfcccf888fcccf888
def w796:=0xfcccfc0cfcccfc0c
def w797:=0xfccd0000fccd0000
def w798:=0xfcd8fcd8fcd8fcd8
def w799:=0xfcf0fcfcfcf0fcfc
def w800:=0xfcfafcfafcfafcfa
def w801:=0xff00ffc0ff00ffc0
def w802:=0xff050000ff050000
def w803:=0xff0cff00ff0cff00
def w804:=0xff0f0c0cff0f0c0c
def w805:=0xff0f0f00ff0f0f00
def w806:=0xff0f3f0aff0f3f0a
def w807:=0xff10ff50ff10ff50
def w808:=0xff303030ff303030
def w809:=0xff333030ff333030
def w810:=0xff33ff00ff33ff00
def w811:=0xff3cff3cff3cff3c
def w812:=0xff505050ff505050
def w813:=0xff88cc88ff88cc88
def w814:=0xff8c8c8cff8c8c8c
def w815:=0xffaa0faaffaa0faa
def w816:=0xffc0c0c0ffc0c0c0
def w817:=0xffc8c8c8ffc8c8c8
def w818:=0xffccff0cffccff0c
def w819:=0xffccffc0ffccffc0
def w820:=0xffcfc0c0ffcfc0c0
def w821:=0xffcfff00ffcfff00
def w822:=0xffeeaaaaffeeaaaa
def w823:=0xffeefaeaffeefaea
def w824:=0xffeeffeeffeeffee
def w825:=0xfff0ff00fff0ff00
def w826:=0xffff00c0ffff00c0
def w827:=0xffff0aaaffff0aaa
def w828:=0xffff0c00ffff0c00
def w829:=0xffff0c0affff0c0a
def w830:=0xffff0ff0ffff0ff0
def w831:=0xffff2a2affff2a2a
def w832:=0xffff33ccffff33cc
def w833:=0xffffc0eaffffc0ea
def w834:=0xffffc0f0ffffc0f0
def w835:=0xfffff030fffff030
def w836:=0xfffff0c0fffff0c0
def w837:=0xffffffff00000000

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 9852337469565601978
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16,32,128,2048,32768]
def s1_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := []
def s1_d_3:=[[w4,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 9114861777597660798
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32,64]
def s2_QM : List Nat := [1,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 6 2 4 1365 4095 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,3,6,1,2,4,5,7,8,9,10,11,12,13,14]]
def s2_d_2:=[[w180,w119,w1],[w634,w0,w1],[w140,w4,w1],[w181,w0,w60],[w432,w0,w1],[w4,w653,w0],[w4,w13,w88],[w4,w454,w1],[w4,w0,w735],[w4,w0,w779],[w4,w0,w784],[w4,w721,w1],[w4,w740,w1],[w438,w0,w1],[w657,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 15 = s2_d_2.length := rfl
def s2_d_3:=[[w200,w4,w0,w1],[w33,w4,w0,w1],[w305,w4,w0,w1],[w42,w4,w0,w1],[w148,w4,w0,w1],[w63,w4,w0,w1],[w180,w4,w0,w1],[w181,w4,w0,w1],[w4,w13,w0,w1],[w4,w0,w119,w1],[w4,w0,w1,w60],[w4,w0,w1,w88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 15) (nx := s2_x_2) (decHints s2_P 18 [0x41b6a33b8952b70b,0x210210]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
theorem s2_n_3 : 12 = s2_d_3.length := rfl
def s2_d_4:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 12) (nx := s2_x_3) (decHints s2_P 12 [0x130b860a75492]) s2_cfg s2_l_3 s2_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 4611193429701836798
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (6148914691236517205,5,[1,2,3],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
def s3_Z : List SliceD := [(6148914691236517205,5,[1,2,3],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,4,5,6,7,8,9,10,11,12,13],[0,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,16,32,64,128,256,512,1024,2048,4096,8192]
def s3_QM : List Nat := [1,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 7 13 3 8 78536544841 549755813887 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0]]
def s3_d_5:=[[w4,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [0xcfe0]) s3_cfg (LevelN_nil true s3_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 12442509728149187756
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,32,128]
def s4_QM : List Nat := [1,2,16,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := []
def s4_d_2:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T : Nat := 12320910682756000508
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
def s5_Z : List SliceD := [(3689348814741910323,3,[0,2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def s5_QM : List Nat := [1,2,256,1024,4096,16384]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0]]
def s5_d_3:=[[w4,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 16928163402653428460
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
def s6_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,9,11,13,14,15],[0,1,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,512,2048,8192,16384,32768]
def s6_QM : List Nat := [1,2,16,256,1024,4096]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0]]
def s6_d_4:=[[w4,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 5 := lowSearch s6_B s6_l_4 (by decide +kernel)

def s7_T : Nat := 9404222468949967490
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,128]
def s7_QM : List Nat := [1,4,8,16,32,64]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,1,2,3]]
def s7_d_1:=[[w200,w180],[w305,w181]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 2 = s7_d_1.length := rfl
def s7_d_2:=[[w200,w4,w0],[w305,w4,w1],[w180,w4,w1],[w181,w4,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 2) (nx := s7_x_1) (decHints s7_P 4 [0x1010]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 4 = s7_d_2.length := rfl
def s7_d_3:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 4) (nx := s7_x_2) (decHints s7_P 4 [786]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7668058320836127338
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,32,64]
def s8_QM : List Nat := [1,4,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[0,1,2,3,4]]
def s8_d_1:=[[w4,w13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_1 : LevelN true s8_T 1 s8_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 0) rfl rfl (by decide +kernel)
def s8_x_1 := toC16 s8_d_1
theorem s8_n_1 : 1 = s8_d_1.length := rfl
def s8_d_2:=[[w33,w4,w0],[w42,w4,w1],[w4,w13],[w4,w13,w0],[w4,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 1) (nx := s8_x_1) (decHints s8_P 2 [0]) s8_cfg s8_l_1 s8_n_1 rfl (by decide +kernel)
def s8_x_2 := toC16 s8_d_2
theorem s8_n_2 : 5 = s8_d_2.length := rfl
def s8_d_3:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 5) (nx := s8_x_2) (decHints s8_P 5 [0x10243]) s8_cfg s8_l_2 s8_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 10995706271387654296
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
def s9_Z : List SliceD := []
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := fun _ h => by cases h
def s9_C : List (Nat × List (Nat × Nat × Nat)) := []
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,128]
def s9_QM : List Nat := [1,2,4,32,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 0 0 31 3 5 32 1057 32767 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0,1,2,3]]
def s9_d_1:=[[w583,w4],[w625,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_1 : LevelN true s9_T 1 s9_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 0) rfl rfl (by decide +kernel)
def s9_x_1 := toC16 s9_d_1
theorem s9_n_1 : 2 = s9_d_1.length := rfl
def s9_d_2:=[[w42,w4,w0],[w63,w4,w0],[w4,w0,w60],[w4,w0,w88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_2 : LevelN true s9_T 2 s9_d_2 := levelStep_fast (nl := 2) (nx := s9_x_1) (decHints s9_P 2 [16]) s9_cfg s9_l_1 s9_n_1 rfl (by decide +kernel)
def s9_x_2 := toC16 s9_d_2
theorem s9_n_2 : 4 = s9_d_2.length := rfl
def s9_d_3:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 4) (nx := s9_x_2) (decHints s9_P 4 [786]) s9_cfg s9_l_2 s9_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 9764515936781633410
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s10_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (18374966859414961920,4,[2,1,0],true) := mkSlice (w := 8) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[2,1,0],true),(1085102592571150095,3,[3,0,1],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_3
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,1,2)]),(1,[(0,0,1)]),(2,[]),(3,[]),(1,[(2,0,2)]),(1,[(2,0,2),(0,0,1)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,7,8,9,10,15],[0,2,3,4,5,6,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,128,256,512,1024,32768]
def s10_QM : List Nat := [1,4,8,16,32,64,2048,4096,8192,16384]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0,1,2,3,8,9,4,5,10,6,7]]
def s10_d_3:=[[w200,w180,w1,w2],[w180,w1,w60,w2],[w4,w152,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 3 [674]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
theorem s10_n_3 : 3 = s10_d_3.length := rfl
def s10_d_4:=[[w200,w4,w0,w1,w2],[w180,w4,w1,w2],[w4,w0,w1,w60,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 3) (nx := s10_x_3) (decHints s10_P 20 [0x3231e24532009412,0x12085]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := rfl
def s10_d_5:=[[w4,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decHints s10_P 20 [0xe161174871e050,0xe16115e]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 7957419012188434030
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64]
def s11_QM : List Nat := [1,16,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1:=[[w432,w0],[w4,w454]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2:=[[w200,w4,w0],[w33,w4,w0],[w181,w4,w0],[w4,w13,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [1]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3:=[[w4,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [0x1302]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 7996826110232522490
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (14757395258967641292,5,[0,2,3],false) := mkSlice (w := 2) s12_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (17361641481138401520,4,[3,1,0],true) := mkSlice (w := 4) s12_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
def s12_Z : List SliceD := [(14757395258967641292,5,[0,2,3],false),(17361641481138401520,4,[3,1,0],true),(18374966859414961920,4,[0,1,2],false),(6148914691236517205,3,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_3
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[]),(3,[]),(2,[(0,0,2)]),(1,[(0,0,1)]),(1,[(0,0,1),(2,0,2)]),(1,[(2,0,2)]),(0,[(3,0,1)]),(0,[(3,0,2)]),(0,[(0,1,2)]),(0,[(0,0,1)]),(0,[(0,0,2)]),(0,[(3,1,2)]),(1,[(0,0,2)]),(2,[(0,1,2)]),(0,[(3,0,1),(3,3,2)]),(0,[(3,0,2),(3,3,1)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14],[0,2,8,12,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384]
def s12_QM : List Nat := [1,4,256,4096,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 18 18 31 11 5 32 1162219258676257 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0,1,2,3,4,5,21,6,18,19,20,7,22,23,8,9],[26,27,31,10,24,25,28,11,12,29,30,37,13,14,15,16],[17,32,33,34,35,36,38]]
def s12_d_2:=[[w130,w149,w15],[w149,w15,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [7]) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
def s12_x_2 := toC16 s12_d_2
theorem s12_n_2 : 2 = s12_d_2.length := rfl
def s12_d_3:=[[w130,w83,w15,w1],[w34,w4,w15,w6],[w228,w4,w15,w1],[w63,w4,w15,w6],[w83,w149,w4,w15],[w83,w4,w15,w343],[w83,w15,w59,w1],[w425,w4,w15,w1],[w428,w59,w1,w2],[w149,w4,w15],[w149,w4,w15,w1],[w4,w654,w15,w2],[w4,w15,w734,w2],[w4,w15,w1,w44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 2) (nx := s12_x_2) (decHints s12_P 12 [0x708974494487]) s12_cfg s12_l_2 s12_n_2 rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 14 = s12_d_3.length := rfl
def s12_d_4:=[[w130,w4,w15,w1,w2],[w34,w4,w15,w1,w2],[w317,w4,w15,w1,w2],[w228,w4,w0,w1,w2],[w63,w4,w15,w1,w2],[w63,w4,w0,w6,w2],[w624,w4,w0,w1,w2],[w83,w149,w4,w0,w2],[w83,w4,w15,w1],[w83,w4,w0,w6,w1],[w83,w4,w0,w343,w2],[w425,w4,w0,w1,w2],[w428,w4,w15,w1,w2],[w181,w4,w15,w1,w2],[w149,w4,w0,w1,w2],[w149,w4,w0,w2],[w4,w182,w0,w1,w2],[w4,w45,w15,w1,w2],[w4,w15,w59,w1,w2],[w4,w15,w6,w1],[w4,w0,w1,w44,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 14) (nx := s12_x_3) (decHints s12_P 73 [0xa4dbeb5901810fb5,0x2ba11001b206060a,0xb40b27789b6bbb1b,0xb0b04ab05b4bab42,0xc1c4c446b45c0b4b,0x951165a7b109b5b3,0x7b00]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 21 = s12_d_4.length := rfl
def s12_d_5:=[[w63,w4,w0,w1,w2],[w83,w4,w0,w1,w2],[w181,w4,w0,w1,w2],[w639,w4,w0,w1,w2],[w4,w15,w1,w2],[w4,w0,w6,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 21) (nx := s12_x_4) (decHints s12_P 129 [0x38c006233b113b22,0xb0022b3b1b23b0e2,0xc6cab0e2bb64b114,0x5b04b0e030b0b037,0x323cb1132206b00,0x30042cb7b30e2eb0,0xe032c039b223db11,0x1b557ba8acfb0030,0xc00109559c5b2e0,0x8b6b02b263bc31e0,0x1e021e00c08b18b1,2]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
theorem s12_n_5 : 6 = s12_d_5.length := rfl
def s12_d_6:=[[w4,w0,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_6 : LevelN true s12_T 6 s12_d_6 := levelStep_fast (nl := 6) (nx := s12_x_5) (decHints s12_P 21 [0x1b2e19006822a1e1,0x2002b1100]) s12_cfg s12_l_5 s12_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 7 := lowSearch s12_B s12_l_6 (by decide +kernel)

def s13_T : Nat := 4385939617793047768
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (6148914691236517205,7,[2,1,4,3],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18446462603027742720,6,[3,2,1,0],true) := mkSlice (w := 16) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (281470681808895,5,[1,2,3,0],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (4919131752989213764,5,[2,3,4],false) := mkSlice (w := 2) s13_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (3689348814741910323,4,[2,3,4,0],false) := mkSlice (w := 0) s13_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (71777214294589695,4,[1,2,4,0],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (11574427654092267680,4,[1,3,4],false) := mkSlice (w := 5) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (6148820867675914240,4,[3,2,1],true) := mkSlice (w := 16) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s13_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (17361376567555522560,4,[1,3,0],true) := mkSlice (w := 20) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (361700864190383365,3,[1,4,3],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (4222189076152335,3,[1,4,0],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (3689292520605548544,3,[0,3,2],true) := mkSlice (w := 16) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (1095216660735,3,[1,2,0],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
def s13_Z : List SliceD := [(6148914691236517205,7,[2,1,4,3],false),(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,6,[3,2,1,0],true),(281470681808895,5,[1,2,3,0],false),(4919131752989213764,5,[2,3,4],false),(3689348814741910323,4,[2,3,4,0],false),(71777214294589695,4,[1,2,4,0],false),(6124988953138320640,4,[1,2,4],false),(11574427654092267680,4,[1,3,4],false),(12249977906276641280,4,[1,2,4],false),(6148820867675914240,4,[3,2,1],true),(12297641735351828480,4,[1,2,3],false),(17361376567555522560,4,[1,3,0],true),(361700864190383365,3,[1,4,3],false),(4222189076152335,3,[1,4,0],false),(3689292520605548544,3,[0,3,2],true),(1095216660735,3,[1,2,0],false)]
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_16
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(7,[]),(8,[]),(3,[]),(4,[]),(6,[]),(2,[]),(14,[]),(12,[]),(5,[]),(16,[]),(11,[]),(0,[]),(10,[]),(13,[]),(9,[]),(15,[]),(11,[(0,1,2)]),(4,[(0,0,1)]),(8,[(0,0,2)]),(7,[(0,0,2)]),(4,[(3,0,1)]),(7,[(0,1,2)]),(7,[(2,0,2)]),(12,[(3,1,2)]),(7,[(2,1,2)]),(8,[(0,1,2)]),(4,[(0,1,2)]),(11,[(2,1,2)]),(4,[(2,0,1)]),(4,[(2,1,2)]),(0,[(0,0,3)]),(2,[(0,0,1)]),(1,[(1,1,3)]),(2,[(1,0,2)]),(12,[(1,1,2)]),(1,[(3,1,3)]),(1,[(3,2,3)]),(4,[(3,0,2)]),(8,[(2,0,2)]),(4,[(3,1,2)]),(9,[(0,0,2)]),(0,[(0,2,3)]),(10,[(0,0,1)]),(8,[(2,1,2)]),(4,[(1,0,2)]),(1,[(0,1,3)]),(0,[(0,0,2)]),(0,[(3,0,3)]),(1,[(2,1,3)]),(2,[(2,0,2)]),(4,[(0,0,2)]),(10,[(2,0,1)]),(4,[(2,0,2)]),(4,[(3,0,1),(3,3,2)]),(1,[(3,2,3),(1,4,1)]),(0,[(3,0,2)]),(4,[(1,0,1),(0,0,1)]),(0,[(0,1,3)]),(0,[(0,0,3),(3,4,2)]),(0,[(3,0,3),(3,4,2)]),(4,[(1,0,1)]),(1,[(3,2,3),(3,4,1)]),(4,[(1,1,2)]),(1,[(2,1,2),(3,4,3)]),(9,[(2,0,2)]),(7,[(2,1,2),(3,3,0)]),(9,[(0,1,2)]),(1,[(2,1,2),(1,4,3)]),(4,[(2,0,1),(3,3,2)]),(10,[(0,0,2)]),(0,[(0,1,3),(3,4,0)]),(10,[(2,0,2)]),(4,[(3,0,1),(1,3,2)]),(12,[(1,2,1),(3,0,3)]),(0,[(0,1,3),(3,4,0),(3,5,2)]),(9,[(2,1,2)]),(0,[(0,2,3),(3,0,2)]),(0,[(3,0,2),(3,4,3)]),(1,[(3,1,3),(3,4,2)]),(0,[(0,0,2),(0,1,3)]),(0,[(0,0,2),(3,4,3)]),(2,[(1,0,2),(0,0,1)]),(4,[(3,0,2),(3,3,1)]),(4,[(3,1,2),(1,3,0)]),(4,[(3,1,2),(3,3,0)]),(4,[(2,0,2),(3,3,1)]),(0,[(0,1,3),(0,4,0)]),(0,[(0,1,3),(0,4,2)]),(0,[(0,1,3),(3,4,2)]),(0,[(0,2,3),(0,1,3)]),(0,[(3,0,3),(0,1,3)]),(0,[(0,2,3),(3,0,3)]),(2,[(1,2,0),(0,1,4)]),(12,[(3,0,2)]),(0,[(0,1,3),(2,4,0)]),(0,[(3,0,2),(0,1,3)]),(1,[(3,1,3),(1,4,2)]),(0,[(0,1,3),(1,4,0)]),(0,[(0,3,2),(1,0,4)]),(9,[(2,1,2),(3,3,0)]),(0,[(0,1,3),(0,0,2),(3,5,3)]),(0,[(0,1,3),(3,4,2),(0,3,2)]),(0,[(3,0,3),(0,4,2)]),(0,[(3,0,3),(1,4,2)]),(1,[(1,1,3),(0,1,3)]),(1,[(2,1,3),(1,4,2)]),(1,[(2,2,3),(1,4,1)]),(1,[(3,3,2),(3,4,1)]),(2,[(0,0,1),(2,0,2)]),(10,[(2,0,1),(0,0,2)]),(0,[(0,1,3),(0,4,0),(1,4,0)]),(0,[(0,1,3),(2,4,0),(3,5,2)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,6,7,10,12,13,14,15,16,18,19,20,22,23,26,27,28,29],[0,1,2,5,8,9,17,21,24,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,64,128,1024,4096,8192,16384,32768,65536,262144,524288,1048576,4194304,8388608,67108864,134217728,268435456,536870912]
def s13_QM : List Nat := [1,2,4,32,256,512,131072,2097152,16777216,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 112 112 2047 19 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,262272]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,536870911]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0,1,6,3,2,4,9,7,10,5,8,12,16,14,15,13],[17,18,20,19,26,23,21,22,27,29,28,24,34,30,31,25],[32,33,35,40,36,37,11,41,53,45,44,39,46,47,48,54],[56,60,1220,57,62,38,55,50,52,58,63,42,59,164,61,115],[49,118,119,65,114,116,121,143,51,68,120,133,64,117,122,123],[126,127,139,141,156,157,358,429,112,131,136,140,142,152,160,170],[171,196,207,617,73,113,125,132,135,137,151,154,155,158,169,172],[174,194,211,268,384,396,447,450,606,66,67,78,124,129,130,138],[144,145,146,147,148,149,162,166,218,232,252,257,259,260,263,281],[290,297,338,344,388,395,69,70,72,128,134,150,159,161,163,173],[175,183,185,187,202,210,217,225,230,246,249,264,269,296,303,312],[372,375,383,385,390,427,430,442,482,487,497,503,757,1083,1141,1176],[74,165,167,168,180,186,193,203,204,209,212,213,219,227,229,233],[235,239,242,243,244,261,266,267,270,282,285,294,300,313,314,317],[322,332,345,347,354,367,370,371,373,386,389,391,393,394,403,412],[418,428,432,434,435,455,456,457,462,465,468,480,488,489,499,504],[573,641,1004,1721,1830,1834,1890,75,153,188,191]]
def s13_d_1:=[[w468,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_1 : LevelN true s13_T 1 s13_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 0) rfl rfl (by decide +kernel)
def s13_x_1 := toC16 s13_d_1
theorem s13_n_1 : 1 = s13_d_1.length := rfl
def s13_d_2:=[[w376,w36,w6],[w12,w7,w764],[w81,w36,w85],[w398,w7,w47],[w52,w7,w762],[w10,w468,w6],[w100,w269,w6],[w453,w1,w55],[w7,w47,w798],[w467,w1,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 1) (nx := s13_x_1) (decHints s13_P 6 [0xd1f1b1bd1f1b1b]) s13_cfg s13_l_1 s13_n_1 rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 10 = s13_d_2.length := rfl
def s13_d_3:=[[w522,w10,w1,w347],[w361,w12,w7,w47],[w9,w120,w0,w21],[w29,w12,w0,w16],[w46,w12,w7,w3],[w298,w32,w326,w1],[w535,w91,w0,w1],[w169,w45,w1,w55],[w169,w15,w1,w55],[w169,w7,w47,w1],[w19,w214,w1,w55],[w128,w12,w0,w16],[w376,w10,w6,w3],[w12,w38,w7,w3],[w12,w398,w7,w3],[w12,w52,w7,w135],[w12,w52,w7,w47],[w12,w52,w7,w55],[w12,w52,w7,w292],[w12,w52,w193,w3],[w12,w255,w7,w3],[w12,w34,w7,w3],[w12,w259,w7,w3],[w12,w318,w7,w3],[w12,w100,w85,w3],[w12,w453,w1,w3],[w12,w7,w98,w47],[w12,w7,w1,w232],[w12,w0,w51,w479],[w12,w0,w6,w478],[w12,w0,w189,w47],[w12,w36,w1,w85],[w12,w269,w6,w1],[w12,w269,w1,w2],[w138,w0,w6,w478],[w81,w10,w45,w3],[w81,w10,w36,w6],[w81,w10,w6,w336],[w81,w10,w85,w3],[w81,w0,w188,w5],[w81,w0,w85,w3],[w81,w0,w782,w5],[w81,w0,w797,w5],[w10,w408,w36,w6],[w10,w259,w6,w3],[w10,w100,w6,w55],[w10,w100,w6,w94],[w10,w449,w6,w3],[w10,w269,w6,w1],[w10,w467,w6,w1],[w25,w0,w457,w6],[w412,w0,w190,w3],[w32,w0,w751,w94],[w32,w0,w1,w806],[w259,w39,w5,w3],[w7,w0,w98,w47],[w7,w213,w47,w1],[w7,w6,w98,w47],[w7,w98,w47],[w0,w98,w232,w5],[w229,w36,w6],[w229,w6,w85,w3],[w36,w6,w85,w80]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 10) (nx := s13_x_2) (decHints s13_P 44 [0x1f1b70fbb70f1bdb,0x1ba2f40f1b1b40fd,0xbb0f1b70f1b1ba0f,0xf1b90f21fd1f1b1,0xb0f60f6b60f0e1b9,0xb40ff0f40fdb1b1b,0xd1f90fd1f5d1e1]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 63 = s13_d_3.length := rfl
def s13_d_4_0:=[[w359,w18,w91,w0,w1],[w24,w9,w17,w0,w40],[w24,w17,w12,w0,w3],[w24,w19,w12,w0,w3],[w53,w8,w10,w36,w1],[w53,w35,w10,w6,w1],[w53,w35,w10,w1,w2],[w53,w10,w73,w1,w2],[w53,w10,w420,w1,w2],[w53,w10,w68,w1,w2],[w53,w10,w100,w6,w3],[w53,w10,w36,w6,w1],[w176,w12,w0,w6,w47],[w361,w12,w0,w47,w5],[w9,w120,w18,w0,w1],[w9,w29,w22,w0,w16],[w9,w301,w0,w1,w3],[w9,w139,w0,w1,w67],[w9,w308,w0,w21,w2],[w9,w54,w0,w21,w2],[w9,w0,w21,w72],[w107,w10,w6,w1,w3],[w107,w99,w7,w1,w2],[w108,w102,w1,w23,w5],[w108,w102,w1,w5,w3],[w17,w254,w0,w1,w3],[w17,w12,w0,w47,w1],[w17,w12,w0,w1,w40],[w17,w12,w0,w1,w67],[w17,w12,w0,w1,w55],[w17,w12,w0,w3,w16],[w296,w4,w0,w21,w2],[w120,w4,w0,w21,w2],[w29,w12,w0,w1,w3],[w29,w0,w6,w5,w16],[w87,w31,w0,w190,w3],[w87,w31,w0,w1,w507],[w87,w31,w0,w278,w3],[w87,w226,w0,w1,w3],[w87,w227,w0,w1,w2],[w87,w412,w0,w1,w3],[w364,w204,w0,w1,w3],[w8,w12,w0,w6,w55],[w8,w12,w0,w47,w1],[w8,w10,w25,w36,w1],[w8,w10,w25,w1,w3],[w8,w407,w0,w1,w3],[w8,w407,w0,w1,w48],[w8,w25,w7,w1,w3],[w8,w25,w0,w36,w1],[w8,w25,w0,w154,w3],[w8,w25,w0,w1,w23],[w8,w25,w0,w1,w3],[w8,w25,w0,w1,w48],[w8,w411,w0,w1,w23],[w8,w411,w0,w1,w3],[w8,w32,w90,w0,w1],[w8,w32,w0,w1,w94],[w8,w0,w153,w5,w3],[w168,w0,w1,w23,w5],[w46,w56,w10,w2,w3],[w46,w12,w0,w5,w3],[w46,w10,w6,w5,w3],[w46,w7,w6,w5,w3],[w533,w25,w0,w1,w3],[w249,w25,w0,w1,w3],[w298,w32,w0,w1,w3],[w298,w32,w0,w1,w94],[w113,w25,w11,w0,w1],[w113,w4,w0,w270,w1],[w121,w25,w11,w0,w1],[w89,w0,w6,w5],[w169,w12,w45,w1,w3],[w169,w0,w6,w1,w55],[w169,w0,w47,w1,w5],[w169,w0,w1,w2,w55],[w538,w81,w0,w5,w3],[w372,w10,w1,w2,w3],[w543,w32,w90,w1,w2],[w33,w401,w4,w0,w2],[w114,w12,w45,w1,w3],[w114,w12,w15,w1,w3],[w114,w12,w7,w1,w3],[w114,w52,w6,w5,w3],[w114,w10,w6,w1,w3],[w114,w131,w6,w1,w3],[w114,w131,w1,w2,w3],[w547,w0,w1,w5,w3],[w549,w81,w0,w5,w3],[w146,w254,w0,w1,w3],[w375,w0,w189,w5,w3],[w19,w12,w183,w1,w3],[w19,w12,w7,w1,w3],[w19,w12,w0,w98,w3],[w19,w12,w0,w47,w1],[w19,w12,w0,w1,w3],[w19,w12,w0,w1,w55],[w19,w12,w0,w60,w3],[w19,w12,w0,w41,w3],[w19,w12,w0,w80,w3],[w19,w12,w0,w3,w16],[w19,w12,w214,w1,w3],[w19,w81,w0,w5,w3],[w19,w10,w6,w80,w3],[w19,w0,w6,w5,w242],[w19,w0,w6,w5,w48],[w128,w12,w0,w1,w3],[w128,w0,w6,w5,w16],[w128,w0,w44,w2,w16],[w378,w0,w1,w2,w827],[w56,w171,w10,w36,w2],[w56,w171,w10,w2,w3],[w56,w38,w10,w2,w3],[w56,w34,w10,w2,w3],[w252,w10,w36,w1,w2],[w20,w394,w0,w78,w2],[w20,w0,w78,w493,w2],[w383,w12,w7,w1,w3],[w12,w384,w0,w6,w3],[w12,w384,w0,w2,w3],[w12,w139,w0,w1,w3],[w12,w81,w0,w6,w3],[w12,w35,w10,w1,w3],[w12,w35,w7,w1,w3],[w12,w35,w0,w98,w3],[w12,w38,w0,w5,w3],[w12,w52,w7,w0,w3],[w12,w52,w7,w6,w3],[w12,w52,w7,w2,w3],[w12,w52,w7,w3],[w12,w34,w0,w5,w3],[w12,w10,w45,w1,w3],[w12,w10,w100,w6,w3],[w12,w10,w36,w6,w1],[w12,w10,w51,w1,w3],[w12,w10,w6,w98,w3],[w12,w10,w6,w47,w1],[w12,w10,w6,w1,w55],[w12,w10,w6,w1,w159],[w12,w10,w47,w1,w2],[w12,w10,w1,w85,w3],[w12,w10,w1,w14,w3],[w12,w10,w1,w2,w55],[w12,w99,w7,w1,w3],[w12,w63,w0,w6,w47],[w12,w45,w7,w1,w3],[w12,w45,w0,w1,w55],[w12,w45,w0,w80,w3],[w12,w151,w0,w1,w3],[w12,w183,w7,w1,w3],[w12,w15,w0,w1,w55],[w12,w71,w0,w1,w3],[w12,w75,w0,w1,w3],[w12,w134,w7,w1,w3],[w12,w7,w11,w1,w3],[w12,w7,w0,w47,w1],[w12,w7,w0,w1,w55],[w12,w7,w213,w1,w3],[w12,w7,w51,w1,w3],[w12,w7,w6,w98,w3],[w12,w7,w6,w47,w1],[w12,w7,w6,w1,w55],[w12,w7,w47,w1],[w12,w7,w47,w1,w2],[w12,w7,w47,w1,w3],[w12,w7,w1,w193,w3],[w12,w7,w1,w14,w3],[w12,w7,w1,w2,w55],[w12,w7,w1,w55],[w12,w0,w51,w16],[w12,w0,w6,w98,w47],[w12,w0,w6,w98,w55],[w12,w0,w6,w47,w60],[w12,w0,w6,w47,w80],[w12,w0,w6,w479,w3],[w12,w0,w6,w242],[w12,w0,w6,w48],[w12,w0,w189,w3],[w12,w0,w30,w3],[w12,w0,w98,w47,w2],[w12,w0,w98,w47,w5],[w12,w0,w98,w2,w55],[w12,w0,w1,w85,w3],[w12,w0,w1,w232,w5],[w12,w0,w1,w23],[w12,w0,w14,w16],[w138,w10,w6,w1,w3],[w138,w10,w1,w2,w3],[w138,w7,w6,w1,w3],[w138,w7,w1,w2,w3],[w138,w0,w6,w16],[w385,w4,w0,w2,w16],[w81,w178,w0,w5,w3],[w81,w10,w0,w6,w3],[w81,w10,w6,w3],[w81,w45,w0,w5,w3],[w81,w662,w0,w5,w3],[w81,w0,w731,w5,w3],[w81,w0,w6,w336,w5],[w81,w0,w336,w5],[w81,w0,w39,w5,w3],[w129,w0,w39,w5,w3],[w304,w0,w6,w5],[w388,w445,w0,w21,w2],[w116,w64,w0,w21,w2],[w389,w0,w737,w1,w2],[w390,w0,w736,w1,w2],[w171,w10,w36,w6,w5],[w171,w10,w6,w5,w3],[w171,w32,w90,w0,w2],[w38,w10,w6,w5,w3],[w38,w7,w6,w5,w3],[w308,w4,w109,w0,w2],[w52,w10,w7,w6,w3],[w52,w32,w7,w2,w3],[w52,w7,w135,w6,w5],[w52,w7,w6,w5,w292],[w52,w6,w193,w5,w3],[w255,w7,w6,w5,w3],[w34,w10,w6,w5,w3],[w34,w7,w6,w5,w3],[w579,w4,w0,w1,w2],[w204,w0,w1,w502,w3],[w31,w322,w1,w156,w3],[w31,w0,w50,w190,w3],[w10,w25,w36,w6,w1],[w10,w25,w6,w1,w3],[w10,w408,w36,w1,w2],[w10,w32,w100,w6,w3],[w10,w32,w90,w1,w2],[w10,w32,w1,w2,w94],[w10,w206,w36,w1,w2],[w10,w206,w1,w2,w3],[w10,w131,w6,w1,w3],[w10,w132,w64,w1,w2],[w10,w45,w6,w80,w3],[w10,w442,w1,w2,w3],[w10,w13,w1,w2,w94],[w10,w444,w1,w2,w3],[w10,w100,w1,w2,w94],[w10,w449,w1,w2,w3],[w10,w64,w1,w2,w5],[w10,w15,w1,w2,w198],[w10,w7,w135,w1,w2],[w10,w0,w6,w1,w55],[w10,w229,w6,w3],[w10,w36,w271,w1,w2],[w10,w36,w330,w1,w2],[w10,w36,w6,w80],[w10,w708,w1,w2],[w10,w97,w1,w2,w5],[w10,w271,w1,w2,w3],[w10,w464,w1,w2,w3],[w10,w330,w1,w2],[w10,w330,w1,w2,w3],[w10,w6,w274,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_0 : LevelN true s13_T 4 s13_d_4_0 := levelStep_fast (nl := 63) (nx := s13_x_3) (decHints s13_P 384 [0xf6b6b8bbb14c260f,0x2f1b1b81f16b1b16,0xcab80f2240f90fa,0xf2261b1b190f220c,0x36f636f40f240f90,0xfdb68f61bdbdb61b,0x21f820f2a0f0c0a0,0xf70f5de2f1b21b1b,0x3f1bf0fb0fbb70,0x7b1b171f1b0100ad,0x31f1bdcf1b22f02,0x2241f22f31fe2f66,0x1b01b1b4c011841f,0x6b2f0e011b001b00,0x1ff5f1b0e1f1b01b,0xe1b34f11e5f24f5,0xf1fa1f5d01f1b61f,0x1b001b1bc0f1b26f,0xc0ff1f81b1b54f2e,0x1f1bd2f164f0e1b8,0x11bc2f1f0f5d70f0,0x88f378fb0f61bb2f,0x33f33f01ba0f51f0,0x4f1bbb1b1bb0f88f,0xa2f4ce5f4c42f4c4,0x1bd60df01b1b0ebb,0x1b0c1ba0f11e1f1b,0x1b24fb20df1b4c1b,0xb1b241f202f1b22e,0x81f1b0002f1b00b1,0x12f1b0081f1b00,0xf52f0b44f0b1b61b,0x40f20021b61b0071,0xb274f1b1b01b01b2,0x1f84f22f1bf2f1b1,0x6fa4f1e1b0014f9,0xa4f1b84f94f1b84f,0x1bad1b21b1b61e1b,0x1b1b1b2f6b06b06b,0xb1b0c2fe1f34f61f,0x1b11b6b6b1b001f1,0xb6b8ad23f0113f88,0x3f6b84f91f5d1b06,0xd1b1b5d46f0016f2,0xb1b1b14f5d43f1b5,0x3f1b5d5d53f1b1b6,0xb6b881b94f13f1b4,0xb88116b6b80f80f6,0x116b6bd5f6]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4_1:=[[w10,w6,w1,w2,w55],[w10,w6,w1,w55],[w10,w6,w85,w80,w3],[w10,w274,w1,w2,w3],[w10,w275,w1,w2,w3],[w10,w1,w231,w5,w3],[w10,w1,w345,w2,w3],[w10,w1,w2,w497,w3],[w10,w1,w347,w5],[w311,w0,w36,w1,w2],[w25,w99,w7,w1,w2],[w25,w594,w0,w1,w2],[w25,w610,w0,w1,w2],[w25,w669,w1,w2,w3],[w25,w448,w0,w6,w3],[w25,w322,w1,w2,w3],[w25,w7,w36,w1,w2],[w25,w7,w6,w1,w3],[w25,w0,w457,w1,w2],[w25,w0,w6,w488,w3],[w25,w0,w6,w16],[w25,w0,w1,w136,w3],[w25,w0,w1,w93],[w25,w0,w21,w2],[w257,w0,w1,w23,w5],[w409,w32,w1,w2,w94],[w312,w7,w1,w2,w3],[w313,w150,w0,w1,w3],[w205,w0,w1,w23,w5],[w37,w323,w1,w197,w3],[w606,w4,w0,w1,w2],[w315,w90,w0,w1,w2],[w315,w0,w1,w2,w831],[w32,w90,w7,w1,w2],[w32,w90,w0,w6,w1],[w32,w90,w0,w1,w2],[w32,w90,w0,w277,w2],[w32,w90,w458,w1,w2],[w32,w323,w1,w2,w3],[w32,w7,w1,w2,w94],[w32,w326,w1,w2,w3],[w32,w326,w1,w2,w94],[w32,w0,w6,w1,w94],[w32,w0,w1,w346,w94],[w32,w0,w1,w2,w94],[w32,w0,w1,w195,w3],[w206,w7,w1,w2,w3],[w131,w7,w6,w1,w3],[w131,w7,w1,w2,w3],[w131,w0,w6,w1,w510],[w131,w0,w6,w80,w3],[w131,w0,w1,w2,w510],[w316,w132,w0,w1,w3],[w259,w0,w6,w5,w3],[w207,w4,w64,w1,w2],[w207,w132,w64,w1,w2],[w4,w64,w7,w1,w2],[w4,w674,w0,w1,w2],[w4,w675,w0,w21,w2],[w4,w321,w0,w21,w2],[w4,w71,w54,w21,w2],[w4,w110,w0,w21,w2],[w4,w0,w461,w21,w2],[w4,w0,w760,w21,w2],[w4,w0,w155,w14,w16],[w4,w0,w21,w2,w809],[w45,w1,w193,w5,w3],[w45,w39,w5,w80,w3],[w151,w1,w39,w5,w3],[w318,w7,w6,w5,w3],[w319,w7,w1,w2,w3],[w161,w7,w6,w5,w3],[w100,w6,w85,w5,w3],[w90,w0,w1,w2,w197],[w90,w0,w1,w2,w94],[w123,w211,w1,w2,w3],[w123,w0,w21,w2,w3],[w450,w0,w1,w2,w3],[w450,w0,w21,w2,w3],[w106,w7,w6,w5,w3],[w64,w7,w1,w2,w5],[w64,w0,w79,w21,w2],[w110,w1,w5,w26,w3],[w7,w325,w1,w2,w3],[w7,w58,w6,w1,w5],[w7,w97,w59,w1,w2],[w7,w97,w1,w2,w5],[w7,w213,w6,w1,w3],[w7,w188,w6,w1,w5],[w7,w6,w1,w85,w3],[w7,w6,w1,w232,w5],[w7,w763,w2,w5,w3],[w7,w275,w1,w2,w3],[w7,w1,w231,w5,w3],[w7,w1,w85,w2,w3],[w7,w1,w232,w2,w5],[w7,w1,w341,w2,w3],[w7,w1,w2,w286,w3],[w91,w0,w1,w14,w511],[w91,w0,w1,w2,w829],[w91,w0,w1,w2,w198],[w91,w0,w773,w2,w3],[w0,w78,w190,w2,w3],[w0,w78,w1,w21,w2],[w0,w78,w1,w498,w3],[w0,w78,w1,w807,w3],[w0,w78,w1,w348,w3],[w0,w78,w278,w2,w3],[w0,w78,w21,w2],[w0,w111,w1,w23,w5],[w0,w111,w1,w156,w3],[w0,w716,w1,w2,w5],[w0,w213,w6,w80,w3],[w0,w214,w6,w1,w55],[w0,w214,w47,w1,w5],[w0,w214,w1,w2,w55],[w0,w730,w6,w5,w3],[w0,w188,w6,w5,w80],[w0,w733,w1,w2,w5],[w0,w51,w39,w5,w16],[w0,w6,w98,w47,w5],[w0,w6,w85,w80,w3],[w0,w6,w39,w5,w242],[w0,w6,w39,w5,w48],[w0,w30,w39,w5,w3],[w0,w98,w47,w5],[w0,w47,w1,w39,w5],[w0,w1,w39,w23,w5],[w0,w1,w499,w5],[w0,w1,w500,w5],[w0,w1,w347,w5],[w0,w21,w86,w5],[w229,w36,w1,w2],[w36,w6,w1,w85,w5],[w36,w1,w85,w2,w5],[w36,w1,w487,w2,w5],[w36,w1,w2,w286,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4_1 : LevelN true s13_T 4 s13_d_4_1 := levelStep_fast (nl := 63) (nx := s13_x_3) (decHints s13_P 116 [0x1b1ba1fb20df0c0c,0x46f1e1b0c0c1b32f,0x1092f0014f06f53f,0xbd1fcb92fcbcbe0f,0xe1b1b4f81b81b6b8,0x92f6bdb1b0e6b4f1,0x881b21f0e8ad86b,0xc91fc4f1b0801b7b,0xf1f7bd2f5dc4f7bd,0x6060f71f7b07bdc8,0x5d05d61b31fd5f8b,0x2222f033f2d5ff2f,0xdbdb1e1b42f1b78f,0x8b6b88cb21c23ecb,0x53fc0f6b6b43f]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_d_4 : List (List Nat) := (s13_d_4_0 ++ s13_d_4_1)
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := (LevelN_append s13_l_4_0 s13_l_4_1)
def s13_x_4 := toC16 s13_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_4 : 393 = s13_d_4.length := by decide +kernel
def s13_d_5_0:=[[w512,w179,w4,w1,w2,w3],[w513,w32,w0,w1,w2,w3],[w359,w91,w0,w1,w2,w3],[w27,w9,w35,w0,w1,w2],[w27,w9,w0,w1,w2,w23],[w27,w9,w0,w21,w2],[w27,w8,w0,w6,w5,w3],[w27,w8,w0,w1,w23,w5],[w27,w18,w37,w4,w0,w1],[w27,w18,w0,w6,w1,w5],[w27,w84,w35,w0,w1,w2],[w27,w20,w34,w4,w0,w2],[w27,w170,w4,w0,w1,w2],[w27,w35,w0,w6,w1,w5],[w27,w35,w0,w1,w44,w2],[w27,w35,w0,w1,w2,w5],[w27,w73,w0,w1,w2,w5],[w27,w32,w0,w1,w2,w3],[w27,w68,w0,w1,w2,w5],[w27,w4,w124,w0,w1,w2],[w27,w4,w15,w0,w21,w2],[w27,w4,w71,w0,w21,w2],[w27,w4,w0,w463,w1,w2],[w27,w0,w1,w2,w23,w5],[w27,w0,w1,w2,w126,w5],[w27,w0,w1,w93,w5],[w27,w0,w21,w2,w5],[w24,w9,w17,w22,w0,w3],[w24,w9,w0,w40,w2],[w24,w9,w0,w21,w2],[w24,w17,w4,w0,w40,w2],[w24,w17,w0,w6,w5,w3],[w24,w18,w0,w6,w5],[w24,w19,w0,w6,w5,w3],[w24,w19,w0,w44,w2,w3],[w24,w12,w0,w6,w3],[w24,w12,w0,w2,w3],[w24,w139,w4,w0,w2,w3],[w24,w35,w0,w6,w5],[w24,w4,w71,w0,w21,w2],[w24,w4,w0,w125,w21,w2],[w24,w4,w0,w155,w2,w3],[w24,w4,w0,w40,w2,w26],[w24,w0,w6,w39,w5,w3],[w24,w0,w6,w5,w26,w3],[w24,w0,w276,w2,w3],[w24,w0,w40,w2,w5],[w65,w0,w1,w23,w5],[w53,w8,w10,w0,w1,w3],[w53,w8,w10,w1,w3],[w53,w35,w0,w6,w1,w5],[w53,w35,w0,w1,w2,w5],[w53,w10,w13,w1,w2,w3],[w53,w10,w100,w1,w2,w3],[w53,w10,w15,w1,w2,w3],[w53,w10,w0,w6,w1,w3],[w53,w10,w36,w1,w2],[w53,w10,w6,w1,w2,w3],[w53,w10,w6,w1,w3],[w53,w73,w0,w1,w2,w5],[w53,w32,w0,w1,w2,w3],[w53,w68,w0,w1,w2,w5],[w53,w91,w0,w1,w2,w3],[w53,w0,w58,w1,w2,w5],[w53,w0,w66,w1,w2,w5],[w518,w89,w4,w0,w1,w2],[w519,w258,w4,w1,w2,w3],[w176,w19,w0,w6,w5,w3],[w176,w12,w0,w6,w3],[w176,w0,w6,w39,w5,w3],[w521,w7,w1,w2,w5,w3],[w9,w108,w0,w1,w2,w23],[w9,w108,w0,w1,w2,w3],[w9,w17,w223,w0,w1,w3],[w9,w17,w22,w0,w1,w40],[w9,w17,w22,w0,w1,w67],[w9,w17,w22,w0,w3,w16],[w9,w17,w105,w0,w1,w3],[w9,w17,w20,w0,w1,w14],[w9,w17,w54,w1,w2,w3],[w9,w17,w0,w1,w40],[w9,w17,w0,w1,w40,w3],[w9,w17,w0,w1,w14,w16],[w9,w17,w0,w1,w72,w3],[w9,w17,w0,w1,w96,w3],[w9,w17,w0,w1,w158,w3],[w9,w177,w0,w1,w2,w3],[w9,w120,w0,w1,w72,w3],[w9,w120,w0,w1,w2,w3],[w9,w29,w22,w0,w1,w3],[w9,w29,w20,w0,w1,w2],[w9,w29,w0,w1,w2,w16],[w9,w29,w0,w1,w41,w3],[w9,w246,w0,w1,w2,w3],[w9,w8,w0,w143,w2,w3],[w9,w168,w0,w1,w2,w3],[w9,w18,w127,w0,w1,w2],[w9,w18,w70,w0,w1,w3],[w9,w18,w54,w0,w1,w2],[w9,w18,w0,w1,w72],[w9,w89,w0,w1,w2],[w9,w33,w0,w30,w2,w3],[w9,w33,w0,w1,w2,w23],[w9,w146,w0,w1,w2,w3],[w9,w115,w0,w30,w2,w3],[w9,w115,w0,w1,w2,w3],[w9,w19,w22,w0,w1,w3],[w9,w19,w0,w1,w41,w3],[w9,w128,w0,w1,w2,w3],[w9,w201,w0,w1,w2,w3],[w9,w22,w139,w0,w1,w3],[w9,w22,w71,w0,w1,w3],[w9,w22,w75,w0,w1,w3],[w9,w22,w0,w30,w3],[w9,w22,w0,w1,w23],[w9,w22,w0,w14,w16],[w9,w20,w95,w0,w1,w2],[w9,w20,w54,w0,w1,w2],[w9,w20,w0,w1,w72],[w9,w253,w0,w1,w2],[w9,w300,w0,w1,w2],[w9,w170,w0,w1,w2,w3],[w9,w69,w0,w1,w3],[w9,w129,w0,w1,w2,w3],[w9,w73,w0,w1,w41,w3],[w9,w314,w0,w1,w2,w3],[w9,w151,w0,w1,w2,w3],[w9,w13,w0,w21,w2,w3],[w9,w443,w0,w1,w2,w3],[w9,w209,w0,w1,w2,w3],[w9,w109,w0,w1,w2,w3],[w9,w109,w0,w21,w2,w3],[w9,w70,w0,w1,w40,w2],[w9,w70,w0,w1,w14,w3],[w9,w70,w0,w1,w2,w67],[w9,w446,w0,w1,w2,w3],[w9,w64,w0,w1,w2],[w9,w124,w0,w1,w2,w3],[w9,w15,w0,w1,w40],[w9,w15,w0,w1,w21,w3],[w9,w15,w0,w21,w3],[w9,w110,w0,w1,w2,w3],[w9,w11,w0,w1,w21,w2],[w9,w11,w0,w1,w348,w3],[w9,w11,w0,w21,w2],[w9,w0,w111,w1,w2,w3],[w9,w0,w270,w1,w3],[w9,w0,w97,w1,w2],[w9,w0,w153,w1,w2,w3],[w9,w0,w77,w2,w3,w16],[w9,w0,w28,w21,w2],[w9,w0,w1,w40,w2],[w9,w0,w1,w279,w3],[w9,w0,w1,w233,w2],[w9,w0,w1,w14,w240,w3],[w9,w0,w1,w2,w196,w3],[w9,w0,w1,w2,w23,w16],[w9,w0,w1,w2,w126,w16],[w9,w0,w1,w2,w349,w3],[w9,w0,w40,w21,w2],[w295,w17,w0,w1,w96,w3],[w295,w177,w0,w1,w2,w3],[w362,w120,w0,w1,w2,w3],[w145,w29,w0,w1,w2,w16],[w145,w89,w0,w1,w2],[w145,w110,w0,w1,w2,w3],[w145,w0,w1,w2,w196,w3],[w107,w29,w0,w1,w2,w3],[w107,w20,w0,w1,w2],[w107,w10,w1,w14,w2,w3],[w107,w10,w1,w2,w3],[w107,w7,w0,w1,w2,w3],[w107,w7,w1,w14,w2,w3],[w107,w7,w1,w2,w3],[w107,w0,w6,w1,w5,w3],[w107,w0,w1,w14,w26,w3],[w108,w8,w0,w1,w23,w5],[w108,w8,w0,w1,w5,w3],[w108,w4,w75,w1,w2,w23],[w108,w4,w102,w1,w2,w23],[w108,w4,w102,w1,w2,w3],[w108,w0,w1,w2,w23,w5],[w108,w0,w1,w2,w5,w3],[w17,w22,w12,w0,w1,w3],[w17,w20,w31,w4,w0,w1],[w17,w20,w4,w54,w1,w2],[w17,w20,w4,w0,w1,w86],[w17,w253,w4,w0,w1,w2],[w17,w12,w0,w6,w1,w3],[w17,w12,w0,w1,w3],[w17,w31,w150,w0,w1,w3],[w17,w31,w0,w1,w5,w3],[w17,w25,w0,w1,w2,w3],[w17,w37,w4,w64,w0,w1],[w17,w37,w132,w0,w1,w3],[w17,w37,w0,w1,w5,w3],[w17,w32,w0,w1,w2,w3],[w17,w4,w64,w0,w1,w2],[w17,w4,w0,w97,w1,w2],[w17,w4,w0,w6,w1,w40],[w17,w4,w0,w6,w14,w16],[w17,w54,w1,w2,w5,w3],[w17,w0,w6,w5,w3,w16],[w17,w0,w76,w1,w5,w3],[w17,w0,w1,w92,w282,w3],[w17,w0,w1,w92,w5,w3],[w17,w0,w1,w14,w237,w3],[w17,w0,w1,w86,w288,w3],[w17,w0,w1,w86,w5,w3],[w17,w0,w1,w96,w239,w3],[w17,w0,w1,w96,w5,w3],[w177,w0,w1,w96,w5,w3],[w177,w0,w1,w2,w239,w3],[w177,w0,w1,w2,w5,w3],[w296,w18,w4,w0,w1,w2],[w296,w89,w4,w0,w1,w2],[w120,w18,w4,w0,w1,w2],[w120,w20,w4,w0,w1,w2],[w120,w57,w4,w0,w1,w2],[w120,w0,w1,w2,w238,w3],[w120,w0,w1,w2,w5,w3],[w29,w8,w0,w1,w5,w3],[w29,w89,w4,w0,w1,w2],[w29,w199,w4,w0,w1,w2],[w29,w22,w4,w0,w2,w16],[w29,w20,w0,w1,w2,w5],[w29,w147,w4,w0,w1,w2],[w29,w202,w4,w0,w1,w2],[w29,w310,w1,w2,w62,w3],[w29,w10,w1,w2,w5,w3],[w29,w313,w4,w1,w2,w3],[w29,w4,w182,w0,w1,w3],[w29,w4,w0,w6,w2,w16],[w29,w4,w0,w1,w21,w2],[w29,w4,w0,w1,w192,w2],[w29,w4,w0,w1,w157,w3],[w29,w4,w0,w21,w2],[w29,w74,w0,w1,w2,w3],[w29,w210,w1,w2,w62,w3],[w29,w7,w1,w2,w5,w3],[w29,w0,w6,w1,w5,w3],[w29,w0,w1,w44,w2,w3],[w29,w0,w1,w86,w5,w3],[w29,w0,w1,w2,w237,w3],[w29,w0,w1,w2,w62,w16],[w29,w0,w1,w2,w288,w3],[w29,w0,w1,w2,w5,w3],[w29,w0,w1,w2,w5,w16],[w246,w20,w4,w0,w1,w2],[w246,w0,w1,w2,w5,w3],[w247,w20,w4,w0,w1,w2],[w247,w0,w1,w14,w5,w3],[w363,w4,w0,w76,w1,w3],[w219,w37,w0,w1,w3],[w219,w68,w0,w1,w2,w3],[w219,w11,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 393) (nx := s13_x_4) (decHints s13_P 788 [0xbd1f5025d1df84bf,0xdf1ecb22ab266cbc,0xc052f1b542fcb350,0xdf55ab1b5ab1c524,0xfcbad24242422d91,0x60cb2020e4cb350d,0x1ecbf7f6dbcb0e26,0xcb3cf21ccb21c266,0xfa2f90f0ecb1c1e,0xca2f2116ab22112d,0xc1c2f1e212e1f220,0x6f6290fa2f0c2110,0xf40f1b21b1b11266,0x61b1e12055f0e2d6,0x227e0df60e240f2,0xe290f261b20e120e,0x21b1b11263af6260,0x1dfb7f26bfa7f21b,0x121e1221e12e02ce,0xb20f0e02000e2e0f,0x10e011dba1f00d,0xbb21f124c11a0fdb,0x1dfb0f88e51df60f,0x70f83331ff0f8806,0x3386b9d88eb111b6,0x8cafa0f41f001188,0xf1b75f010060f801,0xb31f1001b1e11baa,0x1b0e121f1b0041f1,0x503b0f6b0270f8b1,0xf08d0df5b24ebeb0,0xe0f11df1b020e049,0xdf12ae1df314f1b1,0x5fe2f0eb0ebf8bc1,0x2fbb24f02f71fbbe,0x53ebb1180f5bb061,0x1f0caba2f0a2fbb5,0x261f261f64f51f55,0xf5e1f8ab0db810c5,0x2c2f265820b60b80,0xc2820b80b51f5562,0x72f011e20c22820,0x7f35f24f0e4f0e,0xe027f20223e055f2,0x2b20df65f2d0f223,0xab261f20022d0fab,0xb0b0e262820b60b,0x24e02820b60b1121,0xb1df220cb1df2012,0xdc5bb260eb1df00d,0xdc50dc5265dc2dc6,0x55bb56dc2dcbbbb5,0xdf6225e06050e26,0xad1df227d1df2635,0xb8b8b66cd1df68b0,0xb08b62234f6cb666,0xb64b225564b24b54,0x1bb12bb1b0e24b24,0x6bb212212bb2ab21,0x216ab112121bb511,0x611bb16bb65116ab,0xb80b252212bb6ab,0x2e02660b522440e2,0x1feb83e011ebeb,0x30e0eb68033004c8,0x1004c8f5f8eb2e03,0xf24c052f1b01f021,0x1fd2f0f1f021dbd2,0x1f02f0e4f05cb20f,0xf81f006020500197,0xfdc9ba5f90f12f44,0xdf7bfbbdc5b4a1d,0x91e2f12f61b50c15,0x5c0f90c240b8c0f5,0x29b29b559951f54f,0xb49cb261f4237f54,0x24b2274f2cb6eb89,0xcbcb22fa1dfc0f44,0x74f64f5ebf800522,0x24b24b0cb74f2252,0x2000b22004b4b]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1:=[[w528,w0,w1,w2,w3],[w87,w38,w0,w1,w2,w3],[w87,w31,w4,w0,w1,w3],[w87,w31,w0,w50,w1,w3],[w87,w31,w0,w1,w3],[w87,w13,w0,w1,w2,w3],[w87,w11,w0,w190,w2,w3],[w87,w11,w0,w1,w2,w507],[w87,w11,w0,w1,w2,w16],[w87,w11,w0,w1,w41,w3],[w87,w11,w0,w278,w2,w3],[w87,w0,w78,w1,w2,w3],[w364,w118,w0,w1,w2,w3],[w220,w105,w4,w0,w1,w3],[w8,w168,w0,w1,w5,w3],[w8,w19,w0,w6,w5,w3],[w8,w19,w0,w1,w5,w3],[w8,w56,w82,w0,w5,w3],[w8,w56,w11,w0,w5,w3],[w8,w12,w0,w6,w3],[w8,w12,w0,w1,w3],[w8,w35,w0,w1,w5,w3],[w8,w122,w31,w0,w1,w3],[w8,w31,w0,w50,w1,w3],[w8,w309,w0,w1,w23,w5],[w8,w10,w7,w1,w3],[w8,w10,w11,w1,w5,w3],[w8,w10,w36,w1,w5],[w8,w10,w36,w1,w5,w3],[w8,w10,w1,w5,w159],[w8,w25,w4,w0,w1,w3],[w8,w25,w11,w0,w1,w3],[w8,w25,w0,w1,w2,w3],[w8,w25,w0,w1,w5,w3],[w8,w25,w0,w1,w3],[w8,w82,w7,w1,w5,w3],[w8,w82,w0,w154,w5,w3],[w8,w82,w0,w1,w23,w5],[w8,w82,w0,w1,w5,w48],[w8,w257,w0,w1,w5,w48],[w8,w99,w7,w1,w5,w3],[w8,w99,w0,w1,w5,w3],[w8,w413,w0,w1,w5,w3],[w8,w205,w0,w1,w5,w3],[w8,w73,w0,w1,w5,w3],[w8,w32,w0,w1,w3],[w8,w68,w0,w1,w5,w3],[w8,w4,w0,w187,w40,w2],[w8,w4,w0,w755,w2,w3],[w8,w4,w0,w153,w2,w3],[w8,w4,w0,w143,w2,w23],[w8,w150,w11,w0,w1,w3],[w8,w265,w0,w1,w23,w5],[w8,w265,w0,w1,w5,w3],[w8,w134,w7,w1,w5,w3],[w8,w134,w0,w1,w5,w3],[w8,w7,w11,w1,w5,w3],[w8,w324,w0,w1,w5,w3],[w8,w11,w0,w154,w5,w3],[w8,w11,w0,w1,w23,w5],[w8,w11,w0,w1,w156,w3],[w8,w11,w0,w1,w5,w3],[w8,w11,w0,w1,w5,w48],[w8,w11,w0,w1,w241,w3],[w8,w268,w0,w1,w5,w3],[w8,w185,w0,w1,w5,w3],[w8,w185,w0,w1,w5,w48],[w8,w95,w0,w1,w5,w3],[w8,w54,w0,w1,w5,w3],[w8,w0,w36,w1,w5],[w8,w0,w36,w1,w5,w3],[w8,w0,w78,w1,w2,w3],[w8,w0,w328,w1,w5,w3],[w8,w0,w111,w1,w5,w3],[w8,w0,w58,w1,w5],[w8,w0,w58,w1,w5,w3],[w8,w0,w66,w1,w5],[w8,w0,w66,w1,w5,w3],[w8,w0,w6,w39,w5,w3],[w8,w0,w6,w5,w3,w112],[w8,w0,w163,w5,w3],[w8,w0,w1,w23,w5,w216],[w8,w0,w1,w23,w5,w112],[w8,w0,w1,w236,w5,w3],[w8,w0,w1,w5,w217],[w8,w0,w1,w5,w218],[w8,w0,w1,w5,w159],[w366,w0,w1,w5,w3],[w168,w4,w0,w1,w2,w23],[w168,w0,w1,w2,w5,w3],[w168,w0,w1,w5,w3],[w46,w380,w0,w2,w62,w3],[w46,w56,w0,w2,w5,w3],[w46,w147,w4,w0,w14,w2],[w46,w202,w4,w0,w2],[w46,w10,w4,w1,w2,w3],[w46,w10,w1,w2,w5,w3],[w46,w4,w7,w1,w2,w3],[w46,w4,w0,w21,w2],[w46,w7,w1,w2,w5,w3],[w46,w0,w6,w5,w3],[w46,w0,w1,w5,w26,w3],[w531,w4,w0,w1,w2,w23],[w534,w4,w0,w1,w2],[w248,w31,w4,w0,w1,w3],[w249,w31,w4,w0,w1,w3],[w249,w11,w0,w1,w5,w3],[w221,w18,w4,w0,w1,w2],[w221,w0,w1,w2,w62,w3],[w221,w0,w1,w2,w5,w3],[w18,w33,w38,w4,w0,w2],[w18,w127,w0,w1,w2,w5],[w18,w12,w0,w1,w3],[w18,w116,w37,w0,w1,w3],[w18,w25,w0,w1,w2],[w18,w37,w0,w79,w1,w3],[w18,w32,w0,w1,w2,w3],[w18,w4,w209,w0,w1,w2],[w18,w4,w321,w0,w1,w2],[w18,w4,w71,w54,w1,w2],[w18,w4,w110,w0,w1,w2],[w18,w4,w54,w0,w30,w2],[w18,w4,w54,w0,w21,w2],[w18,w4,w54,w125,w1,w2],[w18,w4,w0,w461,w1,w2],[w18,w4,w0,w1,w2,w196],[w18,w123,w0,w1,w2,w3],[w18,w106,w0,w1,w5,w3],[w18,w91,w0,w1,w3],[w18,w54,w0,w1,w2,w5],[w18,w0,w78,w1,w2],[w18,w0,w1,w86,w5],[w113,w38,w4,w0,w1,w2],[w113,w31,w4,w11,w0,w1],[w113,w37,w4,w0,w1,w3],[w113,w4,w117,w0,w1,w2],[w113,w4,w15,w0,w28,w1],[w113,w11,w0,w1,w5],[w368,w37,w4,w0,w1,w3],[w121,w31,w4,w11,w0,w1],[w121,w37,w4,w0,w1,w3],[w121,w4,w0,w162,w1,w3],[w121,w4,w0,w66,w1,w2],[w121,w11,w0,w1,w5],[w299,w4,w71,w0,w1,w2],[w299,w4,w0,w21,w2],[w89,w22,w4,w0,w2],[w89,w4,w321,w0,w1,w2],[w89,w4,w71,w0,w1,w2],[w89,w4,w0,w125,w1,w2],[w89,w4,w0,w718,w1,w2],[w89,w4,w0,w6,w2],[w89,w4,w0,w30,w2],[w89,w4,w0,w1,w2,w144],[w89,w4,w0,w21,w2],[w89,w0,w1,w2,w62],[w89,w0,w1,w2,w5],[w199,w4,w687,w0,w1,w2],[w199,w4,w0,w719,w1,w2],[w199,w4,w0,w1,w2,w144],[w536,w25,w0,w1,w2,w3],[w537,w179,w4,w1,w2,w3],[w169,w12,w0,w6,w1,w3],[w542,w0,w1,w279,w3],[w371,w146,w0,w1,w2,w3],[w84,w19,w22,w0,w1,w3],[w84,w19,w0,w1,w41,w3],[w84,w128,w0,w1,w2,w3],[w84,w69,w0,w1,w3],[w84,w129,w0,w1,w2,w3],[w84,w151,w0,w1,w2,w3],[w84,w0,w153,w1,w2,w3],[w84,w0,w1,w40,w2],[w372,w7,w1,w2,w5,w3],[w544,w91,w0,w1,w2,w3],[w33,w38,w0,w2,w5,w3],[w33,w34,w4,w0,w97,w2],[w33,w34,w0,w2,w5,w3],[w33,w25,w0,w1,w2,w3],[w33,w4,w64,w0,w1,w2],[w33,w4,w0,w97,w1,w2],[w33,w0,w30,w2,w5,w3],[w33,w0,w77,w2,w5,w3],[w127,w10,w1,w2,w5,w3],[w127,w4,w0,w1,w2,w175],[w127,w7,w1,w2,w5,w3],[w545,w0,w78,w1,w2,w3],[w546,w0,w1,w2,w5,w3],[w114,w12,w0,w6,w1,w3],[w114,w12,w0,w1,w2,w3],[w114,w12,w0,w1,w5,w3],[w114,w7,w6,w1,w5,w3],[w114,w7,w1,w2,w5,w3],[w114,w0,w6,w1,w5,w3],[w114,w0,w1,w2,w5,w3],[w374,w0,w1,w92,w3],[w374,w0,w1,w2,w3],[w548,w0,w1,w2,w3],[w146,w4,w272,w1,w2,w3],[w146,w0,w76,w1,w5,w3],[w146,w0,w1,w234,w2,w3],[w146,w0,w1,w2,w5,w3],[w115,w4,w71,w30,w2,w3],[w115,w4,w0,w30,w2,w3],[w115,w4,w0,w21,w2,w3],[w115,w4,w125,w30,w2,w3],[w115,w4,w125,w1,w2,w3],[w115,w0,w30,w2,w5,w3],[w115,w0,w1,w2,w5,w3],[w375,w4,w0,w189,w2,w3],[w19,w12,w4,w0,w1,w3],[w19,w12,w0,w6,w1,w3],[w19,w12,w0,w1,w2,w3],[w19,w12,w0,w1,w5,w3],[w19,w12,w0,w1,w3],[w19,w69,w4,w0,w1,w3],[w19,w69,w4,w0,w2,w3],[w19,w38,w4,w2,w3],[w19,w10,w6,w1,w5,w3],[w19,w10,w1,w2,w5,w3],[w19,w416,w4,w1,w2,w3],[w19,w417,w4,w1,w2,w3],[w19,w316,w4,w1,w2,w3],[w19,w63,w0,w6,w5,w3],[w19,w4,w182,w0,w1,w3],[w19,w4,w0,w6,w2,w48],[w19,w4,w0,w30,w2,w3],[w19,w4,w0,w1,w40,w2],[w19,w4,w0,w1,w2,w23],[w19,w4,w0,w1,w157,w3],[w19,w4,w0,w21,w2,w3],[w19,w4,w58,w1,w2],[w19,w4,w66,w1,w2],[w19,w4,w188,w1,w2],[w19,w74,w0,w6,w1,w3],[w19,w74,w0,w1,w2,w3],[w19,w7,w6,w1,w5,w3],[w19,w7,w1,w2,w5,w3],[w19,w0,w6,w1,w5,w3],[w19,w0,w6,w60,w5,w3],[w19,w0,w6,w5,w41,w3],[w19,w0,w6,w5,w80,w3],[w19,w0,w6,w5,w3,w16],[w19,w0,w276,w1,w2,w3],[w19,w0,w1,w92,w5,w3],[w19,w0,w1,w280,w2,w3],[w19,w0,w1,w44,w2,w3],[w19,w0,w1,w282,w2,w3],[w19,w0,w1,w2,w62,w3],[w19,w0,w1,w2,w5,w3],[w19,w0,w44,w2,w3,w16],[w128,w4,w0,w6,w2,w16],[w128,w0,w6,w1,w5,w3],[w128,w0,w1,w44,w2,w3],[w128,w0,w1,w2,w5,w3],[w550,w4,w0,w30,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 393) (nx := s13_x_4) (decHints s13_P 917 [0xc1120e601e24b800,0xf622f8c104051df8,0x1df6611694f84fa4,0x4f01b06d1df600db,0x6f06f2f0b94f0038,0xbd1dfa4f00bd1df0,0xcf000b060636d1df,0x5152fdbb20df11d,0x10049f1b1b01b6f,0x1603f1e0021df6,0xab0027f60e01007f,0xe0a3f0420f40113f,0x3dbdb11fbfb1e010,0xb35b0e8b6ba1f0db,0xf6b6bfbdbcb338b6,0xf6ba1f0db31e6b91,0xecb33cbcb31bcba0,0xdb6bcbfb871dfdb0,0xdbcbdbdbcbadcbcb,0xb0eb8b6068db06b1,0x8f666bb4fa1f32f6,0xdb26f6ba1fdb36f6,0x1df1b60a3f6b6bdb,0x112210e20a3f6088,0x942f71771188f33f,0xc4f0dd1df20f04c,0xfb032f020f32f78f,0xf36f0e0dd1dfb4f0,0xf0620f020f00ed1d,0x1b023f020f20f68,0xbdb6b33668b8b16f,0x20fdb06b6b26f0e6,0x5220dd1df6060b6b,0xb331e28b28b8b335,0x521b5be1df6b26b6,0xfdbdb22db2dbdb22,0xe233220dbdb0dbe0,0x2db2dbdb0f1dfdb0,0xbcbf7f60e23355db,0xecb331bcb62cb2c,0xecbdbcbcb2f1dfdb,0xdbdb220b255dbdb0,0xb05052fdbdb22db2,0xdb52fdb0b0b52cbc,0x45cbcb1cdbe0f0e,0x4c00122724c43f65,0x200c43f53f067f00,0x1e056f001e244c1f,0x5546f553f56f2112,0x760b0c4420c3f60c,0xcfcf0071b0df0114,0x55f20e035f00151,0xb26262ab66ab005,0x1e60bf6b1e6b71df,0x1f6bfa7f721828b8,0xf7b7f6bfa7fb7f7c,0x1f60050e00e2cb1d,0xf61e380f6b220d6d,0x268b2e6cd1df7d1d,0xf8525886856223cf,0x8c876b5b0df7d41d,0xb1bb16b79a1df912,0xf886b6b888b6b8b8,0x6b421918c890e898,0xb0df88228866b28b,0x3ccbcb0e27442e86,0x27449280b9a7f4e2,0x4220c0e266f21b0e,0xc2244a7fc0f2e24,0x220c2280e244220c,0x280e266f228820c8,0xd6ab210af1686eb8,0x6ab11218b0df76f5,0xb211b01224e072f1,0xc1df0821bb51e16b,0xdf50db0df10d1dfd,0xaf00206faf5263d1,0xc1df00ad6ad692fd,0x506368d1df0d1dfd,0x10010c0df6ab217b,0x1df1b0af01b8f6ab,0xdf1bcbf0163f7b72,0x1063f62f3c0dfac1,0x61b017bfc1df8dbf,0x6ab11217b681062f,0xac1656ab10012165,0x119c0df6ab1001,0x105e8f196f102041,0x3fd8f5b0af00a6f5,0xfc8f09f662055017,0xc0df0d0dfdc0df73,0x1e21040ff8f6622e,0x17d0df6262f2264b,0x26556470b6f5b67b,0xcbf0172f2655260e,0xfe8f72fdbf10d8f2,0xdf73f7d0df2cf0a6,0xdf2661f8f661b6d0,0xf19fd4f55219fcd0,0x55cd0d]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_2:=[[w250,w4,w0,w1,w2,w23],[w201,w4,w11,w0,w1,w2],[w201,w4,w0,w30,w2,w3],[w201,w0,w1,w2,w5,w3],[w251,w34,w4,w0,w2,w3],[w251,w34,w0,w59,w2,w3],[w377,w38,w0,w50,w2,w3],[w552,w0,w1,w2,w3],[w378,w0,w1,w2,w3],[w553,w4,w0,w1,w2,w3],[w22,w4,w0,w102,w1,w23],[w22,w4,w0,w273,w2,w3],[w22,w4,w0,w14,w26,w16],[w105,w10,w4,w1,w2,w3],[w105,w10,w1,w2,w5,w3],[w105,w4,w7,w1,w2,w3],[w105,w7,w1,w2,w5,w3],[w56,w38,w0,w2,w5,w3],[w56,w34,w4,w0,w2,w3],[w56,w34,w0,w2,w5,w3],[w56,w10,w100,w2,w3],[w56,w10,w15,w1,w2,w3],[w56,w10,w11,w1,w2,w3],[w56,w10,w36,w1,w2],[w56,w10,w36,w1,w2,w3],[w56,w10,w1,w14,w2,w3],[w56,w10,w1,w2,w159],[w56,w25,w0,w1,w2,w3],[w56,w161,w0,w2,w5,w3],[w56,w106,w0,w2,w5,w3],[w56,w91,w0,w1,w2,w3],[w56,w0,w58,w1,w2,w5],[w252,w10,w0,w1,w2,w3],[w252,w10,w1,w2,w3],[w20,w34,w4,w0,w2,w243],[w20,w25,w0,w1,w2],[w20,w4,w110,w0,w1,w2],[w20,w4,w54,w1,w2,w26],[w20,w4,w0,w111,w1,w2],[w20,w4,w0,w1,w72,w26],[w20,w4,w0,w1,w2,w240],[w20,w4,w0,w1,w2,w352],[w20,w123,w0,w1,w2,w3],[w20,w95,w0,w1,w2,w5],[w20,w0,w78,w1,w2],[w20,w0,w1,w14,w5,w26],[w20,w0,w1,w86,w5],[w20,w0,w1,w2,w237],[w381,w4,w0,w77,w2,w3],[w147,w38,w4,w11,w0,w2],[w147,w34,w4,w0,w2,w3],[w147,w31,w4,w0,w1,w2],[w147,w4,w101,w0,w1,w2],[w253,w4,w0,w1,w2,w26],[w300,w0,w1,w2,w5],[w382,w0,w1,w281,w2,w3],[w383,w12,w0,w1,w5,w3],[w254,w0,w76,w1,w3],[w254,w0,w1,w2,w3],[w557,w0,w1,w2,w3],[w12,w35,w4,w0,w1,w3],[w12,w35,w0,w1,w5,w3],[w12,w35,w0,w1,w3],[w12,w10,w0,w6,w1,w3],[w12,w10,w6,w1,w2,w3],[w12,w10,w6,w1,w3],[w12,w10,w1,w2,w3],[w12,w63,w0,w6,w3],[w12,w4,w0,w6,w47,w1],[w12,w4,w0,w6,w1,w55],[w12,w45,w0,w1,w5,w3],[w12,w45,w0,w1,w3],[w12,w183,w0,w6,w1,w3],[w12,w183,w0,w1,w2,w3],[w12,w183,w0,w1,w5,w3],[w12,w70,w0,w1,w2,w3],[w12,w15,w0,w1,w5,w3],[w12,w15,w0,w1,w3],[w12,w7,w0,w6,w1,w3],[w12,w7,w0,w1,w2,w3],[w12,w7,w0,w1,w3],[w12,w7,w6,w1,w2,w3],[w12,w7,w6,w1,w3],[w12,w7,w1,w2,w3],[w12,w7,w1,w3],[w12,w11,w0,w1,w5,w3],[w12,w0,w214,w6,w1,w3],[w12,w0,w51,w1,w5,w3],[w12,w0,w51,w1,w3],[w12,w0,w6,w98,w5,w3],[w12,w0,w6,w98,w3],[w12,w0,w6,w47,w1],[w12,w0,w6,w47,w1,w5],[w12,w0,w6,w1,w39,w3],[w12,w0,w6,w1,w2,w55],[w12,w0,w6,w1,w5,w55],[w12,w0,w6,w1,w26,w3],[w12,w0,w6,w1,w3],[w12,w0,w6,w1,w55],[w12,w0,w6,w60,w3],[w12,w0,w6,w41,w3],[w12,w0,w6,w80,w3],[w12,w0,w6,w3,w16],[w12,w0,w47,w1,w2],[w12,w0,w47,w1,w2,w5],[w12,w0,w47,w1,w5],[w12,w0,w47,w1,w5,w3],[w12,w0,w1,w40,w2],[w12,w0,w1,w14,w5,w3],[w12,w0,w1,w14,w3],[w12,w0,w1,w2,w5,w55],[w12,w0,w1,w2,w67],[w12,w0,w1,w2,w55],[w12,w0,w1,w165,w3],[w12,w0,w1,w5,w55],[w12,w0,w2,w3,w16],[w138,w4,w0,w1,w2,w3],[w138,w0,w6,w1,w5,w3],[w138,w0,w6,w1,w3],[w138,w0,w1,w2,w5,w3],[w138,w0,w1,w2,w3],[w301,w4,w0,w76,w1,w3],[w301,w4,w0,w1,w2,w3],[w139,w4,w0,w1,w40,w2],[w139,w4,w0,w1,w2,w67],[w139,w4,w0,w2,w3,w16],[w139,w0,w6,w1,w5,w3],[w385,w4,w0,w1,w2,w3],[w558,w4,w0,w1,w2,w3],[w302,w4,w0,w1,w2,w291],[w386,w4,w0,w77,w2,w3],[w386,w4,w0,w1,w2,w3],[w170,w4,w11,w0,w1,w2],[w170,w4,w0,w1,w2,w3],[w170,w0,w1,w2,w5,w3],[w69,w4,w441,w0,w1,w3],[w69,w4,w441,w0,w2,w3],[w69,w4,w70,w0,w2,w3],[w69,w4,w75,w0,w1,w3],[w69,w4,w0,w102,w1,w3],[w69,w4,w0,w187,w2,w3],[w69,w4,w0,w466,w1,w3],[w69,w4,w0,w466,w2,w3],[w69,w4,w0,w476,w1],[w69,w4,w0,w476,w2],[w69,w4,w0,w1,w39,w3],[w69,w4,w0,w1,w23],[w69,w4,w0,w40,w2],[w69,w4,w0,w39,w2,w3],[w69,w4,w0,w2,w67],[w69,w4,w0,w2,w830],[w69,w0,w6,w5,w3],[w81,w0,w6,w5,w3],[w81,w0,w5,w3],[w35,w10,w4,w1,w2,w3],[w35,w10,w6,w1,w5,w3],[w35,w10,w1,w2,w5,w3],[w35,w4,w7,w1,w2,w3],[w35,w4,w95,w0,w1,w2],[w35,w4,w54,w0,w1,w2],[w35,w4,w186,w0,w1,w2],[w35,w4,w186,w1,w2],[w35,w4,w0,w1,w157,w3],[w35,w4,w0,w1,w104,w3],[w35,w7,w6,w1,w5,w3],[w35,w7,w1,w2,w5,w3],[w35,w0,w79,w1,w2,w3],[w35,w0,w1,w39,w5,w3],[w35,w0,w1,w5,w26,w3],[w129,w42,w4,w0,w2,w3],[w129,w4,w11,w0,w1,w2],[w129,w4,w0,w1,w2,w23],[w129,w4,w0,w39,w2,w3],[w129,w0,w6,w5,w3],[w303,w4,w11,w0,w1,w2],[w224,w0,w6,w1,w5,w3],[w224,w0,w1,w44,w2,w3],[w224,w0,w1,w2,w5,w3],[w560,w4,w0,w1,w2],[w304,w4,w0,w6,w2],[w304,w4,w0,w1,w2],[w561,w4,w0,w1,w2],[w387,w204,w0,w1,w2,w3],[w122,w38,w0,w1,w2,w49],[w122,w31,w0,w1,w2,w16],[w122,w226,w0,w1,w2,w3],[w122,w0,w111,w1,w2,w3],[w130,w0,w97,w1,w2],[w130,w0,w1,w233,w2],[w564,w0,w59,w1,w2,w3],[w566,w0,w1,w2,w3],[w388,w109,w0,w21,w2,w3],[w116,w13,w0,w21,w2,w3],[w116,w64,w0,w1,w2],[w116,w64,w0,w1,w2,w3],[w116,w124,w0,w1,w2,w3],[w389,w0,w1,w2,w3],[w390,w0,w1,w2,w3],[w391,w0,w59,w1,w2,w3],[w391,w0,w1,w2,w3],[w178,w7,w6,w1,w5,w3],[w178,w0,w6,w5,w80,w3],[w306,w4,w0,w21,w2,w3],[w394,w0,w78,w1,w2,w3],[w569,w25,w0,w1,w2,w3],[w171,w10,w36,w1,w2,w5],[w171,w10,w1,w2,w5,w3],[w171,w0,w36,w1,w2,w5],[w395,w0,w66,w1,w2,w5],[w395,w0,w1,w2,w5,w3],[w307,w0,w334,w1,w2,w3],[w38,w10,w1,w2,w5,w3],[w38,w25,w0,w1,w2,w3],[w38,w596,w4,w0,w2,w3],[w38,w4,w7,w1,w2,w3],[w38,w4,w0,w1,w2,w175],[w38,w4,w0,w21,w2],[w38,w7,w1,w2,w5,w3],[w38,w0,w78,w1,w2,w3],[w38,w0,w332,w50,w2,w3],[w38,w0,w50,w1,w2,w49],[w38,w0,w6,w5,w3],[w38,w0,w1,w2,w156,w3],[w38,w0,w1,w2,w241,w3],[w571,w0,w1,w2,w5,w3],[w225,w4,w71,w21,w2,w3],[w225,w4,w0,w30,w2,w3],[w225,w4,w0,w21,w14,w2],[w308,w4,w0,w21,w2],[w572,w4,w13,w0,w2,w3],[w399,w4,w7,w1,w2,w3],[w399,w7,w1,w2,w5,w3],[w52,w10,w7,w1,w2,w3],[w52,w4,w7,w135,w1,w2],[w52,w4,w7,w6,w2,w3],[w52,w4,w7,w28,w2,w3],[w52,w4,w7,w1,w2,w292],[w52,w172,w7,w2,w5,w3],[w52,w13,w7,w2,w5,w3],[w52,w7,w0,w6,w5,w3],[w52,w7,w135,w1,w2,w5],[w52,w7,w6,w2,w5,w3],[w52,w7,w6,w5,w3],[w52,w7,w28,w2,w5,w3],[w52,w7,w1,w2,w5,w292],[w52,w0,w6,w5,w3],[w255,w4,w7,w1,w2,w3],[w255,w7,w1,w2,w5,w3],[w256,w4,w0,w21,w2,w3],[w34,w10,w1,w2,w5,w3],[w34,w417,w4,w0,w2,w3],[w34,w4,w0,w1,w137,w3],[w34,w4,w0,w143,w2,w3],[w34,w4,w0,w174,w2,w3],[w34,w4,w0,w40,w2],[w34,w4,w0,w21,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_2 : LevelN true s13_T 5 s13_d_5_2 := levelStep_fast (nl := 393) (nx := s13_x_4) (decHints s13_P 1423 [0xb10012146656104c,0xdd0df10012b1656a,0xdf1017bf2b4c0116,0x60df101bb157fb20,0xdf62460df1cc1df4,0x16d1c6f8065760e0,0x9af01388007b7b3e,0xdf1831c61df0c6f1,0xf761df6b6b7b80e0,0xb0e36b886b6bd61d,0x6bed0df6b7b6b886,0xf10e831e61df8b0e,0x43f180167f88fd0d,0xe8ad0e37b887b7b8,0xadcbad86b7b7bad1,0x7b628086eb21e8cb,0x66e1df6fbf037b05,0x92f85f92f28b7b53,0x1e12e0df810011e0,0x6681e6c71dfbb818,0xc280f6b66b86697f,0xdf660b61e38b0c0,0x822f7f2626029f4e,0x80020062680e2886,0x8264b8be81df96b2,0x9f1b4cab01080e28,0x219c0df56ab20e13,0x121e2f56ab100121,0xb01212b56ab10012,0xe0df59fab0011b01,0xbce0df1b0161b1ba,0x65555f266025f66a,0x461df062f56262ab,0xf0e089f6ab2150af,0x2e062f7af0e0071d,0x171df1bf6f7f0df1,0x9f189ff4f8f0df1b,0xe6f005f0dfaf0df9,0x14e07b7b1b1ae0df,0x7b1bf0df0e8ef0df,0xf0df1b10e010e7b0,0x11b02001df1b2e0d,0x1b7001dfc11df4c6,0x5f89f05f79f25b0e,0x5f8b0df0c0df57b1,0x652572f56201df21,0xf057b7b05c8f0526,0x50df79f1031505a9,0x207bb8f5337b07ba,0x266520e5006601df,0xd8f7b05f217b55b5,0xb00a50df0521337b,0xa9f7b7b63f57b07,0xe0df1100c9f83f7b,0x7b1b1bb9f1e1661e,0xe05babf0010e01b1,0x11df111dff01df0,0x9f17b63f511df05f,0x1b159f1b1bd9f006,0xdf711df11e010033,0xa50df0f0df1311,0x611df1b112e017b,0xe005f7b17f63f01b,0x1df1b39fa50df110,0xe1211df411df1b81,0xf1b1b901df1f0df2,0xe0df1311b1e1ff0d,0x1e1df5d61bb9f06d,0x6fe6fd9f1b21509f,0xab21b51b6ab1b1b4,0x2245f626525d4f56,0x7f0dff01df1cf1b0,0xc0df2e9fb11df5e0,0xb64c21bce0df200d,0xe6ec0df6e9ff9f6a,0x1df1cf1b1b6613f0,0x514ff9fbb8f0df01,0xb1b03fab0c1b872f,0x1b1b0cf6f111df61,0x72f56ab20e0e4f,0xe1b76f1e1df2165,0xd0df201df66b11df,0x1b1b0eab03fabab0,0xe8f4bc11df1b20e0,0x6ab20e04b11b4b00,0x5d5d206505a6f5,0xf0073f15ff9f1b02,0x61b111b01b1b049,0x5f621b6f8f6e11df,0x21dfbb6ab1216624,0x613f3e644f1e64c3,0xbf0df311df6bbbb8,0xbb1b1ba8fd7f1ebb,0x66de1df4c421df1b,0x2f0e4c211df4cc9f,0x1df0e1b4c1b4c66b,0x21661b1b05d0f041,0x50e12171f51e16ab,0x1df0df611df81065,0xb0e51b20e01b046f,0x265f62525564f56a,0xdf711df61b80b002,0x1e1211b1b0c0cef0,0xf652150e102f56ab,0x1b521df1b86f3e1d,0xab81f601df66ab88,0xb1b0abab1b1b0c2e,0x60e160e11b661b51,0xbab0b0b1b1b0b001,0xb811df1b83f1b4c1,0x1b114e1bb20df1e1,0x265f621b612f6006,0x2006ab4101210016,0xab1b21ba21df1af6,0xf6255256ab21b106,0x1dfd21df6022e21d,0x2262256bb006bbb2,0xf24f250df250df55,0x72e2727210037fe4,0xe02270e251225122,0x49f0e0500221b621,0x31df631df1e1b0e0,0x31df6d0df47f3,0xb049f231df0131df,0xecf531df8c0df1e1,0x31df2e1b1e0431df,0x110011e01e1b3e07,0x1f1b1bae0dfaaf00,0x99768060fcaf0102,0xf2101b59f0101e52,0x71b061bce1df4b1d,0x1162af4c026b21,0x61b61162af20e01b,0x2551ab6b31162621,0xdf01555e23af24b2,0xed1df468b8638e41,0xba001163b2264b0,0x31df1d50df668006,0x1df22dcdc221d0fb,0x4af3b002000e2c3,0x3b00a680e31df3b0,0xcf7bbbf1babfb3f6,0xf5d5e1df1b4e1df0,0xb69d1df0b347031d,0x1df6bb1f86829f30,0xdf3b61df0ed0dff3,0xeb3eb66bfd0df041,0xe0df5af3b61df068,0x44726b66376686b0,0xb6ad1df341df31e2,0xe21121e06641630,0x22de0df25af341df,0xf204eb30e630666b,0x34f6b22447241b1d,0x1df816b6b07441df,0x6ba11b08541df36,0xdf1b1641df0641df,0xe0741df8ee0df541,0x1df1e0110f0df1b0,0x941df741df0e1b84,0xf169f1541df3c0df,0xe011841df6b81f0d,0xb6b12111e21b1b21,0x61df830047a41df6,0x727943bc6fb41dfa,0x54755227]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_3:=[[w34,w4,w0,w233,w2],[w34,w7,w59,w1,w2,w3],[w34,w7,w1,w2,w5,w3],[w34,w0,w50,w1,w2,w3],[w34,w0,w6,w5,w3],[w574,w4,w0,w1,w2,w3],[w576,w4,w0,w1,w2,w3],[w577,w4,w0,w1,w2,w3],[w578,w4,w0,w1,w2,w3],[w203,w4,w208,w0,w2,w3],[w203,w4,w0,w30,w2,w3],[w203,w4,w0,w21,w2,w3],[w203,w0,w1,w2,w5,w3],[w400,w4,w0,w1,w2,w3],[w400,w4,w0,w21,w2,w3],[w401,w4,w0,w1,w2],[w580,w4,w0,w1,w2,w3],[w582,w0,w1,w2,w3],[w43,w7,w6,w1,w5,w3],[w43,w7,w1,w14,w5,w3],[w43,w0,w30,w5,w3],[w43,w0,w1,w2,w5,w198],[w43,w0,w1,w23,w5],[w204,w0,w333,w1,w2,w3],[w31,w10,w150,w1,w2,w3],[w31,w10,w36,w1,w2,w5],[w31,w10,w1,w2,w5,w3],[w31,w313,w4,w0,w1,w3],[w31,w631,w150,w1,w2,w3],[w31,w4,w7,w1,w2,w3],[w31,w4,w0,w6,w1,w61],[w31,w4,w0,w6,w60,w3],[w31,w4,w0,w6,w16],[w31,w4,w0,w1,w192,w2],[w31,w4,w0,w1,w136,w3],[w31,w4,w0,w1,w93],[w31,w4,w0,w21,w2],[w31,w7,w1,w2,w5,w3],[w31,w0,w50,w1,w2,w16],[w31,w0,w1,w156,w3],[w406,w0,w58,w1,w2,w5],[w406,w0,w1,w2,w5,w3],[w309,w4,w0,w1,w2,w48],[w10,w25,w11,w1,w2,w3],[w10,w25,w36,w1,w2],[w10,w25,w36,w1,w2,w5],[w10,w25,w36,w1,w2,w3],[w10,w25,w1,w2,w3],[w10,w99,w7,w1,w2,w3],[w10,w73,w1,w2,w5,w3],[w10,w37,w132,w1,w2,w3],[w10,w37,w1,w2,w5,w3],[w10,w32,w13,w1,w2,w3],[w10,w32,w100,w1,w2,w3],[w10,w32,w1,w2,w3],[w10,w420,w1,w2,w5,w3],[w10,w68,w1,w2,w5,w3],[w10,w4,w51,w1,w2,w3],[w10,w45,w6,w1,w5,w3],[w10,w45,w1,w2,w5,w3],[w10,w172,w7,w1,w2,w3],[w10,w117,w1,w2,w5,w3],[w10,w447,w36,w1,w2,w5],[w10,w447,w1,w2,w5,w3],[w10,w100,w6,w2,w5,w3],[w10,w100,w6,w5,w3],[w10,w101,w36,w1,w2,w5],[w10,w101,w1,w2,w5,w3],[w10,w15,w6,w1,w5,w3],[w10,w134,w7,w1,w2,w3],[w10,w134,w36,w1,w2,w5],[w10,w7,w6,w1,w2,w3],[w10,w7,w6,w1,w3],[w10,w7,w28,w1,w2,w3],[w10,w7,w1,w14,w2,w3],[w10,w211,w1,w2,w3],[w10,w11,w6,w1,w5,w3],[w10,w11,w1,w2,w167],[w10,w327,w1,w2,w3],[w10,w0,w6,w80,w3],[w10,w0,w1,w2,w198],[w10,w229,w1,w2,w3],[w10,w36,w6,w1,w2,w5],[w10,w36,w6,w1,w5],[w10,w36,w6,w1,w5,w3],[w10,w36,w28,w1,w2,w5],[w10,w36,w1,w14,w2,w5],[w10,w36,w1,w2,w80],[w10,w36,w1,w2,w167],[w10,w709,w1,w2,w3],[w10,w51,w6,w1,w5,w3],[w10,w51,w1,w2,w5,w3],[w10,w6,w1,w85,w5,w3],[w10,w6,w1,w14,w5,w3],[w10,w6,w1,w2,w5,w159],[w10,w6,w1,w5,w159],[w10,w6,w80,w3],[w10,w1,w85,w2,w5,w3],[w10,w1,w487,w2,w5,w3],[w10,w1,w2,w286,w5,w3],[w10,w1,w2,w198],[w311,w118,w0,w1,w2,w3],[w311,w0,w1,w2,w3],[w585,w173,w0,w1,w2,w3],[w25,w4,w0,w6,w1,w3],[w25,w13,w0,w1,w2,w3],[w25,w448,w0,w1,w2,w3],[w25,w134,w7,w1,w2,w3],[w25,w7,w11,w1,w2,w3],[w25,w7,w0,w1,w2,w3],[w25,w7,w1,w2,w3],[w25,w11,w0,w1,w2,w61],[w25,w11,w0,w1,w2,w16],[w25,w11,w0,w1,w2,w167],[w25,w268,w0,w1,w2,w3],[w25,w0,w36,w1,w2],[w25,w0,w36,w1,w2,w5],[w25,w0,w6,w1,w5,w3],[w25,w0,w6,w1,w3],[w25,w0,w154,w1,w2,w3],[w25,w0,w1,w488,w2,w3],[w25,w0,w1,w103,w2,w3],[w25,w0,w1,w2,w156,w3],[w25,w0,w1,w2,w41,w3],[w25,w0,w1,w2,w3],[w25,w0,w1,w2,w61],[w25,w0,w1,w2,w16],[w25,w0,w1,w2,w49],[w25,w0,w1,w2,w167],[w226,w0,w50,w1,w2,w3],[w82,w7,w6,w1,w5,w3],[w257,w4,w0,w1,w2,w23],[w227,w4,w0,w1,w2,w137],[w227,w11,w0,w1,w2,w5],[w227,w0,w50,w1,w2],[w410,w0,w50,w1,w2],[w588,w11,w0,w1,w2,w5],[w99,w4,w7,w28,w1,w2],[w99,w4,w7,w1,w14,w2],[w99,w134,w7,w1,w2,w5],[w99,w7,w11,w1,w2,w5],[w99,w7,w6,w1,w5,w3],[w99,w7,w28,w1,w2,w5],[w99,w7,w1,w14,w2,w5],[w312,w0,w1,w2,w5,w3],[w312,w0,w1,w2,w3],[w179,w4,w1,w783,w2,w3],[w179,w4,w1,w2,w3,w832],[w179,w4,w1,w2,w3,w16],[w205,w4,w0,w1,w2,w23],[w205,w0,w1,w2,w5,w3],[w73,w4,w0,w482,w2],[w73,w4,w0,w1,w157,w3],[w73,w7,w1,w2,w5,w3],[w414,w4,w0,w28,w1,w2],[w314,w0,w1,w2,w5,w3],[w591,w4,w0,w1,w2],[w592,w4,w0,w1,w2],[w593,w4,w0,w1,w2],[w595,w152,w0,w1,w2,w3],[w258,w4,w1,w2,w811,w3],[w416,w4,w1,w2,w3],[w597,w4,w0,w2,w3],[w37,w316,w4,w0,w1,w3],[w37,w207,w4,w1,w2,w3],[w37,w207,w132,w1,w2,w3],[w37,w4,w7,w1,w2,w3],[w37,w4,w0,w30,w3],[w37,w4,w0,w1,w14,w61],[w37,w4,w0,w1,w195,w3],[w37,w4,w0,w1,w136,w3],[w37,w4,w0,w1,w23],[w37,w4,w0,w1,w350],[w37,w7,w1,w2,w5,w3],[w37,w0,w1,w197,w3],[w599,w4,w0,w1,w2,w3],[w419,w4,w0,w1,w2,w61],[w600,w4,w0,w1,w2,w3],[w601,w0,w1,w2,w5,w3],[w602,w4,w0,w1,w2,w3],[w605,w4,w0,w1,w2],[w607,w123,w0,w1,w2,w3],[w608,w32,w0,w1,w2,w3],[w609,w0,w1,w2,w5,w3],[w315,w0,w1,w2,w3],[w32,w68,w0,w1,w2,w3],[w32,w4,w90,w0,w1,w2],[w32,w4,w0,w1,w2,w94],[w32,w172,w7,w1,w2,w3],[w32,w13,w90,w0,w1,w2],[w32,w13,w7,w1,w2,w3],[w32,w13,w0,w1,w2,w94],[w32,w320,w0,w1,w2,w3],[w32,w90,w0,w1,w2],[w32,w90,w0,w1,w2,w5],[w32,w90,w0,w1,w2,w3],[w32,w7,w0,w1,w2,w3],[w32,w7,w1,w2,w3],[w32,w11,w0,w1,w2,w3],[w32,w0,w6,w1,w3],[w32,w0,w1,w2,w197,w3],[w32,w0,w1,w2,w165,w3],[w32,w0,w1,w2,w5,w94],[w32,w0,w1,w2,w3],[w32,w0,w1,w2,w3,w94],[w32,w0,w1,w2,w3,w166],[w32,w0,w1,w2,w3,w49],[w32,w0,w1,w2,w94],[w206,w4,w0,w1,w2,w3],[w206,w0,w1,w2,w5,w3],[w206,w0,w1,w2,w3],[w613,w0,w1,w2,w5,w3],[w68,w4,w0,w1,w346],[w68,w123,w0,w1,w2,w3],[w68,w7,w1,w2,w5,w3],[w68,w0,w1,w2,w197,w3],[w68,w0,w1,w2,w290,w3],[w421,w4,w0,w1,w14,w2],[w616,w4,w0,w1,w2],[w617,w4,w0,w1,w2],[w618,w4,w0,w1,w2],[w619,w7,w1,w2,w5,w3],[w131,w0,w6,w1,w5,w3],[w131,w0,w6,w1,w3],[w131,w0,w1,w2,w5,w3],[w131,w0,w1,w2,w3],[w620,w4,w0,w1,w3],[w623,w4,w0,w1,w2,w3],[w57,w4,w209,w0,w1,w2],[w57,w4,w110,w0,w1,w2],[w427,w64,w0,w1,w2],[w638,w0,w1,w2,w3],[w4,w132,w64,w0,w1,w2],[w4,w208,w0,w21,w2,w3],[w4,w151,w1,w39,w2,w3],[w4,w13,w90,w0,w1,w2],[w4,w13,w64,w0,w21,w2],[w4,w13,w11,w0,w21,w2],[w4,w445,w109,w0,w21,w2],[w4,w209,w119,w1,w2,w3],[w4,w109,w71,w21,w2,w3],[w4,w109,w11,w0,w21,w2],[w4,w109,w0,w30,w2,w3],[w4,w109,w0,w21,w14,w2],[w4,w109,w125,w1,w2,w3],[w4,w109,w125,w21,w2,w3],[w4,w70,w64,w0,w1,w2],[w4,w70,w0,w30,w2,w3],[w4,w70,w0,w1,w2,w23],[w4,w70,w1,w485,w2,w3],[w4,w263,w0,w103,w2,w3],[w4,w451,w0,w21,w2,w3],[w4,w106,w0,w21,w2,w3],[w4,w64,w124,w0,w1,w2],[w4,w64,w0,w79,w1,w2],[w4,w64,w0,w1,w60,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_3 : LevelN true s13_T 5 s13_d_5_3 := levelStep_fast (nl := 393) (nx := s13_x_4) (decHints s13_P 1200 [0xc1df805c1df85522,0x5221b621e0486af6,0x4479f5b41df6af5,0x4647290300472009,0x686800922fcf0e24,0x7b4c1df1bb3f110e,0x6200e200eb950df8,0xffd1df8fbf00221b,0xe00e2f7f60e200d5,0x9b8beb0dcf8c80b1,0x18c3ba5f8b39b8b,0x28c8c3e28c18ceb3,0x24422168bc60df0e,0x8b0e244aa1df270e,0x8c68c0beb33c1df,0xebf41df669b64b60,0x36b6b5e8088eb3eb,0x1f151df8b8b6b6b3,0x1eb5e800e893f889,0xb8a1f75feb008001,0x51df8070f3088b86,0xd51df01161df85ba,0x1e1451dff51df101,0xf0e8651df1e07b7b,0xf0fc51df011551d,0xdf5b4c01b0fc51df,0xe17b8af89f7afb41,0x751df808f6b85f00,0x7b1e036b85f06b6b,0x5b5b15b5b8b1df11,0xf1b1b451df0e0100,0x8b8beb4cf31f1199,0x807bb41df1138beb,0xe017b303dbf8eb2e,0xe162f1e5b15bcbf2,0xf1b1001b1b541df1,0xeb303ebf8192f92,0xb018800116d81e08,0x86b1b1b75f05af11,0xb8eb8b8b6b6b89d8,0x19d81e088b6b86b6,0x5d5d2cf0e0188001,0xd7d0df5d8af5d1b0,0xb00131df1e1b1e05,0xaf1e1d5f80b0b111,0x100111e8d5f0c0c9,0x114f1df86d88001,0xf1df00561df01880,0xdf1b1b8b8b6b7b36,0xf31df6b6b1e5b5f1,0x5f0df6b8b151df6b,0xb6b1b861df1b6b6b,0xb0e1b75f0041df11,0x2e0df80e108f41f6,0x1df86d88eb0e04cf,0x61df8b6b351df84f,0x6b89d0e88b80e6b8,0x6b86b6b8eb8b8b6b,0x119d1e800110088b,0x53f0011010e89d00,0xdf4c1b1be6fa21df,0x1dfcbf8b1dfbbb21,0xdf162fbaf01f4f5f,0x7b001f1b053f1df0,0x1b5b1b0e5b1bcbcb,0xbad4e1baf0dfcbcb,0xdf08af5dbaf5d1e1,0xdf0861df2e1b0561,0xbf01b1e01e1b0231,0xdaf08f7b16f1dfd,0xeb84cfebfad392f0,0x9af0c0cd5f1e1cb3,0x101e87e1961df2e8,0x118811971df8000e,0x868111b6b1b1b110,0x71df80e71df6892f,0x93f80e080880088a,0xb832f87fa71df0e8,0x6b0df6898f838b86,0x63368eb8898feb88,0xeb93f3826f1e66b6,0xb0e1b75f87f62108,0x1df381df6675f1b6,0xf66b6620f3e66be7,0x1df18b4f68616695,0x680b0df6381df8d7,0x877f306081b0df1e,0x1e6800886820f668,0xb6b4684880e6820f,0x6beaf1e88b886b86,0x1e88b880e66b95f6,0x6b8866880e688b66,0x1df106f488b6b86b,0xf86868881df07b7b,0x560df01eb831e6f2,0x1df1a71df0a71df0,0xdff5f011bff0df5b,0xdf68beb2bf300560,0x550e2568b00eb740,0x71e52268600a3f0,0xe265510551e25562,0x6a1df13b4a1df550,0x7b8a1df8017a1df8,0x6b1df5e2719891e2,0x24b233007b0c1df8,0x49a1df47bd81df2,0xf007b613bf227b68,0xb96dc11f81df091d,0xb6b641df104880b6,0xf4bf1add51df8116,0xdc9b1df551df6bc7,0xf491dfeb0df591df,0x88f291df6b6b141d,0xc7f551df191df6b8,0xf0e01011002192f1,0x41df0e1191df791d,0x1df2120112118116,0x21121122291dfa9,0x21691df9b1df0b02,0x11651df791df68,0x1dfc7f81e13bf4bf,0x51df8ad2b0df2189,0xdadc7f3bf0b0b886,0x3fa91df1bf991dfa,0xb40103b0dfb91df3,0xf66b85fe91df6066,0x7b13e266b0085f92,0xe02e272201e29968,0xf7aff91df7b61b20,0x5bf107af5c0df25b,0x8002620e561a1df2,0x7b6c0df7b0a1df6,0x552dc2e2563a1df0,0xdc6a1df6500dc526,0xdfdc6b4b1df24001,0x248b6b24c31df1c1,0xe0441df72b31df6b,0x2b441df248b6b40,0x220020c0f402b20e,0x422424]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_4:=[[w4,w64,w0,w1,w2,w5],[w4,w64,w0,w1,w2,w166],[w4,w676,w0,w1,w2,w3],[w4,w124,w11,w0,w1,w2],[w4,w124,w0,w30,w2,w3],[w4,w124,w0,w1,w2,w3],[w4,w124,w0,w21,w2,w3],[w4,w677,w0,w1,w2,w3],[w4,w452,w0,w1,w2,w3],[w4,w452,w0,w21,w2,w3],[w4,w152,w685,w0,w1,w2],[w4,w71,w30,w194,w2,w3],[w4,w110,w0,w1,w2,w23],[w4,w110,w1,w2,w144,w3],[w4,w110,w1,w2,w26,w3],[w4,w75,w0,w97,w1,w2],[w4,w75,w0,w1,w40,w2],[w4,w75,w1,w491,w2,w3],[w4,w75,w1,w2,w23,w216],[w4,w7,w0,w135,w1,w2],[w4,w7,w135,w1,w2],[w4,w7,w135,w1,w2,w3],[w4,w7,w51,w1,w2,w3],[w4,w7,w6,w1,w14,w3],[w4,w7,w1,w345,w2,w3],[w4,w11,w0,w329,w1,w2],[w4,w11,w0,w190,w2,w3],[w4,w11,w0,w484,w2],[w4,w185,w0,w1,w2,w23],[w4,w185,w102,w1,w2,w3],[w4,w185,w102,w1,w2,w48],[w4,w95,w0,w1,w2,w23],[w4,w95,w0,w21,w2],[w4,w54,w0,w1,w2,w23],[w4,w54,w0,w1,w2,w93],[w4,w54,w0,w21,w2],[w4,w186,w1,w39,w2,w3],[w4,w118,w0,w1,w2,w23],[w4,w0,w328,w1,w2,w48],[w4,w0,w111,w1,w2,w23],[w4,w0,w111,w1,w2,w3],[w4,w0,w111,w1,w2,w48],[w4,w0,w111,w1,w2,w16],[w4,w0,w713,w1,w2,w3],[w4,w0,w460,w1,w2,w23],[w4,w0,w714,w1,w2,w3],[w4,w0,w58,w329,w1,w2],[w4,w0,w329,w1,w2],[w4,w0,w715,w1,w2],[w4,w0,w270,w1,w2,w61],[w4,w0,w97,w59,w1,w2],[w4,w0,w97,w1,w2,w5],[w4,w0,w97,w1,w2,w243],[w4,w0,w722,w1,w2,w3],[w4,w0,w723,w1,w2,w3],[w4,w0,w271,w1,w2,w3],[w4,w0,w66,w331,w1,w2],[w4,w0,w727,w1,w2],[w4,w0,w728,w1,w2],[w4,w0,w331,w1,w2],[w4,w0,w331,w1,w2,w3],[w4,w0,w732,w1,w2],[w4,w0,w273,w6,w2,w3],[w4,w0,w743,w1,w2,w3],[w4,w0,w745,w1,w2,w3],[w4,w0,w746,w1,w2,w3],[w4,w0,w51,w39,w2,w16],[w4,w0,w6,w1,w240,w3],[w4,w0,w6,w1,w26,w67],[w4,w0,w6,w191,w26,w3],[w4,w0,w6,w39,w2,w48],[w4,w0,w6,w104,w3,w16],[w4,w0,w30,w283,w2,w3],[w4,w0,w30,w791,w2,w3],[w4,w0,w30,w39,w2,w3],[w4,w0,w30,w194,w2,w3],[w4,w0,w76,w1,w351,w3],[w4,w0,w76,w1,w26,w3],[w4,w0,w337,w2,w16],[w4,w0,w77,w491,w2,w3],[w4,w0,w77,w103,w2,w3],[w4,w0,w759,w1,w2,w3],[w4,w0,w767,w1,w2,w3],[w4,w0,w155,w1,w40,w2],[w4,w0,w155,w1,w14,w3],[w4,w0,w155,w1,w2,w67],[w4,w0,w155,w2,w3,w16],[w4,w0,w768,w1,w2,w3],[w4,w0,w769,w1,w2,w3],[w4,w0,w142,w39,w2,w3],[w4,w0,w1,w143,w2,w126],[w4,w0,w1,w40,w39,w2],[w4,w0,w1,w231,w5,w3],[w4,w0,w1,w92,w485,w3],[w4,w0,w1,w341,w2,w3],[w4,w0,w1,w786,w2,w3],[w4,w0,w1,w284,w2,w23],[w4,w0,w1,w792,w2,w3],[w4,w0,w1,w794,w2,w3],[w4,w0,w1,w795,w2,w3],[w4,w0,w1,w796,w2,w3],[w4,w0,w1,w39,w72,w3],[w4,w0,w1,w39,w2,w23],[w4,w0,w1,w39,w2,w48],[w4,w0,w1,w39,w2,w67],[w4,w0,w1,w72,w93],[w4,w0,w1,w86,w93],[w4,w0,w1,w2,w23,w804],[w4,w0,w1,w2,w23,w236],[w4,w0,w1,w2,w23,w503],[w4,w0,w1,w2,w23,w820],[w4,w0,w1,w2,w805],[w4,w0,w1,w2,w499],[w4,w0,w1,w2,w500],[w4,w0,w1,w2,w503],[w4,w0,w1,w2,w814,w3],[w4,w0,w1,w2,w817,w3],[w4,w0,w1,w2,w216,w48],[w4,w0,w143,w2,w104,w3],[w4,w0,w21,w194,w2,w3],[w4,w0,w21,w72,w2],[w4,w0,w21,w86,w2],[w433,w0,w1,w39,w2,w3],[w160,w0,w58,w1,w2],[w160,w0,w66,w1,w2],[w74,w0,w58,w1,w2],[w74,w0,w66,w1,w2],[w74,w0,w741,w1,w2],[w74,w0,w6,w1,w39,w3],[w656,w0,w66,w1,w2],[w150,w0,w58,w1,w2],[w132,w64,w0,w1,w2],[w45,w7,w6,w1,w5,w3],[w45,w7,w1,w2,w5,w3],[w45,w0,w6,w5,w80,w3],[w45,w1,w39,w5,w3],[w151,w0,w6,w1,w5,w3],[w151,w0,w1,w44,w2,w3],[w151,w0,w1,w2,w5,w3],[w183,w0,w6,w1,w5,w3],[w183,w0,w1,w2,w5,w3],[w663,w7,w1,w2,w5,w3],[w318,w7,w1,w2,w5,w3],[w442,w0,w1,w2,w5,w3],[w319,w0,w1,w2,w5,w3],[w319,w0,w1,w2,w3],[w117,w7,w1,w2,w5,w3],[w13,w90,w0,w1,w2,w5],[w13,w323,w1,w2,w197,w3],[w13,w0,w1,w2,w5,w94],[w13,w0,w1,w195,w5,w3],[w161,w7,w1,w2,w5,w3],[w161,w0,w6,w5,w3],[w161,w0,w44,w2,w3],[w444,w0,w1,w2,w5,w3],[w671,w0,w1,w2,w5,w3],[w209,w0,w1,w2,w5,w3],[w100,w0,w6,w5,w3],[w90,w0,w1,w2,w5],[w672,w0,w78,w1,w2,w3],[w673,w0,w1,w2,w3],[w123,w0,w1,w2,w290,w3],[w123,w0,w1,w2,w3,w166],[w123,w0,w1,w2,w3,w833],[w123,w0,w1,w2,w3,w16],[w123,w0,w1,w2,w3,w49],[w263,w0,w50,w1,w2,w3],[w106,w7,w1,w2,w5,w3],[w106,w0,w6,w5,w3],[w64,w0,w79,w1,w2],[w64,w0,w79,w1,w2,w3],[w64,w0,w1,w2,w5],[w124,w0,w79,w1,w2,w3],[w124,w0,w1,w2,w5,w3],[w681,w0,w1,w2,w3],[w686,w0,w1,w2,w3],[w101,w7,w1,w2,w5,w3],[w15,w7,w6,w1,w5,w3],[w15,w0,w1,w2,w5,w198],[w322,w11,w1,w2,w156,w3],[w71,w0,w6,w1,w5,w3],[w264,w7,w1,w2,w5,w3],[w110,w0,w1,w2,w62,w3],[w110,w0,w1,w2,w5,w3],[w75,w0,w6,w1,w5,w3],[w699,w0,w1,w2,w5,w3],[w134,w7,w6,w1,w5,w3],[w210,w1,w2,w62,w144,w3],[w7,w11,w6,w1,w5,w3],[w7,w0,w135,w1,w2,w5],[w7,w36,w1,w2,w5],[w7,w58,w1,w2,w5],[w7,w58,w1,w2,w5,w3],[w7,w162,w335,w1,w2,w3],[w7,w162,w1,w2,w5,w3],[w7,w135,w1,w2,w5],[w7,w135,w1,w2,w5,w3],[w7,w66,w1,w2,w5],[w7,w66,w1,w2,w5,w3],[w7,w51,w6,w1,w5,w3],[w7,w51,w1,w2,w5,w3],[w7,w6,w1,w193,w5,w3],[w7,w6,w1,w39,w5,w3],[w7,w6,w1,w14,w5,w3],[w7,w1,w193,w2,w5,w3],[w7,w1,w345,w2,w5,w3],[w7,w1,w2,w813,w5,w3],[w324,w0,w6,w1,w5,w3],[w325,w0,w1,w2,w5,w3],[w325,w0,w1,w2,w3],[w701,w0,w1,w2,w3],[w91,w0,w6,w1,w5,w3],[w91,w0,w1,w800,w2,w3],[w91,w0,w1,w14,w5,w3],[w91,w0,w1,w14,w3],[w91,w0,w1,w2,w3,w511],[w91,w0,w1,w2,w3,w16],[w11,w0,w78,w1,w2,w16],[w11,w0,w50,w190,w2,w3],[w11,w0,w50,w1,w498,w3],[w11,w0,w50,w278,w2,w3],[w11,w0,w6,w5,w16],[w11,w0,w1,w2,w156,w16],[w11,w0,w1,w136,w5,w3],[w11,w0,w1,w93,w5],[w11,w0,w1,w175,w5],[w11,w0,w277,w2,w5],[w11,w0,w21,w2,w5],[w268,w0,w6,w1,w5,w3],[w95,w0,w6,w1,w5,w3],[w54,w0,w6,w1,w5,w3],[w54,w1,w2,w5,w26,w3],[w186,w0,w6,w1,w5,w3],[w186,w6,w1,w5,w3],[w118,w0,w459,w1,w2,w3],[w118,w0,w1,w2,w502,w3],[w0,w36,w6,w1,w5],[w0,w36,w1,w2,w167],[w0,w710,w1,w2,w3],[w0,w78,w1,w103,w2,w3],[w0,w78,w1,w493,w2,w3],[w0,w78,w1,w2,w241,w3],[w0,w78,w1,w2,w41,w3],[w0,w78,w1,w2,w16],[w0,w78,w1,w2,w49],[w0,w459,w1,w2,w3],[w0,w711,w1,w2,w3],[w0,w111,w50,w1,w2,w3],[w0,w111,w1,w2,w5,w3],[w0,w102,w1,w23,w5],[w0,w102,w1,w23,w5,w3],[w0,w58,w6,w1,w5],[w0,w58,w1,w44,w2],[w0,w58,w1,w494,w2,w5],[w0,w58,w1,w2,w5,w16],[w0,w462,w1,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_4 : LevelN true s13_T 5 s13_d_5_4 := levelStep_fast (nl := 393) (nx := s13_x_4) (decHints s13_P 777 [0x2024400dc8a1dfdc,0xc3f2244040024404,0x8f6b58f6b58f253b,0x1b018b8c1b110015,0x8b6b778b6b8b6b20,0x40e04002b8b8b1e7,0x6b22774477221e8b,0x24422e1f0e6b80f2,0xdf2002b80f80f772,0x223b0e2005004dd1,0xdf4b022e580f80f,0x9fd58f4b58f58f5b,0x1b55047e214b1442,0xf150df2e7fb20df0,0xb4b22ce1df12be1d,0x7bf7bf50223b0e24,0x54c301c17a61c015,0x682270e202fe1df1,0xf1df24b20c227299,0x9113e2f7f2cb1e20,0x2c2f20c1e2141010,0x2cb1e2724420c54f,0xe2772cb244223cf,0x337b8c332533eb8c,0xb6336622336b6b25,0xa1df2533eb8c3356,0xf6af252655a51df7,0xf0a1df05f8bff91d,0x15f8af9bf5a1df5b,0xf657b55b525331df,0xb1df1b5b8bf2629b,0xe91df507b50025f4,0xb1df00c51df5b1df,0x6be91df0e024b5b6,0x8691dfd81df003bf,0xdfd91df0d51df4bf,0xb7b1df22111e07b1,0x100112e51df07b25,0xb3e612110e21b200,0x24b636b66b66b6,0x83bb1df001e264b,0x55bb3f55261e0b3f,0x2610e2dc21c1df7b,0x1dc525161df0c1df,0x5b6af112bf1e0502,0xdf009afd5fa50df3,0xf0335f0d1c77ff41,0x41df15007ffb51c3,0x1df101b901df87fa,0x8361df1bb9f87f34,0xf2e380e6b93f8338,0x1df0e301e38b4c1d,0xb6b336b58f0e6b36,0xdf1bd9f1af56f336,0x1df5b941df8bfd21,0x1df15b7b255b0151,0x71df31331b56f161,0x1df007b5b2100e36,0x552269b0068b9b3c,0xdf88307b5b2110e0,0xdf550950df09b950,0xd1df30e0225562d1,0x51df2b0dd052032,0x5f1b0e6221b6001b,0x1b61b61b1b661b69,0x622cb6faf08b680e,0x6b6866b6b97f6b2e,0xe82e66b6860e80e6,0xe6226b6cb6866b60,0x6b66b66b6b0bf6b0,0x50e1b80f1b21b1b6,0xb221b6221b551b52,0x6b1e610e41df0061,0x661b1b6b66b2e65b,0xb6023e0866b68688,0xb0030b30b4e0df30,0xb1e6dd0b3360b030,0x5e00e60b60b338b0,0xd2fe0f2200600806,0xdbf1f0052fdb2200,0x525265b4c1df55db,0x8b568b5623328b7b,0x2630]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_5:=[[w0,w720,w1,w44,w2],[w0,w97,w59,w1,w2],[w0,w97,w1,w2,w5],[w0,w271,w1,w2,w5,w3],[w0,w135,w1,w2,w5],[w0,w213,w6,w1,w5,w3],[w0,w213,w6,w1,w3],[w0,w464,w1,w2,w5,w3],[w0,w66,w6,w1,w5],[w0,w66,w1,w44,w2],[w0,w188,w6,w1,w5],[w0,w188,w1,w44,w2],[w0,w51,w6,w5,w16],[w0,w51,w1,w39,w5,w3],[w0,w51,w1,w5,w26,w3],[w0,w51,w44,w2,w16],[w0,w474,w1,w5,w3],[w0,w6,w30,w5,w3],[w0,w6,w153,w1,w5,w3],[w0,w6,w274,w1,w5,w3],[w0,w6,w47,w1,w5],[w0,w6,w155,w1,w5,w3],[w0,w6,w481,w5,w3],[w0,w6,w142,w5,w3],[w0,w6,w1,w85,w5,w3],[w0,w6,w1,w193,w5,w3],[w0,w6,w1,w2,w5,w55],[w0,w6,w1,w2,w5,w159],[w0,w6,w1,w23,w5],[w0,w6,w1,w815,w3],[w0,w6,w1,w5,w48],[w0,w6,w1,w5,w55],[w0,w6,w1,w5,w508],[w0,w6,w1,w5,w217],[w0,w6,w1,w5,w218],[w0,w6,w1,w5,w159],[w0,w6,w39,w5,w41,w3],[w0,w6,w39,w5,w80,w3],[w0,w6,w39,w5,w3,w16],[w0,w6,w14,w5,w16],[w0,w6,w5,w26,w3,w16],[w0,w6,w5,w242],[w0,w6,w5,w48],[w0,w189,w5,w3],[w0,w475,w1,w5,w3],[w0,w30,w194,w2,w5,w3],[w0,w30,w88,w2,w5,w3],[w0,w153,w1,w44,w2,w3],[w0,w153,w1,w2,w5,w3],[w0,w153,w1,w5,w3],[w0,w76,w1,w234,w26,w3],[w0,w76,w1,w344,w5,w3],[w0,w76,w1,w5,w26,w3],[w0,w274,w1,w2,w5,w3],[w0,w77,w2,w5,w3,w16],[w0,w47,w1,w2,w5],[w0,w275,w1,w2,w5,w3],[w0,w275,w1,w2,w3],[w0,w141,w281,w2,w3,w16],[w0,w141,w2,w5,w3,w16],[w0,w338,w1,w2,w5,w3],[w0,w1,w231,w5,w3],[w0,w1,w85,w2,w5,w3],[w0,w1,w341,w2,w5,w3],[w0,w1,w280,w39,w2,w3],[w0,w1,w234,w344,w2,w3],[w0,w1,w283,w2,w5,w3],[w0,w1,w103,w2,w156,w3],[w0,w1,w14,w5,w26,w16],[w0,w1,w72,w238,w26,w3],[w0,w1,w72,w5,w26,w3],[w0,w1,w96,w5,w354,w3],[w0,w1,w96,w5,w26,w3],[w0,w1,w2,w497,w5,w3],[w0,w1,w2,w196,w62,w3],[w0,w1,w2,w196,w5,w3],[w0,w1,w2,w23,w5,w216],[w0,w1,w2,w23,w5,w112],[w0,w1,w2,w236,w5,w3],[w0,w1,w2,w286,w5,w3],[w0,w1,w2,w126,w5,w16],[w0,w1,w2,w349,w5,w3],[w0,w1,w2,w238,w506,w3],[w0,w1,w2,w239,w354,w3],[w0,w1,w2,w5,w289,w16],[w0,w1,w2,w5,w352,w3],[w0,w1,w2,w5,w353,w3],[w0,w1,w2,w353,w823,w3],[w0,w1,w23,w5,w48],[w456,w6,w1,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5_5 : LevelN true s13_T 5 s13_d_5_5 := levelStep_fast (nl := 393) (nx := s13_x_4) (decHints s13_P 533 [0x2e0f58f5c1df3366,0xa61df6c1df2e0f0e,0x6b4b1b61df4b1e26,0x2005babf04b0e26b,0x55b555babf20cf7b,0xf26652520cf17b05,0x1e265b6b2210c61d,0x265bbbf553326b6b,0x9f23325e1df7b525,0xdf1b0e21b1b2e7f1,0x245f1b23af1b2e21,0xb2cd0df2e7f50e1b,0xb551b5250e1b0e24,0x450df61b221b6221,0xf11002655f021e02,0xee1df01abaafab42,0x1e64c6bb0e64c4c6,0x100221200111b1b,0x551b5001b1b0e10e,0xafcbf061b20e0200,0x17b5b08bf2cf010,0xbcb7b0c0cab071df,0x627f02261e02e0fc,0xe51b105251b1b002,0xc261b221b6221b60,0x21e01b2021e021c1,0xf1b461df1b1b621b,0x1bab0c0c1b1b171d,0x1b651b5251b1b65e,0x21b0e21b1b5b2262,0xb5251b1b21b21b1b,0xcbcb1e1b2621b651,0x47f5d9bf54e1bab,0x4f21b62afe7f665d,0x1b265f1b0e21b1b7,0xf21b60066f1b21b2,0xe1b3e028d0dfae1d,0xe01b21b20f11df01,0x1b3e02b6fbe1df21,0x1b21b20021df01e,0xb3e0296f450df21e,0xb21b2121df2e01e1,0x1b0e023e021c1e01,0x1b42f1c011b02022,0x11caf3e1b00661b,0xfbb6bb4e6bbbb6bb,0x24b6bb0e057fcc1d,0xd0f1255226264b00,0x50e25dafdc1df102,0x1dbf061c557c0df,0x2066101c3050d1df,0xe0220010b067f0c,0x10b0611060b35ebf,0x20022e0fdb0e00b0,0xb651b5251b1b3e02,0x2621]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := ((s13_d_5_0 ++ (s13_d_5_1 ++ s13_d_5_2)) ++ (s13_d_5_3 ++ (s13_d_5_4 ++ s13_d_5_5)))
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append (LevelN_append s13_l_5_0 (LevelN_append s13_l_5_1 s13_l_5_2)) (LevelN_append s13_l_5_3 (LevelN_append s13_l_5_4 s13_l_5_5)))
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_5 : 1370 = s13_d_5.length := by decide +kernel
def s13_d_6_0:=[[w357,w68,w4,w0,w1,w2],[w358,w73,w4,w0,w1,w2],[w27,w9,w8,w0,w1,w2,w3],[w27,w9,w18,w0,w1,w2],[w27,w9,w20,w0,w1,w2],[w27,w9,w0,w6,w1,w2,w3],[w27,w17,w20,w4,w0,w1,w2],[w27,w17,w0,w1,w2,w5,w3],[w27,w8,w4,w0,w6,w2,w3],[w27,w8,w4,w0,w1,w2,w23],[w27,w8,w0,w1,w2,w5,w3],[w27,w8,w0,w1,w5,w3],[w27,w18,w4,w13,w0,w1,w2],[w27,w18,w4,w15,w0,w1,w2],[w27,w18,w4,w71,w0,w1,w2],[w27,w18,w4,w0,w6,w1,w2],[w27,w18,w4,w0,w30,w1,w2],[w27,w18,w4,w0,w30,w2],[w27,w18,w4,w0,w21,w2],[w27,w18,w0,w1,w2,w5],[w27,w84,w0,w6,w1,w2,w3],[w27,w20,w4,w15,w0,w1,w2],[w27,w20,w0,w1,w2,w5],[w27,w35,w4,w0,w6,w1,w2],[w27,w35,w4,w0,w1,w2],[w27,w34,w4,w0,w1,w2,w3],[w27,w73,w4,w0,w1,w2],[w27,w37,w4,w0,w1,w2,w3],[w27,w68,w4,w0,w1,w2],[w27,w57,w4,w0,w6,w1,w2],[w27,w4,w0,w77,w1,w2,w3],[w27,w4,w0,w1,w2,w23],[w27,w4,w0,w1,w2,w93],[w27,w4,w0,w1,w2,w126],[w27,w4,w0,w1,w2,w104,w3],[w27,w4,w0,w21,w2],[w27,w13,w0,w1,w2,w5,w3],[w27,w15,w0,w1,w2,w5,w3],[w27,w0,w6,w1,w44,w2,w3],[w27,w0,w6,w1,w2,w5,w3],[w27,w0,w6,w1,w5,w3],[w244,w35,w4,w0,w1,w2],[w244,w4,w0,w1,w39,w2,w3],[w244,w0,w6,w1,w5,w3],[w24,w9,w17,w0,w1,w2,w3],[w24,w9,w18,w0,w1,w2],[w24,w9,w22,w0,w2,w3],[w24,w9,w20,w0,w1,w2],[w24,w9,w0,w6,w2,w3],[w24,w17,w22,w4,w0,w2,w3],[w24,w17,w20,w4,w0,w1,w2],[w24,w17,w4,w0,w6,w2,w3],[w24,w17,w0,w1,w2,w5,w3],[w24,w8,w0,w1,w5,w3],[w24,w18,w22,w4,w0,w2],[w24,w18,w4,w71,w0,w1,w2],[w24,w18,w4,w0,w125,w1,w2],[w24,w18,w4,w0,w6,w2],[w24,w18,w4,w0,w30,w2],[w24,w18,w4,w0,w21,w2],[w24,w18,w0,w1,w2,w5],[w24,w84,w0,w6,w2,w3],[w24,w19,w4,w0,w6,w2,w3],[w24,w22,w4,w0,w2,w26,w3],[w24,w22,w0,w2,w5,w3],[w24,w20,w4,w0,w1,w2,w26],[w24,w35,w4,w0,w6,w2],[w24,w35,w4,w0,w1,w2],[w24,w73,w4,w0,w1,w2],[w24,w68,w4,w0,w1,w2],[w24,w57,w4,w15,w0,w1,w2],[w24,w57,w4,w0,w6,w2],[w24,w4,w0,w58,w1,w2],[w24,w4,w0,w66,w1,w2],[w24,w4,w0,w6,w39,w2,w3],[w24,w4,w0,w6,w2,w26,w3],[w24,w4,w0,w77,w2,w3],[w24,w4,w0,w141,w2,w3],[w24,w4,w0,w1,w2,w23],[w24,w4,w0,w1,w2,w93],[w24,w4,w0,w40,w2],[w24,w4,w0,w21,w2],[w24,w0,w6,w1,w5,w3],[w24,w0,w6,w44,w2,w3],[w24,w0,w6,w2,w5,w3],[w24,w0,w6,w5,w3],[w24,w0,w1,w2,w5,w26,w3],[w65,w9,w20,w0,w1,w2],[w65,w17,w20,w4,w0,w1,w2],[w65,w8,w0,w1,w5,w3],[w65,w20,w4,w0,w1,w2,w26],[w65,w20,w0,w1,w2,w5],[w65,w35,w4,w0,w1,w2],[w65,w73,w4,w0,w1,w2],[w65,w68,w4,w0,w1,w2],[w65,w57,w4,w13,w0,w1,w2],[w65,w4,w0,w58,w1,w2],[w65,w4,w0,w66,w1,w2],[w65,w4,w0,w6,w1,w26,w3],[w65,w4,w0,w1,w2,w23],[w65,w4,w0,w21,w2],[w65,w0,w6,w1,w5,w3],[w53,w8,w0,w1,w5,w3],[w53,w42,w0,w1,w2,w5,w3],[w53,w43,w0,w1,w2,w5,w3],[w53,w10,w0,w1,w2,w3],[w53,w10,w1,w2,w3],[w53,w13,w0,w1,w2,w5,w3],[w53,w15,w0,w1,w2,w5,w3],[w53,w0,w6,w1,w2,w5,w3],[w53,w0,w6,w1,w5,w3],[w516,w4,w11,w0,w1,w2,w3],[w517,w4,w0,w1,w2,w3],[w520,w4,w13,w0,w1,w2,w3],[w176,w0,w6,w5,w3],[w294,w11,w0,w1,w2,w5],[w9,w17,w22,w0,w1,w3],[w9,w17,w20,w0,w1,w2,w3],[w9,w17,w0,w28,w1,w2,w3],[w9,w17,w0,w1,w14,w3],[w9,w17,w0,w1,w2,w3,w16],[w9,w29,w0,w1,w14,w2,w3],[w9,w29,w0,w1,w2,w3],[w9,w8,w33,w0,w1,w2,w3],[w9,w8,w22,w0,w1,w3],[w9,w8,w20,w0,w1,w2,w3],[w9,w8,w11,w0,w1,w2,w3],[w9,w8,w0,w1,w2,w3,w16],[w9,w46,w0,w1,w2,w3],[w9,w18,w33,w0,w1,w2,w3],[w9,w18,w22,w0,w1,w3],[w9,w18,w13,w0,w1,w2,w3],[w9,w18,w15,w0,w1,w3],[w9,w18,w11,w0,w1,w2],[w9,w18,w0,w28,w1,w2],[w9,w222,w0,w1,w2,w3],[w9,w373,w0,w1,w2,w3],[w9,w33,w13,w1,w2,w3],[w9,w33,w0,w6,w1,w2,w3],[w9,w33,w0,w1,w92,w2,w3],[w9,w33,w0,w1,w14,w2,w3],[w9,w33,w0,w1,w2,w136,w3],[w9,w127,w0,w1,w2,w3],[w9,w19,w0,w6,w1,w2,w3],[w9,w19,w0,w1,w2,w3],[w9,w223,w0,w1,w2,w3],[w9,w22,w70,w0,w1,w2,w3],[w9,w22,w15,w0,w1,w3],[w9,w22,w0,w6,w1,w3],[w9,w22,w0,w1,w40,w2],[w9,w22,w0,w1,w14,w3],[w9,w22,w0,w1,w2,w67],[w9,w22,w0,w2,w3,w16],[w9,w105,w0,w1,w2,w3],[w9,w20,w13,w0,w1,w2,w3],[w9,w20,w133,w0,w1,w2,w3],[w9,w20,w11,w0,w1,w2],[w9,w20,w0,w28,w1,w2],[w9,w20,w0,w1,w14,w2],[w9,w202,w0,w1,w2,w3],[w9,w35,w0,w1,w2,w3],[w9,w38,w11,w0,w1,w2,w3],[w9,w38,w0,w1,w2,w3],[w9,w34,w0,w1,w2,w3],[w9,w31,w0,w1,w2,w3],[w9,w73,w0,w1,w2,w3],[w9,w37,w0,w1,w2,w3],[w9,w68,w13,w0,w1,w2,w3],[w9,w68,w0,w1,w2,w3],[w9,w45,w0,w1,w2,w3],[w9,w117,w0,w1,w2,w3],[w9,w13,w0,w1,w2,w3,w166],[w9,w13,w0,w1,w2,w3,w16],[w9,w13,w0,w1,w2,w3,w49],[w9,w133,w0,w1,w2,w3],[w9,w70,w0,w1,w2,w3],[w9,w101,w0,w1,w2,w3],[w9,w15,w0,w1,w14,w3],[w9,w15,w0,w1,w2,w3,w16],[w9,w15,w0,w1,w41,w3],[w9,w71,w0,w1,w2,w3],[w9,w75,w0,w1,w2,w3],[w9,w184,w0,w1,w2,w3],[w9,w11,w0,w1,w103,w2,w3],[w9,w11,w0,w1,w2,w41,w3],[w9,w11,w0,w1,w2,w16],[w9,w11,w0,w1,w2,w49],[w9,w95,w0,w1,w2,w3],[w9,w54,w0,w1,w2,w3],[w9,w118,w0,w1,w2,w3],[w9,w212,w0,w1,w2,w3],[w9,w0,w51,w1,w2,w3],[w9,w0,w6,w1,w2,w3,w16],[w9,w0,w6,w1,w41,w3],[w9,w0,w6,w2,w3,w16],[w9,w0,w30,w1,w2,w3],[w9,w0,w30,w2,w3],[w9,w0,w76,w1,w2,w3],[w9,w0,w77,w1,w2,w3],[w9,w0,w28,w1,w2,w16],[w9,w0,w28,w1,w2,w49],[w9,w0,w142,w1,w2,w3],[w9,w0,w163,w1,w2,w3],[w9,w0,w339,w1,w2,w3],[w9,w0,w1,w143,w2,w3],[w9,w0,w1,w191,w2,w3],[w9,w0,w1,w174,w2,w3],[w9,w0,w1,w40,w2],[w9,w0,w1,w40,w2,w3],[w9,w0,w1,w21,w2,w3],[w9,w0,w1,w92,w2,w3],[w9,w0,w1,w342,w2,w3],[w9,w0,w1,w164,w2,w3],[w9,w0,w1,w103,w2,w3],[w9,w0,w1,w14,w2,w16],[w9,w0,w1,w14,w41,w3],[w9,w0,w1,w72,w2,w3],[w9,w0,w1,w72,w3],[w9,w0,w1,w86,w2,w3],[w9,w0,w1,w96,w2,w3],[w9,w0,w1,w2,w23],[w9,w0,w1,w2,w23,w3],[w9,w0,w1,w2,w126,w3],[w9,w0,w1,w2,w355,w3],[w9,w0,w1,w2,w158,w3],[w9,w0,w1,w2,w48],[w9,w0,w1,w2,w67],[w9,w0,w1,w285,w3],[w9,w0,w21,w2,w3],[w295,w0,w1,w96,w2,w3],[w523,w0,w1,w86,w2,w3],[w362,w0,w1,w72,w2,w3],[w145,w29,w0,w1,w2,w3],[w145,w46,w0,w1,w2,w3],[w145,w33,w0,w1,w14,w2,w3],[w145,w0,w1,w14,w2,w16],[w145,w0,w1,w2,w158,w3],[w107,w0,w1,w14,w2,w5,w3],[w107,w0,w1,w14,w2,w3],[w107,w0,w1,w2,w5,w3],[w107,w0,w1,w2,w3],[w245,w20,w4,w0,w1,w2,w3],[w245,w37,w4,w0,w1,w3],[w524,w20,w4,w0,w1,w2,w3],[w525,w4,w0,w1,w2,w3],[w108,w8,w4,w0,w1,w2,w23],[w108,w8,w4,w0,w1,w2,w3],[w108,w4,w0,w1,w2,w23],[w108,w4,w0,w1,w2,w3],[w526,w4,w0,w1,w2,w3],[w17,w46,w4,w0,w1,w2,w3],[w17,w33,w0,w1,w2,w5,w3],[w17,w223,w4,w0,w1,w2,w3],[w17,w22,w4,w0,w6,w1,w3],[w17,w22,w4,w0,w1,w40,w2],[w17,w22,w4,w0,w1,w2,w67]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 5134 [0xf3e2a0e2a44df3b2,0x4df651e29988444d,0x5704df20e5a0e5c0,0xdf0872f01e522685,0xcb0e0ba0f8db2ec0,0x80b0b80b58582266,0x88cbcb21fabcb338,0x66ab0e0babcbcb0d,0xbcb8833881e0b1e2,0xf40f81b1c5825f5c,0x1f0414fa21df9400,0x1dff1f8041df005b,0xbf07bbf060f7451a,0x22108cbf070f925,0xdb0cbcb60fd2f820,0xdbdbac1dfe71df,0xdf2db0e1db2c1fdb,0x1b60f0edb00db0c1,0xedbfb1edb70fdb33,0x874e1f249cbcb1c1,0xc2f50f545f0fcb0b,0xf344002dfcb0d0b8,0xe29b0f0b8775501,0x30f41b1e20e43c77,0x2df47cbcb747744,0x4d4cb4cb460e7441,0x6cb8cbcb747401f4,0xcb33883cf5885226,0xdcb1e8cbcb44f1c,0xb12df580bcbb0f88,0x4900f31f0b1b850b,0x61c841f70b84f5f2,0x3388e92df2880e26,0x1e81ccbe2fcb1c88,0x1f51f795580b1c1c,0x434855220e47b2f3,0x3df040f61f494494,0xa41f492c63df2967,0xf4947434855220e4,0x14df59124df10de5,0x1e20e47f0f493859,0x69ac34f43b494348,0x291c4df51b38740b,0x77244072b03b49a2,0x348a0fd2f4720022,0x4df2770e20e47494,0xfcbcb1e4df6772ad,0x3060dfcb88cbcbe2,0xc4df44a2b4499773,0x743489bf1f4a00aa,0x820092026e4df434,0xdf8e70e41e749cb3,0xcb1e7adcbadcb9e4,0xf1e7cb21fcb44fcb,0x121121e74dcbcbc2,0x534f824f82605df2,0xf95df5e5f8350500,0xa5df51b1b51f8358,0xf1c61f8ab5005580,0xdf1b566b0f1b1b60,0x5df51b1b1a5df285,0xb62e1b001b211208,0xf1b1babdb60f65b1,0xdf651b1b1c3e1bb2,0x113df013df2e5223,0x4df1e52997685525,0xdf9c4df494df33ae,0xc5df5b555d4df1d4,0xe5955df855df559,0x65d85df1b5785df2,0x21b60e51b5251b1b,0x2dc0df061b221b62,0x1f2ab3c0df0fcf30,0xa6f2f8f0c220b0c7,0x820b10b73f522522,0xe20c2282181f10c2,0xd0f1120e01e2d0f1,0x2f62e26ab1194f2,0xdf1220b60e271f2,0xbd6f1e21239f27e,0x20e0224b121e1211,0xb24ba1f24b622002,0x12fa4f2262e264b1,0x5fb21df9861df71f,0x961df00cc0fdcf06,0x20220c0f212af302,0xe1001124b1df2fb,0x22e121e122111b12,0x27113c2622202df6,0xe7f6e1df9402df4e,0xdf9be1df502dff2f,0x244702df6222fce1,0x54f21b0e27727112,0xf2802df40e20c0e2,0x2e2412441b22442c,0x744ae1df7a02df47,0x24f2f422f40c1146,0xc02df0c0e20c0c74,0xe10c825250e2f7f2,0x54f228820c112820,0x220e0224b8280e2,0x4b221b24b24b6220,0xf74f252df2262e26,0x1e012203fdcf0264,0xf60e1a1f111b20e1,0xf5a2df1122121123,0xc992df9792df592d,0x27112244323df620,0x23df42e206f24b2e,0x114115544f03df24,0x44a2d04df42e2494,0xb44df42e2491e155,0x90e27421e12244a2,0x164b4414b0b110b6,0xc30e160e16116161,0x52250e423d332328,0x2324b32249112211,0x122111e20e423d33,0x1f00213fab4df421,0xe04a1e24b0ca4f9,0x24124b4b223b2004,0x40e04233224b2242,0x124b4b1e25c22002,0xf2fd2024b0224224,0xe12242200244194d,0xd4df1e214294df23,0xe120e1fd4df60e29,0x1727271123e120c0,0x4141d0f1d0f1e20e,0x1e4102fd0f23f121,0x721e11e4212f03f2,0xe272141394df727,0xc22e181f9e18e4df,0x655df25b21e120c0,0x21120e1001125025,0x24e121e122121211,0x4f211200201202b2,0x121b2160e2114b27,0x2000e20e00e20e,0xb1b2c0f91f211002,0x4b260e294f1b2111,0x1b21154f6221b622,0x12202185df221b2,0xb264f13f20e11b01,0xb61b1b61b1b111b1,0x606f621b621b84f1,0x5df0755df3111b11,0xc1291f5c5df0026b,0xf2e4f62811df0b20,0x62820b60b1e24e0d,0x2fb202bba61df002,0x62e051e0221129bf,0x92dfbb00221e016f,0x2b92df26a2df6208,0x20e0626f92df82e,0xe5523df4580e2880,0x4494484425e03df0,0x5a0e5e04df40e500,0x4df4255004248442,0x49484422a0e2c4,0xfeb530840b4b9322,0x545eb3353355be4d,0x3250042554844252,0xb3323322ce4df6b2,0x492248441e242e,0xb4df5b4dfdb4df2b,0xd21e02b020150df3,0x6f2e041e2f84df2f,0xe072e04492022e01,0x72772094df727720,0x55b55e01e7ce0407,0xe11e50e155555df,0x1b1b001b5785df25,0x21b620060e51b500,0x1e17bfdbfbdb3e02,0x26f032f3e011e0db,0x8053df30e0db1100,0x93df3eb0b0df8213,0x80eb56f853f50389,0xe011eb3e8687cfeb,0xc4feb1120f6eb865,0x1132f78f1e8eb00,0x881e11e8f93df880,0xeb68f11eb0e081e0,0x2f33f88f2e8c4f00,0x8118118126f004,0x843f028a05df2008,0x52f8eb533520f46f,0x521585a5df5c4f,0xb0010036f8ab33f5,0x385df5455df1b5b1,0x16685df11b2e151b,0x1ab0042f178f1100,0x611b0e100b4f1b,0x339011002b4948f1,0x2200411205005449,0x3138f4244242244b,0x1b3e032c5e02402b,0xdf5b0df21e0995df,0x98f01e1b3e023b0,0x3660e361e01b21b2,0x5df1e6255df6b663,0x60e82e66b6868615,0x21df721df0e0866b,0x3602050ed0df4e0d,0xfb8fa8f86f76f003,0x1049f071fecf0c0d,0xab0eb0df076f60b,0x31df4e0bbdb0df02,0x3308b9f00ab50e0e,0xeb0df63f76f5c0df,0xd9f01017f8a9f100,0x3361df062f63fecf,0x2e9b809b0cb0e505,0x52112559b9bb1f,0xc0dfd8f665503305,0xab5b1cbcb96fc8f9,0x12e095f10e06d0df,0xe0100e0df0ae0df,0xb59f0e1002e0df6,0x6005f0c1f07b1df6,0x4b0683f8612060b,0xdf3324b4b24b24b2,0x1200b520020e5df0,0xf02260e252250022,0x60b0609f110dd0d,0xfd0df062e00cf60e,0x600e8f650c6f20e0,0xe1df6262ab0e60b6,0x2260269f20f6f00e,0x364e00f1df60e0,0xab0050e0f4fbf0df,0x68b68b220d665656,0xe3660e8b662f1df,0x1dfef0df663365,0x8b8b65665220b2e6,0xf262bb2bb2bb1bb6,0x22621601df165135,0x22522522bb20d0df,0x167b1121432df17b,0xdf6110b61150e17b,0x10532df1ac065901,0x1e1ac16ab11ac110,0x1131326107f510e0,0x11fb0e131103133,0x50110551c9f11c11,0xab1ccdcdabab0cd0,0x633150052110e2cd,0x2df0d0df0eab6622,0x105b0d4f553d3f36,0x110555b5b82f2e5b,0xf665522688650010,0xaa2df1660dfd4f19,0x17f0df1316ab1121,0xdf2176f535f6150e,0xb50599fe6f113bb2,0xb27b0057bdb2df57,0xe500533550e3567,0x266520e500af0df6,0x64b20e11d2df14b,0xf216500d4f5112e,0xc0e16ab21bd2df11,0x8f5510b60e199f1d,0xf5b50df6550e121a,0x6ab5b50df2abdd2d,0x60e50b55005f0df5,0x9f6252559c0df0e5,0xfd2df1760df00222,0x1e6f1d5f16ab1121,0x50e186f535f6150e,0xb113e2df1d0f6521,0x100160e161d0f16a,0x16229f62ab6ecf60,0x8e2df5050df12100,0xf3356ab5050df2ab,0x6500515520051f0d,0x5226225db0df535f,0x1322fc0ba92df60e,0xc92df6ac6ac60b21,0x3620e3666bacac66,0xe26620b0e60b663,0x211020e12124b14b,0xdf6c40df2212ab21,0xcf92df2c40df2c40,0x6f2200620e062624,0x1317e05e2eb0df29,0x2110b6113e00f0df,0xed0e06060e1000b6,0xdf3366ed60eed10,0x60e50010061160ee,0x43df5562626ab40f,0x66230b6ff0df14ba,0x24b4b24b24b204b0,0x1df520e025220b31,0x62e2dd2332212320,0xb4b24b24b204b022,0x2233200235503104,0x5225fb215f6220b8,0x5eb2eb104df5eb62,0x535521150b0056eb,0x60e50e25eb533500,0x33060d60e0d600d0,0xdf0d655300321120,0x154df57b55226ce0,0x37b00167b57b27b,0x8f0df6550b61e530,0x28ac544df65257b5,0x316ac60eac60ac02,0xac62250053113ac3,0x4b24b105df54b1e2,0x26560e5255b564b5,0x4b2020015df24b05,0x500522ab264b24b2,0xf6220b215df1e262,0x515dfac220b415d,0x110eac0ac06000e2,0x325005311311acac,0x112e7b07b0661163,0x8650053003117b7b,0x9be8f5f0df551168,0x569b59b29b145df5,0x55225260e521159b,0x59b29b00645df59b,0xb6535353520069b,0x45df002252355355,0x526de0df115228,0x30ce0df200e27e02,0x3351e02112ce0205,0x15be0fd0df066006,0xdf0e02268861e021,0x13be0e55df2000e0,0xf02001162821e031,0x5df30b6216fcf55d,0xb60b8b200202026,0x881e0b365df945df,0x6330bdd1e2880b0b,0x66465df60b8b0b1e,0x655228660b680b0b,0x2e0b00b00e60b336,0x50052112550b0b88,0xdf0b8855abab3003,0xb00b00b8b0b0b4e0,0x52110e20b0b882e0,0x88fcfdd223183500,0x5df0b0a6f0b39f0b,0x10e0b00b0565dfa5,0x350053113110b0b1,0x665df6008811328,0x60035631e02112be,0x4b24b9a5df54b00e,0xe5253cd0df3564b5,0x9f22115522625260,0x2119f23e0102215,0x3e101ab2ae0df020,0x1100f600f00f600f,0xe022002200f66262,0x9f450df23b6f329,0xf021e06215024e02,0xdf201fe06200f2c6,0xf61e028d0df450,0x6200f2c6f2e0600f,0xf0e12d40df0e11e0,0xdf37d0df356d40d,0x6116005110110525,0xe05b235b157e0652,0xb2a9f21e06282024,0x1221ab20b0e12120,0xb21e127e0df10e2,0x25522ab2612820b2,0x20b200b06211e4f6,0xe52ab3ab320b0b28,0x28255120e0225000,0xb0b2820b200b01e,0x22500522ab23ab12,0xe01e20b80e2120e3,0x60015623e03ab327,0xc0b0b110b0100b12,0x1ec0df0e1311ac1a,0x1201021131210058,0x115113112210b0b1,0xb7e00b2100210052,0x1e0ab11e03117b17,0x2dcbbdcbb0ab1816,0xb10fab610f2110f1,0xbab621120e110f6b,0xc0dfbbbbaf0df56a,0x15102f2f01df1250,0x60ab010fab566512,0x8f63ab366bbab611,0x1206206026abab6b,0x565115005102f626,0x9f350df1169f9e06,0xbef0df0bf0df3117,0xfab11601df613e0a,0x121135f611e0181,0x505b0565b3e125b0,0xab5665652e10105b,0xab326ab1160ab0cd,0x1150050e1212ab63,0x126dab1120102166,0x1210031215113010,0xb11fc010fc1ab212,0x616113110b1fcfca,0x882820b121310051,0x5e263f2c8f20b0b2,0x280f8f0b0e26229f,0x52202d8f21e021e0,0x885820b022e00e20,0xdf538c0df3560b5,0x5225020553c0df55,0xb6550510b6505522,0xe0b21e0b73f6550,0xb20b680b860e80b2,0x57c0df550df52aba,0x6f620b8252256886,0x85820b73f650b65d,0x159b509b0560b858,0x5050e35055225212,0x3560b3e120b550b6,0x2e101062f536c0df,0xfe0f201fe0560560,0x666fe0f61e026d0d,0xe06283f22e0df2e0,0xa0fe0f638b0df36d,0xfe06283f21215606,0x1212609b639b3502,0x3ab320200fe0617f,0x1011215e00e1212,0x125c0df2260dfab2,0x2100105120e1531,0x80b1e02abab202fe,0xb1e00b2823e00b8,0xb860e10b210b121e,0x650c0c521120b680,0x560b512121215688,0xe02abab204fe00b6,0xb2823e00b880b1,0xf0350df1189f05fe,0xfabab001df61e0f4,0xfab1f01df61e0621,0xb553e120b3e0181,0x11df53111df356,0x5820b5605602e101,0xb509b0560b558581,0xe35055225252259,0x5515820b550b6505,0x3211df3560b0b50b,0x550e2502055550df,0x9b055650550b650,0x20e49b9bb1f9b9b8,0x455044050052abab,0xb204b04cb4311df4,0x4511df33244b0e24,0x2455000e42050054,0xb4ab611df414244,0x4311df40b0b22482,0x11df0b420e422424,0x24ab2080112ab004,0x44005051e4553ab3,0xb0845fc11df0e050,0xdfeb56000b052e00,0x2552255f11df5711,0xdf330b0561e0550e,0xb6e052e082112925,0xf0eb00f9f0b11dfe,0x4c8ab0020e11dfe9,0xe0b0e080e06081e0,0x80e051e0520b0b21,0x88650052abab20b6,0x811df620b8250056,0x490b13f2df005005,0xf62e2a0e2254df22,0xe1204918f1e2c14d,0x952002522a20020,0x1e24b4b22002992,0x5f321df25bf07bbf,0xf0210970021df3b5,0x2b0121df43ba421d,0x4fd200227724402b,0x4fd4411f66f521df,0x1124401104cb43b4,0xf0af000e4a050052,0x3b43b44a443b8b0d,0x500544a33201104,0x4242244b22004112,0x82f00a3272070424,0xe2df4af0622df110,0x31df02b76fbb02ba,0xdf3bbbe3fbe2df07,0xcccfce2dfa8f731,0x86fbb]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1:=[[w17,w22,w4,w0,w2,w3,w16],[w17,w105,w4,w0,w1,w2,w3],[w17,w554,w4,w0,w1,w2,w3],[w17,w20,w4,w11,w0,w1,w2],[w17,w20,w4,w0,w28,w1,w2],[w17,w20,w4,w0,w1,w14,w2],[w17,w20,w4,w0,w1,w2,w126],[w17,w20,w4,w0,w1,w2,w3],[w17,w20,w4,w0,w1,w2,w291],[w17,w20,w0,w1,w2,w5,w3],[w17,w381,w4,w0,w1,w2,w3],[w17,w302,w4,w0,w1,w2,w3],[w17,w170,w4,w0,w1,w2,w3],[w17,w35,w4,w0,w1,w2,w3],[w17,w38,w4,w0,w1,w2,w3],[w17,w34,w4,w0,w1,w2,w3],[w17,w43,w4,w1,w2,w3,w16],[w17,w31,w4,w0,w1,w2,w3],[w17,w31,w4,w0,w1,w3],[w17,w37,w4,w0,w1,w2,w3],[w17,w37,w4,w0,w1,w3],[w17,w4,w54,w1,w2,w3],[w17,w4,w0,w51,w1,w2,w3],[w17,w4,w0,w6,w1,w14,w3],[w17,w4,w0,w6,w2,w3,w16],[w17,w4,w0,w76,w1,w2,w3],[w17,w4,w0,w757,w1,w2,w3],[w17,w4,w0,w28,w1,w2,w3],[w17,w4,w0,w28,w1,w2,w16],[w17,w4,w0,w770,w1,w2,w3],[w17,w4,w0,w142,w1,w2,w3],[w17,w4,w0,w163,w1,w2,w3],[w17,w4,w0,w1,w143,w2,w3],[w17,w4,w0,w1,w191,w2,w3],[w17,w4,w0,w1,w774,w2,w3],[w17,w4,w0,w1,w775,w2,w3],[w17,w4,w0,w1,w40,w2],[w17,w4,w0,w1,w40,w2,w3],[w17,w4,w0,w1,w92,w2,w3],[w17,w4,w0,w1,w92,w3],[w17,w4,w0,w1,w164,w2,w3],[w17,w4,w0,w1,w103,w2,w3],[w17,w4,w0,w1,w14,w2,w16],[w17,w4,w0,w1,w72,w2,w3],[w17,w4,w0,w1,w86,w2,w3],[w17,w4,w0,w1,w86,w3],[w17,w4,w0,w1,w96,w2,w3],[w17,w4,w0,w1,w96,w3],[w17,w4,w0,w1,w2,w158,w3],[w17,w4,w0,w1,w2,w67],[w17,w13,w0,w1,w2,w5,w3],[w17,w11,w0,w1,w2,w5,w3],[w17,w0,w6,w1,w5,w3],[w17,w0,w28,w1,w2,w5,w3],[w17,w0,w1,w2,w5,w3,w16],[w177,w4,w0,w1,w96,w2,w3],[w177,w4,w0,w1,w2,w3],[w120,w4,w0,w1,w72,w2,w3],[w120,w4,w0,w1,w2,w3],[w29,w8,w4,w0,w1,w2,w3],[w29,w46,w4,w0,w1,w2,w3],[w29,w18,w4,w0,w1,w2],[w29,w22,w4,w0,w1,w2,w3],[w29,w20,w4,w0,w1,w2],[w29,w43,w4,w1,w2,w3],[w29,w63,w4,w0,w1,w2,w3],[w29,w83,w4,w0,w1,w2,w3],[w29,w57,w4,w0,w1,w2],[w29,w4,w647,w0,w1,w2,w3],[w29,w4,w15,w1,w2,w3],[w29,w4,w0,w6,w1,w2,w3],[w29,w4,w0,w337,w1,w2,w3],[w29,w4,w0,w1,w777,w2,w3],[w29,w4,w0,w1,w60,w2,w3],[w29,w4,w0,w1,w14,w2,w61],[w29,w4,w0,w1,w14,w2,w16],[w29,w4,w0,w1,w14,w2,w49],[w29,w4,w0,w1,w86,w2,w3],[w29,w4,w0,w1,w2,w62,w3],[w29,w4,w0,w1,w2,w5,w3],[w29,w4,w0,w1,w2,w158,w3],[w29,w4,w0,w1,w2,w41,w3],[w29,w4,w0,w1,w2,w3],[w29,w4,w0,w1,w2,w61],[w29,w4,w0,w1,w2,w16],[w29,w4,w0,w1,w2,w49],[w29,w0,w1,w14,w2,w5,w3],[w29,w0,w1,w2,w62,w3],[w29,w0,w1,w2,w5,w3],[w246,w4,w0,w1,w2,w3],[w247,w4,w0,w1,w14,w2,w3],[w247,w4,w0,w1,w2,w3],[w363,w20,w4,w0,w1,w2,w3],[w219,w13,w0,w1,w2,w3],[w219,w0,w1,w2,w3],[w87,w4,w11,w0,w1,w2,w3],[w87,w11,w0,w50,w1,w2,w3],[w87,w11,w0,w1,w2,w3],[w87,w0,w1,w2,w3],[w220,w4,w0,w28,w1,w2,w3],[w220,w4,w0,w1,w14,w3],[w220,w0,w1,w5,w3],[w365,w4,w0,w1,w14,w2,w3],[w365,w4,w0,w1,w2,w3],[w8,w168,w4,w0,w1,w2,w3],[w8,w33,w4,w0,w6,w2,w3],[w8,w33,w4,w0,w1,w2,w23],[w8,w19,w4,w0,w6,w2,w3],[w8,w19,w4,w0,w1,w2,w3],[w8,w250,w4,w0,w1,w2,w3],[w8,w22,w4,w70,w0,w2,w3],[w8,w22,w4,w75,w0,w1,w3],[w8,w22,w4,w0,w102,w1,w3],[w8,w22,w4,w0,w187,w2,w3],[w8,w22,w4,w0,w6,w3],[w8,w22,w4,w0,w1,w23],[w8,w22,w4,w0,w40,w2],[w8,w22,w4,w0,w2,w67],[w8,w56,w0,w5,w3],[w8,w20,w42,w4,w0,w2,w3],[w8,w20,w4,w11,w0,w1,w2],[w8,w20,w4,w0,w1,w2,w23],[w8,w69,w4,w0,w1,w3],[w8,w35,w4,w0,w1,w2,w3],[w8,w129,w4,w0,w1,w2,w3],[w8,w122,w11,w0,w1,w2,w3],[w8,w42,w0,w1,w5,w3],[w8,w43,w0,w1,w5,w3],[w8,w31,w4,w11,w0,w1,w3],[w8,w31,w4,w0,w1,w3],[w8,w309,w4,w0,w1,w2,w23],[w8,w10,w0,w1,w5,w3],[w8,w10,w1,w5,w3],[w8,w82,w4,w0,w1,w2,w23],[w8,w82,w4,w0,w1,w2,w48],[w8,w82,w0,w1,w2,w5,w3],[w8,w82,w0,w1,w5,w3],[w8,w257,w4,w0,w1,w2,w48],[w8,w413,w4,w0,w1,w2,w3],[w8,w205,w4,w0,w1,w2,w3],[w8,w73,w4,w0,w1,w2,w3],[w8,w37,w4,w0,w1,w3],[w8,w68,w4,w0,w1,w2,w3],[w8,w83,w4,w11,w0,w1,w3],[w8,w4,w13,w88,w2,w3],[w8,w4,w133,w0,w1,w2,w3],[w8,w4,w70,w0,w1,w2,w3],[w8,w4,w265,w0,w1,w2,w23],[w8,w4,w265,w0,w1,w2,w3],[w8,w4,w11,w0,w1,w2,w23],[w8,w4,w11,w0,w1,w2,w3],[w8,w4,w11,w0,w1,w2,w48],[w8,w4,w11,w0,w1,w2,w16],[w8,w4,w11,w0,w1,w5,w3],[w8,w4,w11,w0,w1,w137,w3],[w8,w4,w185,w0,w1,w2,w3],[w8,w4,w185,w0,w1,w2,w48],[w8,w4,w95,w0,w1,w2,w3],[w8,w4,w54,w0,w1,w2,w3],[w8,w4,w118,w0,w1,w2,w3],[w8,w4,w0,w328,w1,w2,w3],[w8,w4,w0,w111,w1,w2,w3],[w8,w4,w0,w58,w1,w2],[w8,w4,w0,w58,w1,w2,w3],[w8,w4,w0,w162,w1,w3],[w8,w4,w0,w66,w1,w2],[w8,w4,w0,w66,w1,w2,w3],[w8,w4,w0,w6,w39,w2,w3],[w8,w4,w0,w6,w88,w2,w3],[w8,w4,w0,w6,w2,w3,w112],[w8,w4,w0,w6,w2,w3,w16],[w8,w4,w0,w163,w2,w3],[w8,w4,w0,w1,w40,w2],[w8,w4,w0,w1,w284,w2,w3],[w8,w4,w0,w1,w88,w2,w23],[w8,w4,w0,w1,w72,w3],[w8,w4,w0,w1,w235,w3],[w8,w4,w0,w1,w2,w23,w216],[w8,w4,w0,w1,w2,w23,w112],[w8,w4,w0,w1,w2,w23,w16],[w8,w4,w0,w1,w2,w236,w3],[w8,w4,w0,w1,w2,w501,w3],[w8,w4,w0,w1,w2,w67],[w8,w4,w0,w1,w2,w217],[w8,w4,w0,w1,w2,w218],[w8,w4,w0,w143,w2,w3],[w8,w74,w0,w1,w3],[w8,w13,w0,w1,w5,w3],[w8,w15,w0,w1,w5,w3],[w8,w75,w0,w1,w5,w3],[w8,w7,w0,w1,w5,w3],[w8,w7,w1,w5,w3],[w8,w11,w0,w50,w1,w2,w3],[w8,w11,w0,w1,w2,w5,w3],[w8,w11,w0,w1,w5,w3],[w8,w0,w102,w1,w5,w3],[w8,w0,w6,w1,w5,w3],[w8,w0,w6,w5,w3],[w8,w0,w154,w5,w3],[w8,w0,w28,w1,w5,w3],[w8,w0,w1,w14,w5,w3],[w8,w0,w1,w2,w5,w3,w112],[w8,w0,w1,w23,w5],[w8,w0,w1,w23,w5,w3],[w8,w0,w1,w165,w5,w3],[w8,w0,w1,w5,w3],[w8,w0,w1,w5,w3,w48],[w8,w0,w1,w5,w3,w112],[w8,w0,w1,w5,w48],[w530,w4,w0,w1,w2,w3],[w366,w4,w0,w1,w2,w3],[w168,w4,w0,w1,w2,w3],[w46,w18,w4,w0,w1,w2],[w46,w22,w4,w0,w2,w3],[w46,w20,w4,w0,w1,w2],[w46,w148,w4,w0,w1,w2,w3],[w46,w57,w4,w0,w1,w2],[w46,w4,w110,w0,w1,w2,w3],[w46,w4,w0,w460,w1,w2,w3],[w46,w4,w0,w119,w1,w2,w3],[w46,w4,w0,w6,w2,w3],[w46,w4,w0,w1,w14,w2,w61],[w46,w4,w0,w1,w2,w23],[w46,w4,w0,w1,w2,w62,w3],[w46,w4,w0,w1,w2,w5,w3],[w46,w4,w0,w1,w2,w144,w3],[w46,w4,w0,w1,w2,w26,w3],[w46,w4,w0,w1,w2,w3],[w46,w4,w0,w1,w2,w61],[w46,w4,w0,w1,w2,w16],[w46,w4,w0,w1,w2,w49],[w46,w0,w1,w2,w62,w3],[w46,w0,w1,w2,w5,w3],[w532,w4,w0,w1,w2,w3],[w248,w4,w11,w0,w1,w2,w3],[w248,w0,w1,w5,w3],[w367,w4,w0,w1,w14,w2,w3],[w367,w4,w0,w1,w2,w3],[w249,w4,w11,w0,w1,w2,w3],[w297,w4,w0,w1,w14,w3],[w297,w0,w1,w5,w3],[w221,w4,w0,w1,w14,w2,w3],[w221,w4,w0,w1,w2,w3],[w18,w299,w4,w0,w1,w2],[w18,w89,w4,w0,w1,w2],[w18,w33,w4,w11,w0,w1,w2],[w18,w33,w4,w0,w30,w2,w3],[w18,w33,w4,w0,w1,w14,w2],[w18,w33,w0,w1,w2,w5,w3],[w18,w127,w4,w0,w1,w2],[w18,w115,w4,w0,w30,w2,w3],[w18,w115,w4,w0,w1,w2,w3],[w18,w19,w4,w0,w1,w2,w3],[w18,w201,w4,w0,w1,w2,w3],[w18,w105,w4,w0,w1,w2],[w18,w116,w13,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 3671 [0xf2dfecf067de2df,0x2df18fdb0dfbb02b,0x92df04727f34944f,0x18f00900eb0df08,0x68106f2df0400491,0x2df11018f0b31df0,0x1041f2df1018f00a,0x873df0047407004f,0xd63df1030a3a2720,0x9b404df631df3b02,0xa8b3b5eb37f3002b,0xe21df442255b83df,0x7f3beb3beb3b00eb,0xdf531df3b002b5b2,0x2255314dfa57b331,0x1df3b007b231df6a,0xca2aa250e9a0ba13,0x360df3bfcf2af996,0xdf80f3b65f3b5aa5,0x2b03b4df7d02b2c4,0xf3af676c4df47f3b,0xdf02b04f8c4df047,0x21df214740707b31,0x2720700274070bbb,0x20101a3b37220700,0x4070201021ac4df9,0x211255bb11bb4047,0xbb50c0df3ebb4774,0xbb731df12fbb5dc,0x7b12f0b8f4774407,0x115511505b4af02b,0x5bc31df77dc4dfa,0xc4df1023010210,0xc47f63f6c2747201,0x353c0df02b6c6c00,0x509b041df02beb3b,0x996ca7755a8cb3b3,0xf3b009b3b9bf31df,0x5af02b6ccb3ba21d,0x996c3b115511562f,0x102133011df141df,0x50b110b3b5c0df20,0xc0c69960c3b21125,0x2150106653b3b50,0x50803431df0331df,0xf050031df037f068,0x3601b2e02010585d,0xf00d21df01af1e03,0x6a5df1201c0c0f3a,0xaf1c5df0100c5df8,0xdf441df3b1305af3,0x501100e5341df111,0x1df0990100101105,0xf56c36a556c0df54,0xe57c0df211dfb41d,0x2550110841df3b0,0x6af099095a00a520,0x5aa5a41df3b8c0df,0x70841df3b941df3b,0x2d41df43ba9b2107,0x5222e43ba9b27317,0xe4c51df7af1e4cb5,0xafe2df155cbcb3b0,0xc0df43b9bd51df51,0x11f99221e4051df9,0x296f151df4cb3b44,0x5541e51e05651df2,0x54df1552269b5544,0x43b751df8af211a3,0x449b43bb1f51001,0x51df3b4994b4b440,0xb01a669b11f4cb4a,0x3b2e500a40e04003,0xc4df0e5224554556,0xb061df9b161df5a7,0x21a3b43ba2185f43,0x843b4b11a4b1013b,0x461df27cb49b11f0,0x1f50e41df44311df,0x1dfa50f41df54cb1,0x3b43b5549af9b56,0x3b9ba411f0110011,0x11f9b0b00a801104,0xe21122143b9ba11f,0x2d8f2000e2143b40,0x5211244011043b2,0x5543b9bb1f044050,0x4403b3b043b43b44,0xb11f3b3b00994b4b,0x3b75f0e3b9b3b449,0x9eb4df23b3b244cb,0xf3bc8f761df3b3b9,0x51df85f3b3b2211,0x53b3b52244cb3b44,0x3b3b5cb3bcbcb669,0xe50344351df3b665,0x5211244cb711df1,0x1df550e40cc11050,0xf4461df44451dfe5,0x1255411f411f9bb1,0xb859af009b521,0xf59b9b50330fb5df,0x61df66551dff51d,0xb151df761dfd41df,0x4533a01101ecb9b9,0x961df01105005400,0xdf0e3bccf3bdc0df,0x61df02b400c3b861,0xbbe0211243343e0b,0x491018f0e0a61df3,0x30334b0acc61df0,0x1e2114b4b1124b2,0x61df282d61df220e,0x11201fe011211fbe,0x212e0fb88aaf1e02,0x4df74030431e0121,0xaf068c68101043a8,0x3a45dfc45df4334b,0x1df068c68caf2b04,0x1dfa71df603033b7,0x1df11686667f6867,0xd6657f660e06617,0xe6871df6971df0e6,0x1e00d11daf01fe00,0x21e0181612e06886,0xbbd71df011014070,0xe018008800980e0,0xe018e04c81133008,0x2e12e01e33e01e17,0x9b2b2b9b80512e0,0x52112400401810,0x882b89b889b01105,0xbbf7792b84c0e82b,0x72df171e71df051,0x101077f152dfa4c7,0x1193f0452df3ba5b,0xf179f2df10072df7,0x72dfbf2df2b0af2d,0x10f91df7cf2df2ba,0x1e02b010077010e0,0x2df00203df2000e1,0xe21e02b0270200a7,0xe12277211303df10,0xf125151711f91df1,0x50e1227721e1503d,0x1be0903df1005171,0xdbeaf3e03e10101e,0x776913df1e087fdb,0x26b24692dfa13df1,0x2df2e0104c9b13df,0x770010af2df0bf,0x71010223e0203df7,0xb13df7161faf04,0x6bf140b40a23df01,0x1220e11e202097f0,0x4c1dfdb221001121,0x4e12cb1dfdb1df22,0x3df62e050fb02012,0xdfdb220221120068,0x1e0c7fbb1df225c1,0x297f0bf03a1df0e4,0x120e124422455a0e,0xdf504df228c8c221,0x31e016e0881dfa93,0xfdbfbfb0fb1e11e0,0x1df6b1dffbdb6c1d,0xbf0e01bf0fb1e15b,0x32f00100fbdbdb2,0xbf01e13e035e013e,0xa3fdbd81dfdbfb01,0x6f1e01e1013e0a5f,0x91df0940504df002,0x691df46f3f03b05,0xf0620026830604df,0x691df3366fb0b91d,0xfb2112dbdb591df,0xfb3bfc1ffb9a1df0,0x87f491dfdbfbdbfb,0xdf3c3bf3ff3f03b0,0x43b403b0791df3f3,0xf0504df3b64a91df,0x24bf43b403b0b91d,0x12b14df60e255a0e,0xdf47403b0220020e,0xe12330110c1fe91,0x7c02212120e12122,0xba07b00e147a7ca0,0x94df1201864df7a7,0x48f204a1df02b3b7,0x4df0205a1df0143b,0xf0020a7f02b94079,0xdf020c1f01494048,0x20b7f02b463b0994,0x103326b664a94df,0xb0e40e81df06b6b1,0xdf4048f02fa1df02,0xb1df01c84df9ad84,0x4df3b0994df00201,0xbf02bc84df3c3be8,0x84df9aeba0eb0208,0x922a0b94df029bff,0xca05c04b1df194df,0x8f020101594df9a5,0x208b1df4694df404,0xb1df794df994df64,0x24fb332328b30209,0x554422f94dfe94df,0x28b8b0e2c7f28b22,0x4250f44050f05225,0x55221e328b2bb1df,0x32324b3001212122,0x2ba4df8a4df24fb3,0xe2cb1df24b1e2442,0x1df427440ca4df03,0x115eb1df6b4df3db,0x228167105b3f7417,0x24b20e90e250e92a,0xe252254b7220c1df,0x415084df2dc21e11,0xb221122e14422772,0xd4df711270e1521b,0xb224c70d4df0210,0x120e90e2552550df,0x51e31e2004b71212,0xd0e1212120e90e25,0xdf0705e4df284dff,0xdf0709021c1dfcd4,0xf734c69602c3fcd4,0x67110023c1dfcd4d,0xe153b2d5f21e1001,0xe1fd4df720e9220,0x28372120e1520c12,0xdf720e93e23b3323,0x374e24c1df24b0e4,0xe91e2553b332328,0x25c1df2cb1e4df72,0xa1dfaa117252252,0xdf0e15bf0e970e1,0x12b02b01010151ec,0x1001e12b7077012b,0xe11e20201e11e77e,0xdf120e00e1211220,0x21e1e91df2db2d91,0x21123e05003201e1,0xb0fb2e04bf2db202,0x21123e0825df1e0f,0x91dfdbdb5a1df1e0,0xfb1e13e01ae022a,0xe1991dfdbdb7a1df,0xb8a1df1bf0fb0e01,0x1e19e015e03bfdbd,0xdfdbdb6a1df01bf0,0x5df41e01e13e0891,0x1df0bf2b04842b76,0x20026860865df0fa,0xb1df08b8b6091df0,0x7fb7f33665a1df09,0xdf7a1df2112dbdba,0x191dff81df0e0fa1,0xbf8a1dffbfb291df,0xafaa1dffbdbdbfb2,0x5b0fb0fb0e01e6be,0x200965dfa65df2e0,0xb8b1df1e02112002,0x825df05b0e0fbdbd,0x5df600e85df1b3e0,0x2002112293ffb2c8,0x121e0faf2db295f0,0xa95df1b6e013e012,0x3e0577feb1df51e0,0x50381df0660fb3f6,0xdf3e01e108fe0656,0x1010491dfdbdbaa1,0xb0e20e122022e01e,0x4e100112112121cf,0x880e0205009b0e12,0x212002d41dffb200,0xdb5df82e00e2001,0xe0202b3feb5df03,0xf00c85df2e0965df,0x1df24c4c23e08c5d,0x81df021df1c1df4a,0x5df7e04c24c23e08,0x5dfdb1e0db0600a6,0x121dffb5a1df008c,0x1df70fc3fa7f00fb,0xe04c24c200121259,0xfbdbdb7a1df5e018,0xdb2e0db11001e100,0xc1f3e01e19e014e0,0xb2e01e13e0fbdbdb,0xdb08c5dfdb3e01b1,0xdf691dfdbdbb7f00,0xc2db200fbdbdb1b1,0xb331bb3f7e012121,0xbdb3c1df0db0c3fd,0x2120edbfb0edbfbd,0xdf3e0dbdb0db0db1,0x8c5df5e0a95dfe85,0xdbdb8bf3e021c1c2,0xe01c2db23e0791df,0x2030035503300112,0x1107255220020e9,0x9209520020e5a002,0x54b722abf24b0029,0x12400401101e2522,0xb00bbf3370500551,0xf7db72fac1dfcbfd,0x244942cb2e7fd711,0xd1df2440c55441cf,0x2001152550e20e42,0x56755445541e5211,0x44492df2423df425,0x13311e2422444b99,0x4554df4b000e44b0,0x664b4c40c4774994,0x4dfa32c74df3b223,0x14c01b4df11201c9,0x552212500240e041,0x5545564b55fbf54b,0xcdc1df44b4c09554,0x4c74df2fd2024b00,0x242244b224220024,0x44c0011001104244,0x4b07002001104772,0x724bfc1dfebf4c4c,0x37247312d74df347,0xd1df070026ce74df,0x544a33201100c725,0x5547220041120500,0x99443b4b00424424,0x444b4c4b4c004b70,0x4499443b20c3e74b,0x43b0e244224b7220,0xc722fd4df70e2554,0x244dbf70e25520c0,0x10500544625df29b,0x1df2550e41120cc1,0x244c0e40e24424bc,0x500205255725df33,0xf00211209b5df002,0x20d1df3d1df25d1d,0x60e2cc1df252fbf5,0x21e00c0c22db24b2,0x22002de04114a33,0x80149340d94df030,0x1e19e018e08d1df0,0x12e01e13e01e83e0,0xa0121004b2b4b809,0xb117050054004a33,0x74b874b8224b8004,0xf014944048f02b1e,0xb009709d1df0ad1d,0x18e07711331e012,0xe11e01e33e01e17e,0xdf9bcd1df0511e01,0x5411443340110bd1,0xc79bdd1df0110500,0xdf44894bd1df0e74,0x4990e4102df74002,0xb48494cbcb55224,0xf744402df4502df4,0xdf94802df244a02d,0xc0c551e46e1df641,0x1df49734172df660,0x1743c170272df0ed,0xf110372df04de1df,0x7744ad446860522d,0xffd1df55994470e4,0xcf70272df0220d0d,0x7043cc32dfa32df5,0x2dfc32dfae32df10,0x52dfa5b7070490b3,0x272df71649252df6,0x244bb523df544907,0x44955e1df1e50e47,0x33df20333df020e5,0x221e1df0820]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2:=[[w18,w306,w4,w0,w30,w2,w3],[w18,w42,w4,w0,w30,w2,w3],[w18,w42,w4,w0,w21,w2,w3],[w18,w42,w0,w1,w2,w5,w3],[w18,w38,w4,w0,w1,w2],[w18,w225,w4,w0,w21,w2,w3],[w18,w256,w4,w0,w1,w2,w3],[w18,w34,w4,w0,w1,w2,w3],[w18,w203,w4,w0,w1,w2,w3],[w18,w43,w0,w1,w5,w3],[w18,w31,w4,w0,w1,w2],[w18,w37,w4,w13,w0,w1,w3],[w18,w37,w4,w0,w1,w3],[w18,w4,w208,w0,w30,w2,w3],[w18,w4,w208,w0,w1,w2,w3],[w18,w4,w13,w11,w0,w1,w2],[w18,w4,w13,w0,w30,w2,w3],[w18,w4,w13,w0,w1,w2,w3],[w18,w4,w13,w0,w1,w104,w3],[w18,w4,w13,w0,w21,w2,w3],[w18,w4,w109,w0,w1,w2,w3],[w18,w4,w109,w0,w21,w2,w3],[w18,w4,w70,w0,w1,w2,w3],[w18,w4,w451,w0,w1,w2,w3],[w18,w4,w106,w0,w1,w2,w3],[w18,w4,w124,w0,w1,w2,w3],[w18,w4,w95,w0,w1,w2],[w18,w4,w54,w0,w1,w2],[w18,w4,w0,w30,w194,w2,w3],[w18,w4,w0,w30,w88,w2,w3],[w18,w4,w0,w142,w1,w2],[w18,w4,w0,w163,w1,w2],[w18,w4,w0,w1,w215,w3],[w18,w4,w0,w1,w283,w2,w3],[w18,w4,w0,w1,w88,w14,w2],[w18,w4,w0,w1,w72,w2],[w18,w4,w0,w1,w86,w2],[w18,w13,w0,w79,w1,w2,w3],[w18,w13,w0,w1,w2,w5,w3],[w18,w11,w0,w1,w2,w5],[w18,w0,w6,w1,w5,w3],[w18,w0,w28,w1,w2,w5],[w18,w0,w1,w88,w2,w5,w3],[w113,w4,w13,w0,w1,w2,w3],[w113,w4,w15,w0,w1,w3],[w113,w4,w11,w0,w1,w2],[w113,w4,w0,w28,w1,w2],[w113,w0,w1,w5,w3],[w368,w4,w13,w0,w1,w2,w3],[w369,w4,w0,w6,w1,w3],[w121,w42,w4,w0,w1,w2,w3],[w121,w4,w13,w0,w1,w2,w3],[w121,w4,w15,w0,w1,w3],[w121,w4,w11,w0,w1,w2],[w121,w4,w0,w28,w1,w2],[w121,w0,w1,w5,w3],[w89,w4,w0,w1,w14,w2],[w89,w4,w0,w1,w2],[w199,w4,w0,w1,w14,w2],[w199,w4,w0,w1,w2],[w370,w33,w0,w1,w92,w2,w3],[w370,w0,w1,w92,w2,w3],[w371,w0,w76,w1,w2,w3],[w84,w33,w0,w6,w1,w2,w3],[w84,w19,w0,w6,w1,w2,w3],[w84,w19,w0,w1,w2,w3],[w84,w22,w0,w6,w1,w3],[w84,w35,w0,w1,w2,w3],[w84,w45,w0,w1,w2,w3],[w84,w0,w51,w1,w2,w3],[w84,w0,w6,w1,w2,w3,w16],[w84,w0,w6,w1,w41,w3],[w84,w0,w6,w2,w3,w16],[w222,w130,w0,w1,w2,w3],[w222,w34,w4,w0,w2,w3],[w33,w116,w13,w1,w2,w3],[w33,w38,w4,w0,w2,w3],[w33,w34,w4,w0,w1,w2,w3],[w33,w34,w4,w0,w2,w3],[w33,w31,w4,w0,w1,w2,w3],[w33,w37,w4,w0,w1,w2,w3],[w33,w4,w0,w30,w2,w3],[w33,w4,w0,w77,w1,w2,w3],[w33,w4,w0,w77,w2,w3],[w33,w4,w0,w1,w2,w23],[w33,w4,w0,w1,w2,w104,w3],[w33,w4,w0,w1,w2,w137,w3],[w33,w15,w0,w1,w2,w5,w3],[w33,w11,w0,w1,w2,w5,w3],[w33,w0,w1,w14,w2,w62,w3],[w33,w0,w1,w14,w2,w5,w3],[w127,w83,w4,w0,w1,w2,w3],[w127,w57,w4,w0,w1,w2],[w127,w4,w0,w1,w2,w5,w3],[w127,w0,w1,w2,w5,w3],[w146,w20,w4,w0,w1,w2,w3],[w146,w4,w0,w76,w1,w2,w3],[w146,w4,w0,w1,w2,w3],[w115,w4,w0,w30,w1,w2,w3],[w115,w4,w0,w30,w2,w3],[w115,w4,w0,w1,w2,w3],[w19,w22,w4,w0,w6,w1,w3],[w19,w22,w4,w0,w1,w2,w3],[w19,w20,w4,w0,w1,w2,w3],[w19,w35,w4,w0,w1,w2,w3],[w19,w178,w4,w1,w2,w3],[w19,w42,w4,w1,w2,w3],[w19,w43,w4,w1,w2,w3],[w19,w82,w4,w1,w2,w3],[w19,w228,w4,w0,w1,w2,w3],[w19,w63,w4,w0,w6,w2,w3],[w19,w63,w4,w0,w1,w2,w3],[w19,w83,w4,w0,w6,w1,w3],[w19,w83,w4,w0,w1,w2,w3],[w19,w57,w4,w0,w1,w2,w3],[w19,w4,w650,w0,w1,w2,w3],[w19,w4,w45,w1,w2,w3],[w19,w4,w13,w1,w2,w3],[w19,w4,w15,w1,w2,w3],[w19,w4,w11,w1,w2,w3],[w19,w4,w0,w51,w1,w2,w3],[w19,w4,w0,w6,w1,w2,w3],[w19,w4,w0,w6,w1,w5,w3],[w19,w4,w0,w6,w1,w41,w3],[w19,w4,w0,w6,w60,w2,w3],[w19,w4,w0,w6,w2,w41,w3],[w19,w4,w0,w6,w2,w3,w16],[w19,w4,w0,w77,w1,w2,w3],[w19,w4,w0,w28,w1,w2,w3],[w19,w4,w0,w1,w92,w2,w3],[w19,w4,w0,w1,w44,w2,w3],[w19,w4,w0,w1,w60,w2,w3],[w19,w4,w0,w1,w14,w2,w3],[w19,w4,w0,w1,w2,w5,w3],[w19,w4,w0,w1,w2,w41,w3],[w19,w4,w0,w1,w2,w3],[w19,w0,w6,w1,w44,w2,w3],[w19,w0,w6,w1,w2,w5,w3],[w19,w0,w6,w1,w5,w3],[w19,w0,w1,w44,w2,w3],[w19,w0,w1,w2,w5,w3],[w128,w4,w0,w6,w1,w2,w3],[w128,w4,w0,w1,w2,w3],[w250,w4,w0,w6,w1,w2,w3],[w250,w4,w0,w1,w2,w3],[w201,w4,w0,w1,w2,w3],[w251,w4,w15,w0,w1,w2,w3],[w251,w15,w0,w59,w1,w2,w3],[w377,w11,w0,w50,w1,w2,w3],[w379,w4,w0,w6,w1,w2,w3],[w379,w4,w0,w1,w2,w3],[w223,w4,w0,w1,w2,w26,w3],[w22,w12,w0,w1,w2,w3],[w22,w139,w4,w0,w1,w2,w3],[w22,w69,w4,w0,w2,w3],[w22,w38,w4,w0,w2,w3],[w22,w34,w4,w0,w2,w3],[w22,w63,w4,w11,w0,w2,w3],[w22,w4,w161,w0,w2,w3],[w22,w4,w106,w0,w2,w3],[w22,w4,w15,w1,w26,w3],[w22,w4,w71,w0,w1,w2,w3],[w22,w4,w75,w0,w1,w2,w3],[w22,w4,w11,w0,w2,w16],[w22,w4,w0,w58,w1,w2],[w22,w4,w0,w66,w1,w2],[w22,w4,w0,w6,w1,w39,w3],[w22,w4,w0,w6,w1,w26,w3],[w22,w4,w0,w30,w2,w3],[w22,w4,w0,w155,w1,w2,w3],[w22,w4,w0,w1,w40,w2,w26],[w22,w4,w0,w1,w14,w26,w3],[w22,w4,w0,w1,w2,w23],[w22,w4,w0,w1,w2,w26,w67],[w22,w4,w0,w14,w2,w16],[w22,w4,w0,w2,w26,w3,w16],[w22,w4,w0,w2,w48],[w105,w148,w4,w0,w1,w2,w3],[w105,w57,w4,w0,w1,w2],[w105,w4,w0,w119,w1,w2,w3],[w105,w4,w0,w1,w2,w5,w3],[w105,w4,w0,w1,w2,w26,w3],[w105,w0,w1,w2,w5,w3],[w380,w0,w1,w14,w2,w62,w3],[w56,w43,w0,w1,w2,w5,w3],[w56,w10,w0,w1,w2,w3],[w56,w10,w1,w2,w3],[w56,w82,w0,w1,w2,w5,w3],[w56,w4,w15,w0,w1,w2,w3],[w56,w15,w0,w1,w2,w5,w3],[w56,w11,w0,w1,w2,w5,w3],[w56,w0,w1,w14,w2,w5,w3],[w252,w0,w1,w2,w5,w3],[w20,w170,w4,w0,w1,w2,w3],[w20,w116,w13,w0,w1,w2,w3],[w20,w38,w4,w0,w1,w2],[w20,w34,w4,w0,w1,w2,w3],[w20,w34,w4,w0,w2,w3],[w20,w31,w4,w0,w1,w2],[w20,w4,w13,w11,w0,w1,w2],[w20,w4,w106,w0,w1,w2,w3],[w20,w4,w75,w0,w1,w2,w3],[w20,w4,w95,w0,w1,w2],[w20,w4,w54,w0,w1,w2],[w20,w4,w0,w76,w1,w26,w3],[w20,w4,w0,w77,w1,w2,w3],[w20,w4,w0,w141,w1,w2,w3],[w20,w4,w0,w338,w1,w2,w3],[w20,w4,w0,w28,w1,w2,w26],[w20,w4,w0,w1,w14,w2,w26],[w20,w4,w0,w1,w72,w2],[w20,w4,w0,w1,w86,w2],[w20,w4,w0,w1,w2,w287,w3],[w20,w4,w0,w1,w2,w104,w3],[w20,w4,w0,w1,w2,w351,w3],[w20,w4,w0,w1,w93,w26,w3],[w20,w11,w0,w1,w2,w5],[w20,w0,w1,w14,w2,w5],[w20,w0,w1,w2,w5,w26,w3],[w147,w4,w15,w0,w1,w2,w3],[w147,w4,w11,w0,w1,w2],[w147,w4,w0,w1,w14,w2],[w202,w4,w11,w0,w1,w2],[w202,w4,w0,w1,w14,w2],[w253,w4,w0,w1,w2],[w300,w4,w0,w1,w2],[w382,w4,w0,w141,w1,w2,w3],[w12,w4,w0,w6,w1,w2,w3],[w12,w4,w0,w6,w1,w3],[w12,w0,w6,w1,w2,w5,w3],[w12,w0,w6,w1,w2,w3],[w12,w0,w6,w1,w5,w3],[w12,w0,w6,w1,w3],[w12,w0,w1,w2,w5,w3],[w12,w0,w1,w2,w3],[w12,w0,w1,w5,w3],[w139,w4,w0,w6,w1,w2,w3],[w139,w4,w0,w1,w2,w3],[w302,w4,w0,w77,w1,w2,w3],[w170,w4,w0,w1,w2,w3],[w69,w4,w0,w6,w1,w3],[w69,w4,w0,w6,w2,w3],[w69,w4,w0,w1,w2,w3],[w69,w4,w0,w1,w3],[w69,w4,w0,w2,w3],[w35,w42,w4,w0,w1,w2,w3],[w35,w148,w4,w0,w1,w2,w3],[w35,w63,w4,w0,w6,w2,w3],[w35,w63,w4,w0,w1,w2,w3],[w35,w4,w13,w0,w1,w2,w3],[w35,w4,w0,w119,w1,w2,w3],[w35,w4,w0,w6,w1,w5,w3],[w35,w4,w0,w6,w60,w2,w3],[w35,w4,w0,w1,w44,w2,w3],[w35,w4,w0,w1,w39,w2,w3],[w35,w4,w0,w1,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 4265 [0xdf043ca33dfa73df,0xb73df043c0120a73,0x130c73df047224d0,0x6b44f73df2468062,0x449920e4843df244,0x3df022ed1df0e255,0x53df153df4d4d0b7,0x3df309c047353df2,0x3df20d73df049286,0x73dfb73df32492f6,0xdf20e00d0604902a,0x6fe1df60050e0483,0xd600668660f1df0,0x2448be04df540022,0x442591e50e4493df,0xf3e1df700e28b0e5,0xdf2662aa66221e1d,0xf0f660e90e655714,0x2b954df474df22,0x60082954df38f246,0x8cd54df34374df94,0x20474df0268b948b,0x12038f02460e02b1,0x2602b0e209460082,0xb22954df0674df02,0x64df2038f0746002,0x9460e08264df1a4,0x564df954df0674df,0xb364df264df064df,0xf1a7ba07b0746002,0x2038f0946e8f764d,0x874df094602b64df,0x946fe1df2c64df20,0x46002474df674df2,0x8b7094df72e8b889,0x774422558b8b8899,0xdf6e1dfce1df8855,0x94df7ae1dfe7fbe1,0x6ff7f0b0b992cf73,0xf80f80f22554499a,0xf0707e4dfb74df30,0x4df07013c4068b4d,0x2722727883c4068b,0x544552770e299227,0x7992272722727885,0x31122559972440e2,0x2270e6557760e173,0x9407018b4df79595,0xdf266805bd1df417,0xf50b2e59159228e4,0x5254450c841df573,0x9359229e4df26685,0xcb544553cf585595,0x122bc15df20e5225,0x15df0223e1df2b02,0x6224e1df0602120d,0x355df6b6633650e3,0xe656652286681e6,0x68b68b8b68bd7f8b,0x10060425df05b08b,0x60d52e0185df2001,0x5650cf0600b0f600,0xe160054f6262006,0xfd1df2112620e165,0xbb2522522bbbb2bb,0xdf010e95df1bb0e2,0x20774df0386062b5,0x908f6f1df0101321,0xe012b4e0303b0e0,0x93b93b110061e02b,0x8b4648b3b4cf3b3b,0x7b84df78b338b0e3,0xf8b88b0d8b8c998b,0xf1df08f9988b9f1d,0x3b3b8b5f1df8b8b4,0xb1e1bb1e70e1bb77,0x708f1bb0e1bb0e1b,0xe0110e7bb19bb4cf,0x3e01e19e0b95df18,0x3e11e01e89f1df8,0x1df0082215038f4e,0x2e02b00170e092af,0x73df077990075b33,0xf1df9df1df02130d,0x1012150874df021e,0xb3e033b092cf1df0,0x23b3b9292113e012,0xbf94df984df8b882,0x8b8c9960e48b3328,0xe29988bff1df8b8,0x67763b3b2bf1df8b,0x122e121e12272711,0xe1271e219bb22172,0xf83e01e19e018e00,0x3e03e13e01e8ff1d,0xdf484004940e0488,0xf4224411df40bb02,0x44221e4e41df902d,0xf741df0b880b9422,0x72302df1b0df602d,0xb80b1e90e4a02df,0x8f0bc02df8227728,0x2df220c0c227722f,0x2200202df0e270,0xf02df43e02b42e04,0x2e044224504f41df,0x2772d02df6e02df6,0x10115e0277200fe0,0x5b0565b553e125b1,0x5665652e10105b50,0xdf550e12d40df0e1,0x50df3412df356d40,0x2611600511011052,0x53d3f662dffb1165,0xf2e5b105b0512df5,0x50010110551e5b82,0x12df66552260b0b6,0xe11d2df14b512df6,0x512df5112e064b22,0x60eed10ed0216500,0x160a12df3366ed0e,0xab31f60e50010061,0xbf15df54b5562626,0x5255b564b0e54b24,0x4b24b854b526560e,0x253712df3564b0e5,0x22115522625260e5,0xdf23e010221912df,0xb2812df020021612,0xf2b600f662e101a,0x200f662621100f60,0x5a5733df7b522002,0x1c23df6550b61e52,0x5a0e5214df2563b1,0x10315522073df62e,0x3df73b0e211e321e,0xf4ba3d711441e254,0x1df7a3d6b7ddf12d,0x3dfa2422df715bed,0x22df3b116a5522a6,0x51324df1fb122df0,0xdf003137315293df,0x2b0322df71315a14,0x7420029b4df72207,0x21fb3309f522df47,0xa3b00fb4dfa22a2b,0x22072b0115b622df,0x4c47bd4df4200277,0x3001202fd726d0df,0x13146c2001601231,0x18133122df150500,0x1f12df1686f45df2,0xf1341ab5df1222df,0x501001ab5051bb5d,0x74679944000e471c,0x1077cdad4822df47,0xec4df007cc4df001,0x110e247ecaad1ccd,0xcda5df51c0e01c52,0xdf221331fa5df001,0xab1e1c66722df922,0x8f1ad1cfd1df1ccd,0x4f3a632df491101,0x732df412df832df1,0xa101105501100e5,0xdf932df400411a0,0xb01e2077035aa57d,0x200230f30f2202b2,0xf28d0dff32df4774,0x11a0220110230f30,0x42df4114100100a,0x2dfaa52df2aa2b6f,0x5b5bb52df1100151,0x1a5b1d4f352df3ba,0xfa5b4749746a5b49,0x114df5c42df6252d,0x655952df62e520e5,0xe25522112d42df2,0xe42df23b22852df6,0x52df62e520e51e05,0x66aa55229963b557,0x2df5b052df662df3,0x52df552df00330f4,0x82f110015b5bd3f0,0x5a01a6491a0b15b,0x11a5101a60e522e5,0x50e0a006252254e2,0x50e9a60e525e500a,0xf2aa263b660ea99a,0xf0e63b6a5aa5942d,0xdf3555b562df1d4d,0x5b011055d3f5b662,0x1242dff42dff52df,0x5b01742df2612df0,0x2df5062df10f52df,0x66262dfa62df6784,0xfa10224770225a01,0x100e5462df5b762d,0x110e014ba011001,0x55b862df4a6c14ba,0x5ba5b5b00a101105,0x501102219f200210,0x82f4994100101105,0x3f5b555b6a55225b,0xdf442df1e510013d,0x21105b5b5577f062,0xb1b6885df00132df,0xfc52df2255b5b561,0x42df93f77f66a42d,0x162df642df542df3,0x5564f262df3b0df,0x688610014b110211,0xfa62df66554b4b22,0x5b10110555b82f74,0x232df11462df00,0x5b5b5226886ea5df,0xd3f66b42dfd52df5,0xd62df5a355b5b93f,0xf43b55c62df712df,0x52112440110b62d,0xbcd0dfe62df1e450,0x143b43b44552243,0x10500a01100e15b1,0x15b0e14994100101,0xdf1170200a01102e,0x2df4114100100272,0x172df30f7dd0df37,0x7b163b50500150e7,0x35031472df1e50df,0x50df572df17b63b5,0x1ac436b45df4131e,0x5b112b5b110672df,0x10110500a00e100,0x2e12b0e15b499410,0xdb4df02b115b112b,0xdf17b10e0bb8c4df,0x6111d2df510e0bb2,0x120bd2df611fd2df,0x101721df56ab100,0xdfce2df002b06521,0x2b010e0ed0df1be2,0x19f2df1cf2df11e0,0x3df711503df7110,0xa2e2002277212e03,0xe211200114422422,0xf62e5a0e52522670,0x355227720011e63d,0x31e27b20171b72df,0x1100221144224223,0x70055111e53320e5,0x52e00e5050033052,0xa9ca19c102b2600e,0xfb102b00fd0df43b,0xe0df084df3bafba1,0x1e64477462e70050,0xb53760e7622776b7,0x47b3353355de4df7,0xb55254455da4df65,0xdf6b235255265527,0xf6247b3323322ee4,0x70e271e24422aa4d,0xdf002b530f4df2e2,0x230f21e02b0204b4,0x223c7240200764df,0x110e0220c6f3e044,0xc4df5c4df0e02b20,0x53c4df0cbbe3f153,0x20c72df6c7d6c2b,0x864df2fd21e02b,0xe04422fd4df62402,0x20270e02202e0df3,0xb5c4df4b4df0cccf,0x204004224224225b,0x51df22b729f24c1e,0x2202df71e2c72df0,0x6c72df606c4df700,0x7207072720e07007,0x11e01e700fe07727,0x77040071a301133,0x47470e499454df70,0x5f54df3017766464,0xdf5b20df10b4df11,0xc050df14b0110d71,0x2b47d72dff72df61,0x5df3355bb2c4df0,0x5df8a5df0e52005c,0xdf082df11500519a,0x5050df5226225e72,0x4852b40cc16bb60e,0x1224df1ab8bc1df1,0xfd82df16583df503,0x7b107bf82df8e82d,0x110301007b5e128f,0x17b1100110c3df8,0xb00582df1e17b7b0,0x8101017b88682df7,0x1010e00e16a3df11,0x6e14d3df82e10030,0x7b582df007b482df,0x82df882df8a82df8,0x2df182e1010e0117,0x86331344df108098,0x131587f7bc82df16,0x282df17b00163b05,0x2df16225df505131,0x5df17b0582df7b38,0x2df06cf168636177,0xb5df18eaf682dfb8,0x1df1982df6850519,0x5df331cabab80cc,0x1000e1250051001b,0x3e1192df1092df2e,0x93b00e16bb81ab18,0x44bb44df24221fc4,0xb71e272244994224,0x2df2255aa3b62493,0xf242241f1e60e929,0x3df242448c44424d,0xf0e2442299224439,0x5c294ac6b35c2227,0xe78946afba1fb194,0xdfb92df8878b992,0x2e7822774422994e,0x9f6b0b0b7294df99,0x65f592df1e244993,0xc943b3b411150df0,0x94c50df0940b15c5,0x61dfd92df0074bb0,0x2722fd4df279978a,0xf2d6f20b3e29d4df,0x9922442792df941d,0xf27221e4df279978,0x22e92df281e2ad4d,0x120991e2a21df244,0xb120012094ac200,0x947c001cb4df0942,0x20e3641bb01db4df,0x866055df66866336,0xdf6b0e60e2662866,0x6266b66b66b6b392,0x51df20020e0620e0,0x4c6e24c4c2d92df1,0x14a5df04c2811df,0xdf186d92dfca5df0,0xf1f50df0b10516a4,0xe374494a2df2a2d,0xac6bac6b78b99337,0x71a2df7799ac6b87,0x799443a2df4a2df,0x87c40df2b700770e,0x4a2df2b2bc40df2b,0x77899dc1df0e775f,0x6644993327aa4df6,0xe0670e2672996687,0xe021e022fd4df271,0xdbf2e20351df20,0x127721e11e71e109,0x5a2df22e17e0df9e,0x21e95e71e12b21df,0xf82277280b80b447,0xb227722e4f0b6a2d,0xc7a2df05c92e2bbb,0x1067010e010224a,0xe14b0e014b1522b1,0x2df5b2df4b11e052,0xe14b0e1514b14b4b,0x163b2df0e13d2df2,0xdf4b00242df4b14b,0x6a85df01004b1ca2,0xb1e0100b2df1c2df,0xc2df04b101121e04,0xd2df55442df7b56e,0x16565110e051af0,0x5261381df024d2df,0xf4df5b5b132df656,0xdf62c19c2df11e0b,0xc2df1bf85df1bfc2,0xdf7b6b2df485df6c,0x2c2df1eb2df7b542,0xe01b2df1fa2df11,0x11da2df1b1b7c2df,0x61b1198f015d2df0,0xdf6c2dfc22df1ab1,0x2df120e18b2df212,0xd2dfab6ac2df215d,0xf7b2df5bc2df6ab2,0x25642df342dfdc2d,0xf381df26abab6211,0xea2df6568c2df595,0x32df184f26d2df12,0x11e014e0cf4df332,0x2df0e8ed2df60510,0xb00cb2df7a5df68d,0x7b003c2df0fb2df7,0x13e0113e012b2df0,0x601b0cd2df001b1,0xb2df7b7bd22df0ab,0xf50e01012d210e09,0xf6ab0e2dfab61d2d,0xdb2df521127d2d,0x2df56ab7b65d21df,0xe2df121095f0e01d,0xf050dd2df5194f23,0xab2df7b7be22df0c,0x11d2df1312d111e0,0xdf1b2e2df1b8a2df,0xc2df2e19d2dfad2,0x5c2df0e1004c2df1,0x2e1010e0117b1b1b,0xb1010101e2df111b,0xe0511a3e0ee2df02,0xa4fde2df5e049945,0x511a011022403b9,0x6f2df40041001011,0x4f4f2df04f04f49f,0x1022111e0113b3b1,0x3df20e1812df200e,0x727200212742df10,0x500223c720e011e0,0x3df500703df3e02b,0x657501505842df40,0x12e015e0a3321e0,0xdf0014e04420e924,0x2e01200221120ae0,0xf201100202121201,0x7211007f2df2df2d,0x10101010ff2df727,0x21e01e11e72e1010,0x721e08f2df2ef2df,0xfe0003df62603df,0x1472343b2e067760,0x40b01bed000f0143,0xdf2245c06213df00,0x401246313dfed613,0x10110740fa4df11,0xd014bca2df1b1bed,0x740110e01104b1be,0xf7434ab4dfa54df3,0x4100110746713d,0x74a03dfd03dfed7]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3:=[[w35,w4,w0,w1,w2,w26,w3],[w35,w0,w6,w1,w5,w3],[w35,w0,w1,w44,w2,w3],[w35,w0,w1,w2,w5,w3],[w129,w4,w0,w6,w1,w2,w3],[w129,w4,w0,w6,w2,w3],[w129,w4,w0,w1,w2,w3],[w303,w4,w0,w6,w1,w2,w3],[w303,w4,w0,w1,w2,w3],[w224,w4,w0,w6,w1,w2,w3],[w224,w4,w0,w1,w2,w3],[w559,w4,w0,w1,w2,w3],[w562,w212,w0,w1,w2,w3],[w387,w118,w0,w1,w2,w3],[w122,w38,w0,w1,w2,w3],[w122,w31,w0,w1,w2,w3],[w122,w11,w0,w1,w2,w41,w3],[w122,w11,w0,w1,w2,w16],[w122,w11,w0,w1,w2,w49],[w122,w0,w1,w103,w2,w3],[w563,w184,w0,w1,w2,w3],[w130,w34,w0,w1,w2,w3],[w130,w73,w0,w1,w2,w3],[w130,w45,w0,w1,w2,w3],[w130,w101,w0,w1,w2,w3],[w130,w0,w1,w164,w2,w3],[w565,w74,w0,w1,w2,w3],[w116,w37,w0,w1,w2,w3],[w116,w68,w0,w1,w2,w3],[w116,w45,w0,w1,w2,w3],[w116,w117,w0,w1,w2,w3],[w567,w45,w0,w1,w2,w3],[w178,w0,w6,w1,w5,w3],[w178,w0,w1,w44,w2,w3],[w306,w4,w0,w30,w2,w3],[w568,w4,w0,w1,w2,w3],[w392,w4,w0,w58,w1,w2],[w392,w4,w0,w1,w2,w3],[w393,w4,w0,w66,w1,w2],[w393,w4,w0,w1,w2,w3],[w42,w4,w75,w1,w2,w3],[w42,w4,w54,w1,w2,w3],[w42,w4,w0,w6,w2,w3,w16],[w42,w4,w0,w6,w41,w3],[w42,w4,w0,w30,w2,w3],[w42,w4,w0,w28,w2,w16],[w42,w4,w0,w142,w2,w3],[w42,w4,w0,w1,w40,w2],[w42,w4,w0,w1,w2,w23],[w42,w4,w0,w1,w2,w23,w3],[w42,w4,w0,w1,w2,w93,w3],[w42,w4,w0,w1,w2,w48],[w42,w4,w0,w1,w2,w67],[w42,w4,w0,w191,w2,w3],[w42,w4,w0,w21,w2,w3],[w42,w160,w0,w1,w2,w3],[w42,w74,w0,w1,w2,w3],[w42,w7,w1,w2,w5,w3],[w42,w0,w6,w1,w5,w3],[w42,w0,w1,w44,w2,w3],[w42,w0,w1,w2,w165,w5,w3],[w42,w0,w1,w2,w62,w3],[w42,w0,w1,w2,w5,w3,w49],[w307,w4,w212,w0,w1,w2,w3],[w307,w4,w0,w1,w2,w3],[w396,w4,w173,w0,w1,w2,w3],[w396,w4,w0,w1,w2,w3],[w397,w4,w95,w0,w1,w2,w3],[w397,w4,w0,w1,w2,w3],[w38,w57,w4,w0,w1,w2],[w38,w4,w13,w0,w2,w3],[w38,w4,w11,w0,w1,w2,w61],[w38,w4,w11,w0,w1,w2,w16],[w38,w4,w11,w0,w1,w2,w49],[w38,w4,w54,w0,w1,w2,w3],[w38,w4,w0,w66,w1,w2],[w38,w4,w0,w50,w1,w2,w3],[w38,w4,w0,w6,w2,w3],[w38,w4,w0,w1,w2,w5,w3],[w38,w4,w0,w1,w2,w137,w3],[w38,w4,w0,w1,w2,w3],[w38,w4,w0,w1,w2,w61],[w38,w4,w0,w1,w2,w16],[w38,w4,w0,w1,w2,w49],[w38,w11,w0,w1,w2,w5,w3],[w38,w0,w50,w1,w2,w3],[w38,w0,w1,w2,w5,w3],[w570,w4,w0,w1,w2,w3],[w225,w4,w0,w21,w2,w3],[w52,w4,w7,w0,w1,w2,w3],[w52,w4,w7,w1,w2,w3],[w52,w4,w0,w1,w2,w3],[w52,w7,w0,w1,w2,w5,w3],[w52,w7,w1,w2,w5,w3],[w52,w0,w1,w2,w5,w3],[w573,w4,w0,w1,w2,w3],[w256,w4,w71,w0,w1,w2,w3],[w256,w4,w0,w1,w2,w3],[w34,w73,w4,w0,w1,w2,w3],[w34,w57,w4,w0,w1,w2,w3],[w34,w4,w45,w0,w2,w3],[w34,w4,w13,w0,w2,w3],[w34,w4,w75,w0,w1,w2,w3],[w34,w4,w11,w0,w1,w2,w3],[w34,w4,w0,w97,w1,w2],[w34,w4,w0,w97,w1,w2,w3],[w34,w4,w0,w59,w1,w2,w3],[w34,w4,w0,w6,w2,w3],[w34,w4,w0,w28,w2,w3],[w34,w4,w0,w1,w2,w5,w3],[w34,w4,w0,w1,w2,w3],[w34,w4,w0,w1,w2,w3,w243],[w34,w4,w0,w1,w2,w3,w61],[w34,w4,w0,w1,w2,w3,w356],[w34,w4,w0,w1,w2,w3,w16],[w34,w4,w0,w1,w2,w3,w49],[w34,w4,w0,w1,w2,w243],[w34,w0,w59,w1,w2,w3],[w34,w0,w1,w2,w5,w3],[w575,w4,w0,w1,w2,w3],[w203,w4,w0,w1,w2,w3],[w581,w0,w1,w44,w2,w3],[w402,w4,w11,w0,w1,w2,w3],[w402,w4,w0,w1,w2,w3],[w403,w4,w15,w0,w1,w2,w3],[w403,w4,w0,w1,w2,w3],[w43,w4,w70,w1,w2,w3],[w43,w4,w95,w1,w2,w3],[w43,w4,w0,w6,w41,w3],[w43,w4,w0,w30,w2,w3],[w43,w4,w0,w76,w1,w3],[w43,w4,w0,w1,w40,w2],[w43,w4,w0,w1,w21,w2,w3],[w43,w4,w0,w1,w14,w49],[w43,w4,w0,w1,w72,w3],[w43,w4,w0,w1,w2,w23],[w43,w4,w0,w1,w2,w48],[w43,w4,w0,w1,w2,w67],[w43,w4,w0,w1,w285,w3],[w43,w4,w0,w1,w93,w3],[w43,w4,w0,w21,w2,w3],[w43,w160,w0,w1,w2,w3],[w43,w74,w0,w1,w2,w3],[w43,w7,w1,w2,w5,w3],[w43,w0,w6,w1,w5,w3],[w43,w0,w1,w44,w2,w3],[w43,w0,w1,w14,w5,w3],[w43,w0,w1,w2,w62,w3],[w43,w0,w1,w2,w5,w3,w16],[w204,w4,w118,w0,w1,w2,w3],[w204,w4,w0,w1,w2,w3],[w404,w4,w173,w0,w1,w2,w3],[w404,w4,w0,w1,w2,w3],[w405,w4,w54,w0,w1,w2,w3],[w405,w4,w0,w1,w2,w3],[w584,w4,w0,w1,w2,w3],[w31,w57,w4,w0,w1,w2],[w31,w632,w0,w1,w2,w3],[w31,w4,w150,w0,w1,w2,w3],[w31,w4,w15,w0,w1,w3],[w31,w4,w11,w0,w1,w2,w61],[w31,w4,w11,w0,w1,w2,w16],[w31,w4,w95,w0,w1,w2,w3],[w31,w4,w0,w58,w1,w2],[w31,w4,w0,w50,w1,w2,w3],[w31,w4,w0,w6,w1,w3],[w31,w4,w0,w1,w60,w2,w3],[w31,w4,w0,w1,w103,w2,w3],[w31,w4,w0,w1,w2,w5,w3],[w31,w4,w0,w1,w2,w3],[w31,w4,w0,w1,w2,w61],[w31,w4,w0,w1,w2,w16],[w31,w4,w0,w1,w2,w49],[w31,w150,w0,w1,w2,w3],[w31,w0,w50,w1,w2,w3],[w31,w0,w1,w2,w5,w3],[w310,w0,w1,w14,w2,w62,w3],[w310,w0,w1,w2,w62,w3],[w10,w4,w6,w1,w2,w3],[w10,w4,w28,w1,w2,w3],[w10,w4,w1,w14,w2,w3],[w10,w13,w1,w2,w5,w3],[w10,w100,w1,w2,w5,w3],[w10,w15,w1,w2,w5,w3],[w10,w7,w1,w2,w5,w3],[w10,w7,w1,w2,w3],[w10,w11,w1,w2,w5,w3],[w10,w0,w6,w1,w2,w5,w3],[w10,w0,w6,w1,w5,w3],[w10,w0,w28,w1,w2,w5,w3],[w10,w0,w1,w14,w2,w5,w3],[w10,w0,w1,w2,w80,w3],[w10,w0,w1,w2,w3,w167],[w10,w36,w1,w2,w5],[w10,w36,w1,w2,w5,w3],[w10,w6,w1,w2,w5,w3],[w10,w6,w1,w5,w3],[w10,w28,w1,w2,w5,w3],[w10,w1,w60,w2,w3],[w10,w1,w14,w2,w5,w3],[w10,w1,w2,w5,w3],[w10,w1,w2,w5,w159],[w10,w1,w2,w80,w3],[w10,w1,w2,w3,w61],[w10,w1,w2,w3,w167],[w25,w4,w11,w0,w1,w2,w3],[w25,w4,w0,w1,w2,w3],[w25,w11,w0,w1,w2,w5,w3],[w25,w11,w0,w1,w2,w3],[w25,w0,w1,w2,w5,w3],[w25,w0,w1,w2,w3],[w226,w4,w11,w0,w1,w2,w3],[w226,w4,w0,w1,w2,w3],[w587,w1,w2,w5,w3],[w82,w74,w0,w1,w2,w3],[w82,w7,w1,w2,w5,w3],[w82,w0,w6,w1,w5,w3],[w82,w0,w154,w1,w2,w5,w3],[w82,w0,w1,w44,w2,w3],[w82,w0,w1,w2,w5,w41,w3],[w409,w1,w2,w5,w3],[w227,w4,w11,w0,w1,w2],[w410,w4,w11,w0,w1,w2],[w99,w4,w7,w1,w2,w3],[w99,w7,w0,w1,w2,w5,w3],[w99,w7,w1,w2,w5,w3],[w99,w0,w1,w2,w5,w3],[w179,w4,w15,w1,w2,w3],[w179,w4,w1,w2,w3],[w589,w4,w0,w1,w2,w3],[w205,w4,w0,w1,w2,w3],[w73,w63,w4,w0,w1,w2,w3],[w73,w4,w0,w59,w1,w2,w3],[w73,w4,w0,w1,w60,w2,w3],[w73,w4,w0,w1,w164,w2,w3],[w73,w4,w0,w1,w2,w5,w3],[w73,w4,w0,w1,w2,w41,w3],[w73,w0,w59,w1,w2,w3],[w73,w0,w1,w2,w5,w3],[w414,w4,w0,w1,w2,w3],[w314,w4,w0,w1,w2,w3],[w590,w4,w0,w1,w2,w3],[w415,w4,w152,w0,w1,w2,w3],[w415,w4,w0,w1,w2,w3],[w258,w4,w13,w1,w2,w3],[w258,w4,w1,w2,w3],[w598,w4,w0,w1,w2,w3],[w418,w4,w133,w0,w1,w2,w3],[w418,w4,w0,w1,w2,w3],[w37,w427,w0,w1,w2,w3],[w37,w4,w132,w0,w1,w2,w3],[w37,w4,w45,w0,w1,w3],[w37,w4,w70,w0,w1,w2,w3],[w37,w4,w64,w0,w1,w2],[w37,w4,w15,w0,w1,w3],[w37,w4,w0,w79,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 5886 [0x4813df7004db4df0,0xe160668f4df65b67,0x385df006185df260,0x3df413df6713df55,0xda2df6faf6b2f6b0,0x2621b1b6565ea2df,0xf4df65b6b4f606f6,0x14b1102b2611609,0x4b1e626251f65510,0x61160af4df33655,0x5a5df00611600610,0x3df513df6813df55,0xd66262faf661f6c0,0xdf1010136f66565e,0xc001e12212211912,0x16d13df616620e03,0x27272113c66c13df,0x1060e10a33a01102,0x59f0e1420e074100,0xe167a13df913df11,0x4b11ed1001102273,0xa33a00e100ed4b7,0xe0741001002b0e1,0xdf1712b2e1ed144b,0xdf01372b72e17e13,0x4a0110f13df5b023,0xdf49941001011054,0x33a1e02e75b5b123,0x662e0450e1748e0a,0xe01a0e03c7272007,0xa631e04bad50dfa5,0xe0bb55df0e1a6003,0x3623df00a3113110,0x4b4b804b0a8113a8,0x44a33a44b4be43df,0xb466aa2e44b46006,0x7cf6eb04723df444,0xeb66793df6eb6060,0xe44b6d50df6a00a4,0xf97f644aa0e40060,0x3df004144644823d,0xe45df0b0b4840b92,0x4823df44b4840e0b,0x66488b0b4466330b,0x36464723df48460b,0xffc080fcfc4460b3,0x43a30ea46bfc3b5d,0x1101e4600644664,0x13b20b21e031135e,0xb4b0e24b204b0e01,0xb0b2230035503304,0x6255a2b23df6220,0x3b2033063b0e603b,0x4b5522aa55300326,0x560e525a564b5515,0x2525a563b55859b6,0x202b026d552260e5,0x21e53030a26d6d11,0xe17b620b230036,0xf67b0e78650050e1,0x2b118133e17bfe4d,0x2028f27b011882b,0x17b7b22e14df27b1,0x220b0b1e23003a00,0xe2a0e2133df233df,0x744df103b01e1df0,0x23113a331ac3bac,0x24b1e2aa3bac0e20,0x20b2e2a24b4b222b,0xa24b4b22824b223b,0x154b3e23b22000e2,0x56560e525a564b55,0x75df5815df20e55b,0x55095df655675df5,0x833df55b55a75df6,0x62933df657b5255b,0xe5f15df4b5255b52,0x4b033b75df655861,0xc7242000e230f202,0xe150230f1e244223,0x4552599533550050,0x3552264b55445595,0x2250e423d332328c,0x24244243d0e24dd5,0x4500544933901102,0x223d244b220e4112,0x21f4df6b23424424,0xb441e242eb332332,0x50e150442440e24e,0x50e42115933500,0x4454424eb550e4,0x2111e20022184df2,0x4b70e20e92e2720b,0xdf23b16763b1e211,0x11212212001e1913,0xe02272024b010e2,0xe24223c7242000e2,0x2111e20e921e12a1,0x992722111e272211,0x7224b70e29925525,0x44227724123e12e2,0x2121e1220e15225,0xdf242000e272024b,0xd1e244222e4dfdd4,0x3604274433b42f,0xe272028021476,0x1e29a4df720e90e2,0x225225123e171e27,0x2e1221aa4df720e9,0x110122120e925512,0x4d1e74600614d110,0x21174d1a350df144,0x20e9225005123e12,0x2e100e1231ce4df7,0x4df7227722500512,0xf003134e1230e1ee,0xdf3388331001235d,0x130e1311535df635,0x1b2210011250250e,0xe2875df622195df,0xe121121e12122e1,0x5df6228822500510,0x21168638331e1297,0x442288241e150051,0xdf69160036831e12,0x201100110724b243,0xe24420e92430032,0x101121390e170e27,0x299245005124e101,0x997112120e122144,0x99211250110772eb,0x7224429924500522,0x9000e44b2e27224b,0xb4743df477466449,0x1243014666b4b4b6,0x422422724b4b4e23,0x41a2df444b6b3922,0xdfc43df690e44b6b,0xb32743d929164723,0xb1e20e423d332324,0x3224244243d0e244,0x1477246b43110311,0xb1e212200240e041,0x2a2264b22d43df24,0x11022422422942df,0x6b6b4b37a4df0020,0x56047724b3d643df,0x247264bf43df4700,0x2450054491190110,0x424227247220e411,0x1a4df4b449900424,0x444b6b4b6b334b73,0x4994f1df3e74b74b,0x422724b7220e4224,0x4df70e2554499224,0x14472e2726b722aa,0x66443dff43df6238,0x62b2b6443113a11a,0x3df4ddaa0e4116b4,0x71dff43df672dfb4,0x43df0e46b46646b1,0xf00250052281124c,0x12df23321123375d,0x3df22343df943dff,0x24b260e26cf0e2d4,0x112911501106b6b2,0xb722442002440042,0x614d1101103e2e,0xd350df1444d1e746,0x17353df1174d0e14,0x12c5f1384df80110,0xdf30031a1101101a,0x953df0e8c53df653,0xf1c5f1484df584df,0x53df1a53df0e1ac5,0x312001e1001101b,0xe12214420e92430,0x2d25df8011011212,0x53df853df1e53df1,0x35df0031d53df11f,0x8463df753df10012,0x35df435df063df0e,0x11853df0e1d53df3,0x3df1e1263df163df,0x312001e101c5f136,0xdf62288221001300,0x1e1563df23e12475,0x455033001101212,0xb155224420e02440,0x32201100110a243,0xb4a0e24420e32430,0x9120b1223b43b193,0x260e5a2e52205264,0x25225a5e23125301,0x702a5f74df3b2016,0x3dfa24b373df4942,0xdf2fd24b24b262b6,0x2df6e294a4df2f74,0x6524a4df49226202,0x2a4df80110011062,0x211472df2c5fc5f,0xb55223c72500250e,0x261e5a1e5473df54,0x5a264b0e299250e9,0xf830030011022625,0xdf24bfbc5f4b3a4d,0x35501100110282,0x255a0e24420e9243,0x2292df244a4df926,0xdf24b5a4df112496,0x26496226914692a2,0x20b2826226002496,0xe244a4df4e23b27,0x10a110292df0e23b,0xf622882230035531,0xfba2c5f173df175d,0x110625522572df22,0x2230033002032550,0x122df2275df62288,0xf52963df273df2fb,0xb262382df252473d,0x4500544a11201104,0x455a244b220e4112,0xdf20110011042442,0x30032973df0e0b73,0xc0dc73df420e39c4,0x514b101e11e21e9,0x11075df64b1e8650,0x48130e12b2b0e14b,0x190181004b4b8491,0x4b11745005400491,0xe74b874b8774b844,0x5f4b2b63b30108c1,0x201100121004bc,0xb444b0e94b430035,0x1152b4b4b2b224b2,0x55001e511964df55,0x991e526c0e588500,0xe522006eb550055,0xe05005505111e010,0x23e02b0202000e50,0xf1e044223c72402e,0xe152021e0200483d,0x5541150e1504f550,0x65a1e504f250df44,0x5bb510fbb50e1552,0xbbb5544557754211,0xdf11601265dc1e5b,0x52247874df113c64,0xe050e00e59550e05,0xb0e505202553b550,0x590e5955256c50b0,0x50f55740df740df5,0xe02b02055225a556,0x4221e4df62402e23,0x21e0200683df1e04,0x92202e23e0802020,0x21e0f94df50f20e,0x50c50b0b50e1552e,0xa4df655991e5211,0x20652553b1e50c0c,0x20020e9200e22e0,0x466406111e01060e,0xe022060df60a004,0x6974df1163e0106,0x60e061e04460e764,0xb0b50e15500264d,0xdf655991e5211500,0x2502b05002b2bbe4,0x754df2b50e15565,0x4df655771e521150,0x52502b05002b2bde,0xd0303715df113006,0x25df035df3388338,0x30e0283df030e03f,0x1e50e1550e0383df,0x345df5815df250e1,0xb65df655295df655,0xb5005b283df55b55,0x1552115002600657,0x5861e5e15df4b50e,0x2b052b2bc65df65,0xf545df0e5855252e,0x83df59b1e565645d,0x1153e0eb50e259b3,0x4245df2b50e11e52,0x2b2b02b054455865,0x113e65df8845df00,0x5c900b10526f65df,0xe150a5623df783df,0x5455311310010050,0x316525a0e5445599,0x50e150aa5639310,0x5005455211510010,0x6c00b86525a0e544,0x50050e150aa53d99,0x5954552115995005,0xf55740df740df445,0x9011055225a55650,0x2112450054114900,0x5e2dd50f223ddd44,0xe44b699006604006,0xe6464193df44eb0,0x250b0051eb58c6eb,0x6eb5533500535525,0xeb1560e50e25eb5,0x548beb740df68ceb,0xbeba2e5305430045,0x393822455425a563,0xdf90b85f1df4eb8c,0xf64823df693df984,0x5a4eb95500b8bf1d,0x33533552f4dfeb53,0xe54eb44252545eb,0x311325445442eb,0xe15ebbaf548c431,0x83df2e511540e145,0x54255a556e83df2f,0x1150122093df6245,0x8c8d1df5f83df34b,0x48f105a64df1fc14,0x9b011029d1df5464,0x48bebd83df68ceb3,0x211590050050e150,0xa54eb550e40050e4,0x990eb8c044544225,0xbeb33eb8b3444b4b,0xe83df3b3b44eb8ce,0xc8b8b8c3a2df8c8c,0xf50f0e2442299228,0xf223b28c8c22f94d,0xe550f0e24422093d,0x53b568b552e42590,0x15852b50eb5440e2,0xdf2f4df65561e521,0xdf568c55883dfc83,0x3a33a60e50e25e21,0x4615df1163361016,0xcaf664ebaa2e460e,0x693df0bf648c57f6,0xe52115800544644,0x350053145df045df,0x5a83df593df37f53,0xcc468b60e5eb50e2,0xe12b3451df9b4840,0x49b00e8419b50053,0xe1880e19b2b2b114,0x5b15b35b3013130,0xe02b12e011000e5b,0x89a3df010e010011,0x1b01b111e0a03df8,0xe10ec8ec3ec3ec1,0x18180e1cd1e10cd0,0x81e1d72df009a3df,0x89b89b39b308bb81,0x3df002b84e0180e0,0x2e084c81fc1df19a,0xba3df10e3131e108,0xa3df0e0113a3df00,0xdf88da3df6a3df14,0x131120f1131e18a3,0xf00ba3df10e3130e,0xf15a3df0e0113a3d,0x7a3df88fa3df6a3d,0xdf3e11b3df0b3df1,0x30e030068f113482,0x3963df11ba3df330,0x1a3df883b3df3030,0x300582df004b3df,0x83388331e01e1c4f,0x11e81e01e1e25df,0x1131e08083001001,0x1e1ca3df4e31e033,0x85b3df31e03853df,0xb3df7b3df0a3df1e,0xf1819b3df11bf008,0x338838383080ab3d,0xb3df343df11da3df,0x3df0e088a83df003,0xfcb3df33f93df8b9,0x8b8336b8682df82b,0x3ea5df388db3df88,0x3df6b85df5005215,0x4b3df3b42df3ba,0x5df52e07b7b3df5b,0xd05df15b2e155b88,0xb1b395df1b5b615b,0xdf5baa3dfc55df65,0x8b3df15b1e15ba42,0x5b1b1bcb3df010,0x110fb3df011fa2df,0x3df68231c378f11b,0xf09b3df3722df3da,0x80553fb5df31092d,0x9b03551df33b3df6,0x6d00110e0ebab3df,0x3df06d1e01e16d80,0xfb3df011e81e0bb,0xdf69d861e081e010,0xf89d1e01e109dd55,0xeb3df09d2e8db3d,0x833081e01011011e,0xb6bea3dfe25df7e3,0xf8b8b2b3dfd33df6,0x88c3df86b3df983d,0xf2c3dfc93dfd93df,0x86b6ba5f8b6b3c3d,0x1e3782df6b87c3df,0x11fa3df338833838,0x83df003b3dfe33df,0x93df8e93df0e088a,0x82df8a3f4c3df33f,0xc3df336b885c3df8,0xf888c3df0e88b886,0x1ba3df31d3df3888,0xdf4b3df005b0b3df,0x2c3dfec3df07b3,0x3df2b2df00b2df01,0x1e013e0c03df88bc,0x1b0dc3df001b11,0xa3df5bcc3df5b33f,0x18b3df11b3df2e1a,0x4c3df1bfc3df1b5b,0xf11b2df10e03c3df,0x101b03df1b1bac3d,0x111b3e1000d3df0,0x3df32d3df3042f11,0x185c3df819b3dffa,0xe011e72df00bc3df,0xd185e1192df192f0,0x337e180e1bb81c,0xe04e1002b10e04e3,0x3d3df30808182e11,0x80ab3df09b3b3df3,0xd1df1bc3df6c3df,0x4c8982df00dc3df1,0x1e083e0e9f045f08,0x103e3032e01e108,0x3387e3088e02e16e,0xfcbcbfc3dfec3df8,0xe8a82df2e8add81d,0x3df2e01e19e80e31,0xdf0107c3df2e801c,0x88e01e1013e00d3,0x132e14e30031e1,0xe0100108802b8ae1,0x8c3df2e81e01e12,0xe03e11e01009c3df,0x864939064087e012,0x1800eb86fd3df6eb,0x2112900809806161,0xb8eb44eb00844004,0x8866eb868eb8eb8e,0xf8d3df88688de3df,0x8383808b86b8e81d,0x3dfb93dfcd3df686,0xdf33b93df806861e,0xdf69e3df688661e3,0xf81df1e6eb3e6443,0x280080880e60e3df,0x3df0083665005211,0x8ed3df8dd3df334e,0x5e3df88f93df8eb8,0x82df887e3df191df,0x3df8868b88eb6b8b,0xff93dfeb0e86880f,0xdf8e3dfc33df2e3d,0xb0ae3df6ad3df012,0xe3df680f3df8660e,0x6eb222dfeb9d3df3,0xdf661e866031dfeb,0x1df091dfbe3df6e3,0x92df68ee3df86629,0x490d7f66fe3df663,0x90110923df1f3df,0x4200244004411490,0x37e01e15e26b7224,0x1168e01e15e0103e,0x3887650052112778,0x3705df113832e763,0x833838003525df00,0x651b6333bf2f3df8,0x6805df260e16256,0x5b2f3df1e6f35df0,0x61b1b7b6fb665b66,0x86491df362121136,0x8116905df260e162,0x62000e3681e65005,0x5e0103e37e01e1fb,0x3b443349888e01e1,0x5f3df446f3df488b,0x686644f3df4794dd,0x47f3df4844773349,0xf880110464794664,0xb8aa30033b11653d,0x9f3df8a8a850df83,0xdf86033088af3df8,0x753df0e8cf3df0a3,0x3525df003ef4df11,0xf80a3df8bf3df800,0x91dfdf3df0e8bf3d,0x3df8850df8ef3df8,0x211200633600e8ff,0x6866886630033003,0xe080e68686991df6,0x325253e02b52e031,0x204df21e05065650,0xf304df61e02112df,0x62404df200fe06d1,0x20e9241e051129e0,0x511203300116e044,0x4df43b0e03b44004,0x1143b1663b3bfb60,0x1106804df3b9c2,0x4b13b43b850df011,0x422114213b44b114,0x49c3b0d300401102,0x33024ce0df20043b,0xb55300321123110a,0x3b0e6aa63b850df3,0x3003211203305522,0xdf904df60d553003,0xd6224bf6e5f61a3,0x100161003b52f655,0xe03b43003211201,0xb3b662b2b3b2b43b,0x1102b2b3ba04df3,0x93b4300351120110,0x3bde0dfb04df420e,0x1125e0226262663b,0xb63e0450e3641e02,0xa74df73103100223,0x10010050e150aa52,0xe544559954553003,0x11335e13116525a0,0xf25e1217272e2133,0x5e11e722b0df014d,0x50e1507272ae13,0x50e1545540041331,0x5470ac120e527b44,0x11310010050e150a,0x5a0e54450e354553,0x61e530037b00517b,0xe527b654df6550b,0x54df807b1565257b,0xa2e501e57b414df8,0x664df75107b16525,0x53f4df854df0e5a5,0xf5dc5965654dfdc5,0x565261e52525664d,0x553000e525131df,0x36520e5a57ba2e53,0x4b5e64df83100311]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_4:=[[w37,w4,w0,w6,w1,w3],[w37,w4,w0,w1,w60,w2,w3],[w37,w4,w0,w1,w14,w3],[w37,w4,w0,w1,w2,w5,w3],[w37,w4,w0,w1,w2,w3],[w37,w4,w0,w1,w2,w3,w61],[w37,w4,w0,w1,w2,w3,w166],[w37,w4,w0,w1,w2,w3,w16],[w37,w4,w0,w1,w2,w509],[w37,w132,w0,w1,w2,w3],[w37,w0,w79,w1,w2,w3],[w37,w0,w1,w2,w5,w3],[w419,w4,w0,w1,w2,w3],[w603,w4,w106,w0,w1,w2,w3],[w604,w4,w0,w1,w2,w3],[w32,w4,w13,w0,w1,w2,w3],[w32,w4,w0,w1,w2,w3],[w32,w13,w0,w1,w2,w5,w3],[w32,w13,w0,w1,w2,w3],[w32,w0,w1,w2,w5,w3],[w32,w0,w1,w2,w3],[w611,w4,w0,w1,w2,w3],[w612,w4,w0,w1,w2,w3],[w68,w63,w4,w0,w1,w2,w3],[w68,w4,w0,w79,w1,w2,w3],[w68,w4,w0,w1,w2,w5,w3],[w68,w4,w0,w1,w2,w104,w3],[w68,w13,w0,w1,w2,w5,w3],[w68,w0,w79,w1,w2,w3],[w68,w0,w1,w2,w5,w3],[w421,w4,w0,w1,w2,w3],[w614,w4,w0,w1,w2,w3],[w615,w4,w0,w1,w2,w3],[w148,w4,w0,w51,w1,w2,w3],[w63,w4,w11,w0,w6,w2,w3],[w63,w0,w6,w5,w3],[w57,w4,w13,w0,w1,w14,w2],[w57,w4,w95,w0,w1,w2],[w57,w4,w54,w0,w1,w2],[w57,w4,w0,w142,w1,w2],[w57,w4,w0,w163,w1,w2],[w57,w4,w0,w1,w72,w2],[w57,w4,w0,w1,w86,w2],[w57,w11,w0,w1,w2,w5],[w423,w4,w11,w0,w1,w2],[w424,w4,w11,w0,w1,w2],[w628,w4,w0,w1,w2,w3],[w629,w4,w0,w1,w2,w3],[w426,w140,w4,w0,w1,w2,w3],[w426,w4,w0,w1,w2,w3],[w630,w4,w0,w1,w2,w3],[w260,w4,w15,w1,w2,w3],[w260,w4,w0,w6,w1,w2,w3],[w260,w0,w1,w2,w5,w3],[w429,w4,w0,w28,w1,w2,w3],[w633,w4,w0,w1,w2,w3],[w635,w4,w0,w1,w2,w3],[w207,w4,w0,w1,w2,w3],[w207,w74,w0,w1,w2,w3],[w636,w4,w0,w1,w2,w3],[w140,w4,w13,w1,w2,w3],[w140,w4,w15,w1,w2,w3],[w140,w4,w11,w1,w2,w3],[w140,w4,w0,w6,w1,w2,w3],[w140,w4,w0,w28,w1,w2,w3],[w140,w4,w0,w1,w14,w2,w3],[w140,w0,w1,w2,w5,w3],[w637,w4,w0,w1,w2,w3],[w430,w4,w0,w6,w1,w2,w3],[w430,w4,w0,w1,w2,w3],[w431,w4,w0,w6,w2,w3],[w261,w70,w0,w1,w2,w3],[w261,w0,w1,w40,w2],[w261,w0,w1,w2,w67],[w149,w4,w11,w0,w1,w2,w3],[w4,w435,w13,w0,w1,w2,w3],[w4,w436,w11,w0,w1,w2],[w4,w182,w15,w0,w1,w3],[w4,w182,w0,w6,w1,w3],[w4,w182,w0,w1,w14,w3],[w4,w439,w13,w0,w1,w2,w3],[w4,w440,w11,w0,w1,w2],[w4,w45,w0,w59,w1,w2,w3],[w4,w45,w0,w1,w2,w5,w3],[w4,w45,w0,w1,w2,w3],[w4,w45,w0,w1,w104,w3],[w4,w45,w0,w164,w2,w3],[w4,w45,w1,w39,w2,w3],[w4,w208,w0,w30,w2,w3],[w4,w208,w0,w1,w2,w3],[w4,w658,w0,w1,w2,w3],[w4,w151,w0,w6,w1,w2,w3],[w4,w151,w0,w1,w2,w3],[w4,w659,w0,w1,w2,w3],[w4,w660,w0,w1,w2,w3],[w4,w661,w0,w1,w2,w3],[w4,w172,w7,w1,w2,w3],[w4,w172,w0,w1,w2,w3],[w4,w117,w0,w1,w2,w5,w3],[w4,w117,w0,w1,w2,w61],[w4,w117,w0,w1,w2,w166],[w4,w117,w0,w1,w2,w16],[w4,w117,w0,w1,w2,w49],[w4,w664,w0,w1,w2,w3],[w4,w665,w0,w1,w2,w3],[w4,w666,w0,w1,w2,w3],[w4,w13,w64,w0,w1,w2],[w4,w13,w64,w0,w1,w2,w3],[w4,w13,w124,w0,w1,w2,w3],[w4,w13,w75,w1,w2,w3],[w4,w13,w7,w1,w2,w3],[w4,w13,w54,w1,w2,w3],[w4,w13,w0,w465,w1,w2,w3],[w4,w13,w0,w738,w1,w2,w3],[w4,w13,w0,w6,w2,w3,w16],[w4,w13,w0,w30,w2,w3],[w4,w13,w0,w77,w2,w3],[w4,w13,w0,w163,w2,w3],[w4,w13,w0,w1,w40,w2],[w4,w13,w0,w1,w14,w2,w61],[w4,w13,w0,w1,w346,w3],[w4,w13,w0,w1,w2,w195,w3],[w4,w13,w0,w1,w2,w136,w3],[w4,w13,w0,w1,w2,w23],[w4,w13,w0,w1,w2,w23,w3],[w4,w13,w0,w1,w2,w93,w3],[w4,w13,w0,w1,w2,w350],[w4,w13,w0,w1,w2,w175,w3],[w4,w13,w0,w1,w2,w165,w3],[w4,w13,w0,w1,w2,w137,w3],[w4,w13,w0,w1,w2,w826],[w4,w13,w0,w1,w2,w48],[w4,w13,w0,w1,w2,w67],[w4,w13,w0,w1,w2,w509],[w4,w13,w0,w1,w801,w3],[w4,w13,w0,w143,w2,w3],[w4,w13,w0,w174,w2,w3],[w4,w13,w0,w21,w2,w3],[w4,w13,w0,w164,w2,w3],[w4,w13,w0,w103,w2,w3],[w4,w443,w0,w1,w2,w3],[w4,w667,w0,w1,w2,w3],[w4,w668,w0,w1,w2,w3],[w4,w133,w0,w6,w1,w2,w3],[w4,w133,w0,w76,w1,w2,w3],[w4,w133,w0,w1,w2,w93,w3],[w4,w133,w0,w1,w2,w351,w3],[w4,w133,w0,w1,w2,w3],[w4,w161,w0,w6,w2,w3],[w4,w670,w0,w1,w2,w3],[w4,w320,w0,w1,w2,w3],[w4,w209,w0,w1,w2,w3],[w4,w109,w0,w1,w2,w3],[w4,w109,w0,w21,w2,w3],[w4,w70,w15,w1,w2,w3],[w4,w70,w0,w6,w1,w2,w3],[w4,w70,w0,w1,w40,w2],[w4,w70,w0,w1,w14,w2,w3],[w4,w70,w0,w1,w2,w3],[w4,w70,w0,w1,w2,w67],[w4,w446,w0,w1,w2,w3],[w4,w263,w11,w0,w1,w2,w3],[w4,w263,w0,w1,w2,w3],[w4,w106,w0,w6,w2,w3],[w4,w106,w0,w1,w2,w3,w834],[w4,w106,w0,w1,w2,w3,w16],[w4,w106,w0,w1,w2,w3,w49],[w4,w64,w0,w1,w2],[w4,w124,w0,w1,w2,w3],[w4,w678,w0,w1,w2,w3],[w4,w679,w0,w1,w2,w3],[w4,w680,w0,w1,w2,w3],[w4,w455,w0,w1,w2,w3],[w4,w682,w0,w1,w2,w3],[w4,w152,w15,w1,w2,w3],[w4,w152,w0,w1,w14,w2,w3],[w4,w683,w0,w1,w2,w3],[w4,w684,w0,w1,w2,w3],[w4,w101,w0,w59,w1,w2,w3],[w4,w101,w0,w1,w60,w2,w3],[w4,w101,w0,w1,w2,w5,w3],[w4,w101,w0,w1,w2,w61],[w4,w101,w0,w1,w2,w356],[w4,w101,w0,w1,w2,w16],[w4,w101,w0,w1,w2,w49],[w4,w688,w0,w1,w2,w3],[w4,w689,w0,w1,w2,w3],[w4,w690,w0,w1,w2,w3],[w4,w15,w95,w1,w2,w3],[w4,w15,w173,w1,w2,w3],[w4,w15,w0,w97,w1,w2],[w4,w15,w0,w6,w1,w5,w3],[w4,w15,w0,w30,w2,w3],[w4,w15,w0,w28,w1,w2,w61],[w4,w15,w0,w482,w2,w3],[w4,w15,w0,w1,w143,w2,w3],[w4,w15,w0,w1,w174,w2,w3],[w4,w15,w0,w1,w40,w2],[w4,w15,w0,w1,w21,w2,w3],[w4,w15,w0,w1,w92,w3],[w4,w15,w0,w1,w233,w2],[w4,w15,w0,w1,w192,w2,w3],[w4,w15,w0,w1,w103,w2,w3],[w4,w15,w0,w1,w86,w3],[w4,w15,w0,w1,w496,w3],[w4,w15,w0,w1,w96,w3],[w4,w15,w0,w1,w2,w23],[w4,w15,w0,w1,w2,w48],[w4,w15,w0,w1,w2,w828],[w4,w15,w0,w1,w2,w67],[w4,w15,w0,w1,w2,w243],[w4,w15,w0,w1,w195,w3],[w4,w15,w0,w1,w136,w3],[w4,w15,w0,w1,w157,w3],[w4,w15,w0,w1,w104,w3],[w4,w15,w0,w1,w137,w3],[w4,w15,w0,w772,w2,w3],[w4,w15,w0,w21,w2,w3],[w4,w15,w1,w2,w26,w3,w16],[w4,w691,w0,w1,w2,w3],[w4,w692,w0,w1,w2,w3],[w4,w693,w0,w1,w2,w3],[w4,w71,w0,w6,w1,w2,w3],[w4,w71,w0,w30,w1,w2,w3],[w4,w71,w0,w30,w2,w3],[w4,w71,w0,w1,w21,w2,w3],[w4,w71,w0,w1,w799,w2,w3],[w4,w71,w0,w1,w2,w3],[w4,w71,w0,w21,w2,w3],[w4,w694,w0,w1,w2,w3],[w4,w695,w0,w1,w2,w3],[w4,w110,w0,w1,w14,w2,w3],[w4,w110,w0,w1,w2,w3],[w4,w696,w0,w1,w2,w3],[w4,w75,w0,w6,w1,w2,w3],[w4,w75,w0,w28,w1,w2,w3],[w4,w75,w0,w1,w14,w2,w3],[w4,w75,w0,w1,w2,w23],[w4,w75,w0,w1,w2,w23,w3],[w4,w75,w0,w1,w2,w3],[w4,w75,w0,w1,w2,w48],[w4,w697,w0,w1,w2,w3],[w4,w698,w0,w1,w2,w3],[w4,w700,w0,w1,w2,w3],[w4,w134,w7,w1,w2,w3],[w4,w210,w0,w1,w14,w2,w3],[w4,w210,w0,w1,w2,w3],[w4,w7,w11,w1,w2,w3],[w4,w7,w0,w6,w1,w2,w3],[w4,w7,w0,w28,w1,w2,w3],[w4,w7,w0,w1,w14,w2,w3],[w4,w7,w6,w1,w2,w3],[w4,w7,w28,w1,w2,w3],[w4,w7,w1,w14,w2,w3],[w4,w266,w0,w1,w2,w3],[w4,w266,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_4 : LevelN true s13_T 6 s13_d_6_4 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 5016 [0x2e51055100550e15,0x12665255a5524b,0x54b54bf64df73003,0x6814df1e590e591e,0xf84b0110650e25a5,0x1507b614df7b074d,0x455300310010050e,0x16525a0e54455995,0x814df274df115490,0x4174df90b86f1df5,0x10b1af1df5238f50,0x1df526874df10549,0x56c50b0b558855cf,0x53b0e5460e525257,0x2115152b107b5652,0x4df3f4df655861e5,0x5231df0e52a3df51,0xe32101231331652,0xfa15df22881e2311,0xdf24b22a227b915d,0x310013e1df0e2d61,0x105df005df0e5300,0x1df5b15df6558655,0xb5253a3dfd14df33,0x570050050e150657,0xdf550e40050e4200,0x4944544225a54024,0x53113100101102,0x1e27c0e6420e3645,0x17b12b54df711013,0x1011022e1007b1,0x9b24df4500510011,0xe17b17b44a24df0e,0x102e17b17b17b122,0xf1121305df505df1,0x3df10114a3dfe24d,0xe1d24dff24df334a,0xb924df2d34df4e20,0x110010110e2117,0xe8a34df61250051,0x4df11e05df6234df,0x3df17b11534df143,0x3f1934df17b3e16a,0x34df6a3df7b1e14,0xf207b0834df22112,0x2ff34dfc34df624d,0x21e12134df334dfa,0x7b634df2431df7b2,0x1df21734df27b24f,0xdf2e34df212121d9,0x51001100101104e1,0x1e1214420e924500,0x5005400413310110,0xb170e67b7460e174,0x110311323b7c3140,0x3bac3b0040110743,0xc844df200420747c,0x2924df844df8242a,0x2b23113311313312,0x844dfaa3b3b0e22b,0x13311e24b4be61df,0xff4df00650053113,0x34f68a3df644df22,0x6f622ac622e91df6,0x50055e100e1003b4,0x17ac13b144b0e074,0x1107944df1173b0e,0x1420e37450055e10,0x110221173b11ac0e,0x9745005300310010,0x317270e270e64259,0xb013c31ea4df0141,0x1011e032c4e1201,0x2df5b20e11b1e10e,0xdf11e1b1100112f4,0xb01011b21b213b2,0x7880099604b40834,0xb4b990b0e80080b7,0xb771e8996677444,0x4b6644990b0e8008,0x707099360dfdd4b,0x774b0b80080b80e7,0x737373997644994b,0xb440b8870080b81e,0xb6677994b7769974,0x680e6060660b1e60,0xb6446ccfa41df60b,0x60b6636363771e94,0x69b6446686860606,0xb60e30303099774b,0x6968966155df0e66,0x9336b63882e66b63,0xb880b44833880b9,0x8c4b4b990b87780b,0xe644773366996b0e,0xe01e11e0666b6991,0x1e10110120049943,0x221420e324500512,0x50e1502a5313101,0x5459455011010010,0x510010050e150a0e,0xa0e5050e35055211,0x613a1a00a10e0100,0x1315afc4df5440e3,0x360330100150054e,0x110407013113611,0x2b0e1044050053e1,0x10a50050e1504455,0xa1e105545945501,0x1149945005011011,0xe17b8a2ba112b11a,0xb11677650050e100,0x11882b2b112b117,0x450050110110a1e1,0x112ba2b11a11400,0xb0e21331131132e1,0x1321200a10e01003,0x9a191913b2332232,0x8331e20e3813a1a9,0x32131003fb08c86b,0x14a3e4df43224370,0x15005011011323,0x3113811321168861,0x11e450053e101101,0xb10a304422112b0e,0x501101101105515,0xa55112b0e1499450,0x1121100110e00e16,0x3e1010440e121e12,0x11e750051000e17b,0xe72e110f00fe1551,0x752e171e15bbbb51,0x50c0c56e10bbe157,0x49101075755e11e7,0x81e4242120800101,0x484997733448b88b,0x131001551558b46b,0x50e1652500533513,0x5100110e00e150e1,0x5155216500052df5,0xdf0e595151516815,0x34800b1000e25751,0x44ac877ac81e4243,0x8c44b4748b89933,0xb1010a7b650df101,0xe5105015105ba7b4,0xe2a2e245945525a0,0xa550e2a3b2254df1,0x214df25a0e5e60df,0xdf54b24b2e5a60e5,0x5114df5b520e57f4,0x2b24b0260e5260e,0xe01e2b32df1e202,0xe230f4274714df22,0x522a0e2102012100,0x15102a4994520e02,0x5250e155a0e51050,0x12df9f4df5a45945,0xaa54df39758f4dfa,0x44ee0dfaf4df1010,0x15103e450052112,0x25a50e31e524b105,0x31e24b1010459455,0xe23b4114500544a3,0x330e510501510440,0x4453b4000e42115a,0x650df1a110a00e10,0xba8a614df00a1a11,0x12110200e10a0e13,0x101149945005121,0xca044df00466b4b1,0x4b6b4b3b0404047e,0x1e74024df47470e4,0xf72e2724b71e208f,0xe2744224427a44d,0xb44df742424744b7,0x7467224422440e27,0x4422c44df745424,0x22724b7221020121,0x4e27420e0244004,0x512112110200e1,0x2102012101140045,0xdf2459450052270e,0x33df2dc915df2e64,0x2df242d64df40e21,0xdc2c54df52252232,0x8f4233dfa15df0e2,0x5df2142174df4093,0x231224d0333dfc1,0xe00e210e01220202,0x1311030110211a20,0x4df00a13110e0113,0x20b22a0e13ba8a61,0x92e2190914b7220b,0x32211fc12e211729,0x100f130b4b130b13,0x4b05c2267b4df5c1,0x30e03271e20202b2,0x274714df220e00e2,0x1a2e22b24b32234,0x8322123b20e0230e,0x239091724b71e282,0x2e11e2322120e90e,0x54274121121110f2,0x4b43082120e1522,0xb8282944df9814df,0x2522724b70e20b20,0x27444df720e92252,0x2914df0605df084e,0xa14df0101f14df00,0x20202b24b0213005,0xb14df220e01e271e,0x2b0e2fd42ed4df4,0x601014274425c460,0x202b24b02246005,0x14df220e01e2a1e2,0x231010e2a423b4c,0x2b48428410138460,0x20828060020a310,0x2779922000e271e2,0xe271e202082800e,0xb22e12e277992200,0x7992522512112110,0x1e20b20b828220e1,0x71e2779925225227,0xe271e20208280,0xc11a0e10e2779922,0x13199a6e4df1a11a,0x177001a117b11a0e,0x9f110033df00e103,0x44260061553df116,0x2117d54df3147727,0x17255121120e1212,0x6a1a11fc1a12230e,0xe10f0df110103144,0x1011499450051000,0x53e1ac1a110a01,0x110200e101143345,0xe149945005124e12,0xc1a7c3a7c51ac120,0xa7c5cb4df307c51a,0x50a446a746005601,0xe450053e1ac11010,0x2905df24b1144111,0x40e0422805df24b2,0x442232323212002,0x1131331221020121,0x1071e27400440043,0x1000e17b1a110a01,0xdf10101149945005,0xf71f0dfc05dfaf54,0x44004200255454d,0x105e1df0e7557740,0xe01e179f110a00e,0x10a0e1499450051a,0x1189f110f23df00e,0xe744e54df600614d,0xf117164df4d0e141,0xe01551551007364d,0x7b10e50e15500a10,0x199f2e1a7b530051,0x77115bbbb547743e,0xc45f0df7b0e17155,0xe17b1e101054a6,0xe155114994500510,0x99753b0c53e1e6f2,0xdf1e10107755117,0x55111e450053e17f,0x91048f44b615df44,0xb4b2210102a64df4,0xe02440045570024,0x5111e2552b60df42,0x30e0355815df54b5,0x4925535353275002,0xdc1e462600294694,0x74df52dcf64df21e,0xe458f0dfdcb15df0,0x1dfdc52322dfdc2b,0xd15df10105225553,0xe0674df31001f6f,0x2944d64df500534d,0xe2e1f374df4d4d49,0x941e01e17e011001,0xb110a00e10e01149,0x1011499450053e10,0x552005a0e5105015,0x11a0e1a00e104594,0x499450051000e14b,0x1a0e1a00e102ba11,0x450051000e14b1,0x2b13a130a02ba114,0x123311a00a10e013,0x1049504a4e4df43,0x11e450053e12b1e1,0xe12b1e1010446a1,0x551149945005100,0x3ba0b63b750df101,0xb101043b4b114014,0x404043b9baeb68c9,0xb43b0e49b8c3b3b0,0x3b4a2df3b3b4eb44,0x60e525a563b1e58b,0x3b221e4225ac04df,0x4df3b424243b48c,0xb463b5544224422d,0x253be04df6454243,0x5b5fa10501510442,0xe154554114a563b5,0x151055220e5a450,0x4552115a0e5105,0x115a0e5105015104,0xb55000e584594552,0xa5591e520509063,0x2b30a013a1552250,0xa00a993311010103,0xf24b175df22a4df2,0xdf0e258f58f2b23d,0xe2fd3e24264631,0xb5b34b1122b00101,0x27402e27e02b2007,0x174f40df0b120e04,0xb85854cfa04df14b,0xa563b55b5fa50b50,0x4df655991e52525,0x3df10b155220e5a7,0x3df101573df115c6,0xf5bb1515053115d6,0xf0df5dc55bbbb110,0xe63df250e155bb5a,0x125260e5dc554574,0x15f63df116bf0df0,0x1515022624d73df1,0x1050e15a0e55ba15,0x5dc1515355057310,0xa0e5f60dfa1c23df,0x4574073df250e155,0x83df1150b10e5a55,0xdf1151afc1005740,0x63b559ba55858773,0x50559953505052a5,0x550015151552235,0x5135535930e13110,0x3113b0e5b5f3b151,0x2b20035535930e1,0x20e0426402e27e,0xe03b99202e27e082,0x10b50b1515020020,0x90e52115a0e5b5fa,0xb10b50b1511e5a65,0x90e521153b0e50c3,0xb20b82820e53b65,0x994e23b0e2b5f3b2,0xe08a03b263e23b3b,0x11e01a030990a773,0xe021e012030770a1,0x30e0804df200e22,0xe0223b200e24e020,0x440ab63dfa2e0a30,0xb5fa10b50b151530,0x5a6590e52115a0e5,0x1600f4f7e016000e,0x4772744206e73df1,0xdf002606c2f660e0,0x941e021157e06404,0x1123e0a2e0a1e049,0x7e0121e043341e02,0xe04994022e02112,0xa9c3775425df02b2,0xf27e0a9c27723172,0x74df1e41e0278b4d,0x1954df4400a32dfb,0x9ca749c112863df1,0x21127e021a4f2f44,0x4df7e044001e41e0,0xf1e41e0b73df1195,0x153df064df47401,0x10e0f2f4401f0e40,0x114033022b5f3b10,0x63e23b411430034,0x1e021153e0a2e0a0,0x511df625df004994,0x101cfad74df4174,0x3bdf0df725df4ba1,0x45005411422554df,0x2df3bae74df22411,0x157e01a001cf3b49,0xba0e045940a2e021,0x4afb53115825df02,0xe0afb477402b2477,0x47cd4df41e027727,0x497455f284df0022,0xe021157e0afb4774,0xe027729e02249941,0x3b3b00223b993b1,0x221e41e021129e,0x1e031137e0120044,0x21127e01a1e04994,0xa01a10e045941e0,0x110ea88750df8aa1,0xa8ad83df00a663df,0x49b148b86b8aa8,0xe1a00e10a9b40504,0x450053e12b11a0,0x30a103aa82ba114,0xa99a09a090a0e381,0xd83df00a643df11a,0xa35101018b86b833,0xf40df15b3a3a0213,0x1053a3a49214774,0x9b03a3a4904a349b,0x3a3a0015e0110e01,0x4df01005b0a53df1,0x1b110e0d03df8868,0x1010f40df10784df,0xfa884dfa11f40df1,0x9f3df8b53df1653d,0xe1f72df00684df18,0xf5e0180e08bb8181,0xdf89b03a3a00950d,0x4df1ebf1684dfaf3,0xe1ae082e084c8078,0x1e41e01e11e41e01,0xe01e41e01e100fe0,0x1e01e11]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_5:=[[w4,w267,w0,w1,w2,w3],[w4,w267,w1,w2,w3],[w4,w702,w0,w1,w2,w3],[w4,w703,w0,w1,w2,w3],[w4,w184,w0,w1,w2,w3],[w4,w704,w0,w1,w2,w3],[w4,w705,w0,w1,w2,w3],[w4,w211,w0,w1,w2,w3],[w4,w211,w1,w2,w3],[w4,w11,w0,w111,w1,w2,w3],[w4,w11,w0,w273,w1,w2,w3],[w4,w11,w0,w332,w1,w2,w3],[w4,w11,w0,w6,w1,w2,w61],[w4,w11,w0,w6,w1,w2,w16],[w4,w11,w0,w6,w1,w5,w3],[w4,w11,w0,w6,w60,w2,w3],[w4,w11,w0,w6,w2,w16],[w4,w11,w0,w77,w1,w2,w3],[w4,w11,w0,w154,w1,w2,w3],[w4,w11,w0,w1,w21,w2],[w4,w11,w0,w1,w192,w2],[w4,w11,w0,w1,w2,w136,w3],[w4,w11,w0,w1,w2,w93],[w4,w11,w0,w1,w2,w348,w3],[w4,w11,w0,w1,w2,w157,w3],[w4,w11,w0,w1,w2,w175],[w4,w11,w0,w1,w2,w104,w3],[w4,w11,w0,w1,w2,w137,w16],[w4,w11,w0,w21,w2],[w4,w95,w0,w6,w1,w2,w3],[w4,w54,w0,w6,w1,w2,w3],[w4,w54,w0,w1,w2,w818,w3],[w4,w54,w1,w2,w26,w3],[w4,w186,w0,w6,w1,w2,w3],[w4,w186,w6,w1,w2,w3],[w4,w173,w0,w6,w1,w2,w3],[w4,w118,w0,w6,w1,w2,w3],[w4,w118,w0,w1,w2,w819,w3],[w4,w0,w706,w1,w2,w41],[w4,w0,w712,w1,w2,w3],[w4,w0,w111,w1,w2,w3],[w4,w0,w102,w1,w2,w23],[w4,w0,w102,w1,w2,w23,w3],[w4,w0,w102,w1,w2,w3,w48],[w4,w0,w102,w1,w2,w48],[w4,w0,w58,w6,w1,w2],[w4,w0,w58,w1,w494,w2],[w4,w0,w58,w1,w2,w41],[w4,w0,w58,w1,w2,w41,w3],[w4,w0,w58,w1,w2,w16],[w4,w0,w58,w1,w2,w49],[w4,w0,w462,w1,w2,w3],[w4,w0,w717,w1,w2,w3],[w4,w0,w125,w30,w1,w2,w3],[w4,w0,w125,w30,w2,w3],[w4,w0,w125,w1,w21,w2,w3],[w4,w0,w125,w21,w2,w3],[w4,w0,w270,w1,w2,w3],[w4,w0,w162,w6,w1,w3],[w4,w0,w162,w1,w2,w3,w16],[w4,w0,w97,w1,w2],[w4,w0,w463,w1,w2,w3],[w4,w0,w725,w1,w2,w3],[w4,w0,w726,w1,w2,w3],[w4,w0,w187,w1,w40,w2],[w4,w0,w187,w1,w2,w67],[w4,w0,w66,w6,w1,w2],[w4,w0,w66,w1,w2,w821],[w4,w0,w66,w1,w2,w41],[w4,w0,w66,w1,w2,w16],[w4,w0,w66,w1,w2,w49],[w4,w0,w465,w1,w2,w3],[w4,w0,w272,w76,w1,w2,w3],[w4,w0,w272,w1,w2,w93,w3],[w4,w0,w729,w1,w2,w3],[w4,w0,w188,w6,w1,w2],[w4,w0,w739,w1,w2,w3],[w4,w0,w273,w1,w2,w3],[w4,w0,w742,w1,w2,w3],[w4,w0,w470,w1,w14,w3],[w4,w0,w119,w51,w1,w2,w3],[w4,w0,w51,w6,w2,w16],[w4,w0,w51,w1,w39,w2,w3],[w4,w0,w51,w1,w2,w5,w3],[w4,w0,w51,w1,w2,w26,w3],[w4,w0,w51,w1,w2,w61],[w4,w0,w51,w1,w2,w293],[w4,w0,w51,w1,w2,w16],[w4,w0,w51,w1,w2,w49],[w4,w0,w474,w1,w2,w3],[w4,w0,w748,w1,w2,w3],[w4,w0,w749,w1,w2,w3],[w4,w0,w6,w30,w2,w3],[w4,w0,w6,w153,w1,w2,w3],[w4,w0,w6,w155,w1,w2,w3],[w4,w0,w6,w28,w2,w16],[w4,w0,w6,w142,w2,w3],[w4,w0,w6,w1,w40,w2],[w4,w0,w6,w1,w284,w2,w3],[w4,w0,w6,w1,w39,w41,w3],[w4,w0,w6,w1,w14,w5,w3],[w4,w0,w6,w1,w72,w3],[w4,w0,w6,w1,w235,w3],[w4,w0,w6,w1,w2,w23],[w4,w0,w6,w1,w2,w48],[w4,w0,w6,w1,w2,w67],[w4,w0,w6,w1,w2,w508],[w4,w0,w6,w1,w2,w217],[w4,w0,w6,w1,w2,w218],[w4,w0,w6,w1,w285,w3],[w4,w0,w6,w1,w287,w3],[w4,w0,w6,w1,w157,w3],[w4,w0,w6,w1,w104,w3],[w4,w0,w6,w1,w137,w3],[w4,w0,w6,w191,w2,w3],[w4,w0,w6,w21,w2,w3],[w4,w0,w6,w486,w2,w3],[w4,w0,w6,w489,w2,w3],[w4,w0,w6,w192,w2,w3],[w4,w0,w6,w39,w2,w41,w3],[w4,w0,w6,w39,w2,w3,w16],[w4,w0,w6,w164,w2,w3],[w4,w0,w6,w103,w2,w3],[w4,w0,w6,w14,w2,w16],[w4,w0,w6,w2,w26,w3,w16],[w4,w0,w6,w2,w158,w3],[w4,w0,w6,w2,w48],[w4,w0,w750,w1,w2,w3],[w4,w0,w189,w1,w2,w3],[w4,w0,w189,w2,w3],[w4,w0,w475,w1,w2,w3],[w4,w0,w30,w1,w194,w2,w3],[w4,w0,w30,w1,w2,w3],[w4,w0,w30,w21,w2,w3],[w4,w0,w30,w194,w2,w3],[w4,w0,w30,w88,w2,w3],[w4,w0,w30,w2,w3],[w4,w0,w752,w1,w2,w3],[w4,w0,w753,w1,w2,w3],[w4,w0,w754,w1,w2,w3],[w4,w0,w153,w1,w2,w3],[w4,w0,w76,w1,w344,w2,w3],[w4,w0,w76,w1,w2,w26,w3],[w4,w0,w76,w1,w2,w3],[w4,w0,w76,w1,w26,w3],[w4,w0,w756,w1,w2,w3],[w4,w0,w337,w1,w2,w3],[w4,w0,w758,w1,w2,w3],[w4,w0,w77,w1,w174,w2,w3],[w4,w0,w77,w1,w2,w126,w3],[w4,w0,w77,w1,w2,w3],[w4,w0,w77,w1,w2,w3,w291],[w4,w0,w77,w1,w2,w3,w835],[w4,w0,w77,w1,w2,w3,w16],[w4,w0,w77,w2,w3,w16],[w4,w0,w477,w1,w2,w3],[w4,w0,w477,w2,w3],[w4,w0,w761,w1,w2,w3],[w4,w0,w480,w2,w3],[w4,w0,w766,w1,w2,w3],[w4,w0,w141,w1,w2,w3,w836],[w4,w0,w141,w1,w2,w3,w16],[w4,w0,w141,w2,w3,w16],[w4,w0,w338,w1,w2,w3],[w4,w0,w155,w1,w2,w3],[w4,w0,w28,w1,w2,w93],[w4,w0,w28,w1,w2,w175],[w4,w0,w28,w1,w2,w26,w16],[w4,w0,w28,w21,w2],[w4,w0,w142,w1,w2,w26,w3],[w4,w0,w1,w191,w2,w26,w3],[w4,w0,w1,w340,w2],[w4,w0,w1,w174,w2,w126,w3],[w4,w0,w1,w40,w2],[w4,w0,w1,w40,w2,w26],[w4,w0,w1,w40,w2,w26,w3],[w4,w0,w1,w21,w14,w2],[w4,w0,w1,w778,w2,w3],[w4,w0,w1,w231,w2,w3],[w4,w0,w1,w780,w2,w3],[w4,w0,w1,w92,w2,w136,w3],[w4,w0,w1,w92,w2,w3],[w4,w0,w1,w279,w2,w3],[w4,w0,w1,w279,w3],[w4,w0,w1,w781,w2,w3],[w4,w0,w1,w233,w2],[w4,w0,w1,w785,w2,w3],[w4,w0,w1,w192,w14,w2],[w4,w0,w1,w789,w2],[w4,w0,w1,w790,w2,w3],[w4,w0,w1,w215,w14,w3],[w4,w0,w1,w283,w2,w3],[w4,w0,w1,w284,w2,w3],[w4,w0,w1,w793,w2,w3],[w4,w0,w1,w39,w2,w3,w293],[w4,w0,w1,w103,w2,w137,w3],[w4,w0,w1,w88,w2,w23],[w4,w0,w1,w14,w2,w196,w3],[w4,w0,w1,w14,w2,w240,w3],[w4,w0,w1,w14,w2,w144,w16],[w4,w0,w1,w14,w2,w144,w49],[w4,w0,w1,w14,w2,w26,w16],[w4,w0,w1,w14,w157,w3],[w4,w0,w1,w14,w104,w3],[w4,w0,w1,w72,w2,w506,w3],[w4,w0,w1,w72,w2,w26,w3],[w4,w0,w1,w72,w26,w3],[w4,w0,w1,w96,w2,w354,w3],[w4,w0,w1,w96,w2,w26,w3],[w4,w0,w1,w2,w802],[w4,w0,w1,w2,w196,w3],[w4,w0,w1,w2,w23],[w4,w0,w1,w2,w23,w216],[w4,w0,w1,w2,w23,w48],[w4,w0,w1,w2,w23,w112],[w4,w0,w1,w2,w23,w16],[w4,w0,w1,w2,w236,w3],[w4,w0,w1,w2,w501,w3],[w4,w0,w1,w2,w808,w3],[w4,w0,w1,w2,w287,w3,w16],[w4,w0,w1,w2,w126,w16],[w4,w0,w1,w2,w349,w3],[w4,w0,w1,w2,w350],[w4,w0,w1,w2,w812,w3],[w4,w0,w1,w2,w505],[w4,w0,w1,w2,w816,w3],[w4,w0,w1,w2,w104,w3,w166],[w4,w0,w1,w2,w104,w3,w16],[w4,w0,w1,w2,w289,w16],[w4,w0,w1,w2,w240,w3],[w4,w0,w1,w2,w352,w3],[w4,w0,w1,w2,w144,w158,w3],[w4,w0,w1,w2,w353,w3],[w4,w0,w1,w2,w26,w158,w3],[w4,w0,w1,w2,w26,w67],[w4,w0,w1,w803,w3],[w4,w0,w277,w2,w3],[w4,w0,w776,w2,w3],[w4,w0,w40,w21,w2],[w4,w0,w21,w14,w2],[w4,w0,w21,w2,w3],[w4,w0,w484,w2,w3],[w4,w456,w6,w1,w2,w3],[w641,w13,w0,w1,w2,w3],[w642,w15,w0,w1,w2,w3],[w433,w0,w6,w1,w2,w3],[w160,w13,w0,w1,w2,w3],[w160,w15,w0,w1,w2,w3],[w160,w0,w6,w1,w2,w3],[w434,w13,w0,w1,w2,w3],[w434,w0,w1,w2,w3],[w645,w0,w1,w2,w3],[w437,w15,w0,w1,w2,w3],[w437,w0,w1,w2,w3],[w649,w0,w1,w2,w3],[w651,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_5 : LevelN true s13_T 6 s13_d_6_5 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 5062 [0x1e149941e01e19e0,0x1e100fe08a8a1e0,0x12e01e11e08a8a1e,0x450053e12110200e,0x21127e0120011499,0x17e0111e045941e0,0xe19e01149941e01e,0x104400111e41e01,0x4400441140330221,0x5e012e0110022400,0x1e01e149941e01e1,0x71e01e1ee01001e7,0x765df1e01e11e01e,0x14fc849f3f0a23df,0x4321011444b14993,0x3e83df4b4b46b380,0x46b0b83ce13df93b,0x107a13df3b5c1e2,0x3df04b166b1b1b31,0x3df04b11b3011b8d,0x6d45df61b1e63cf8,0x3df2660e2778c3c6,0x2b663c677663c609,0x49a2020c4df24740,0x448492121146013b,0x4ef0df6b876b776b,0x2470e4843df23e47,0xb7644334d77d54df,0x740b6b9987449978,0x4433193df470e474,0x3df0f45df018b776,0x66b0e49750f00429,0xe424746866055df,0x73368b60e4393df2,0x420ff0df02b44997,0x2004023801494200,0x66155df680e498b3,0xe464743df4849669,0x4023802b44773360,0xf3df240b8498b200,0x6b8b3e48b98b7664,0x5df6b66b776b6b8b,0x2e47446001df8b35,0x4df493df2e4453df,0x8b7668b8b64d7716,0xa2d4df4555df0b87,0xb83ce03df9aeb55,0x3d25a4d4df4655df,0x96ca50a3cf03df9a,0xadd6c0b0bdd755df,0xcaa592df6c1e25a5,0x34855df0b89980f6,0x13df95a494df55a,0x4b2750b50b85853c,0x494df56755955df5,0x13df755991e5255a,0x31155223c720e521,0x1a350215a3d4df51,0xa5c5013a5c510b10,0x223732250a0b102b,0x3113be06e2474373,0xf1010020049941e0,0xf09098c8c05f865d,0xdf440045112f3ff3,0x94df664f3f0e0994,0x5df5e08b8b692dfa,0x321dffd00221e096,0xdf04bbf741e02772,0x34421df3a65dfa72,0x94df3d84df477447,0x27e049348ff3f996,0x2772f3fe84df002,0xb300f3f99994df1e,0x5b25b5353c65df55,0xf55b3530e5b65df5,0x562654645b53752d,0xdf8c38c30e525525,0x435c30e5c74fcd65,0x8b8b56644242421e,0x8b438b32238b3225,0xb42004220e525224,0x8c38c3fce65df428,0x6624242435c35c94,0x4638b3668b58b544,0x450e42438b363b69,0xf101044628b28b65,0x5c3b3b0101fcf65d,0x29445c500531135c,0x1250f6be01e26649,0x220645594461e021,0x27723712e32df300,0xf44005cf30f7e04,0x1e41e02272df7243,0x4df3464df404430f,0xf47431138f4d11b6,0x4004d564df7e0422,0x1e04d11674df44d4,0x10e022f44744d1e4,0x201df54b55105015,0x5550df1a1561a4df,0xe25450e154554004,0x24b3535315151550,0x2551053100335353,0x3df105941fc0b126,0x4bfd4bdf1df526d7,0x4df224b4b21e4e0f,0x1e4215f4b275df3a,0x31dffd22422dffd2,0x106610101e25e426,0x2115f5f66060df10,0x101e245294463003,0x1e10102110200e,0x161011499430031,0x46719196766106,0x62e7460e17450054,0x41e155771e1dc4e1,0x91df1715bbbb5477,0xe177551e1d5f2e1f,0x4b311799753b0c51,0x24b24b2323975df2,0xdf25b3230e2875df,0xb3666e2624643852,0x20e4243736cb4636,0x3223732244727224,0xb373fc6b6e247437,0x420e43735c73b946,0x6ef1df2724476242,0x4542437369463736,0xe1fc110104472722,0x9445c50051e175c3,0x632df31312211492,0x3614c61df5318f05,0x6610104474300606,0x4630032002761010,0x75df54b31e245294,0xa75df54b24b5353b,0x43952df55b3530e5,0x2100e52552526546,0x3011010101e21020,0xfc0810224994300,0x110191988fc8fc81,0xdfea4df411450050,0x5152e10500e10b72,0x5001145940e150a0,0x9515151336815515,0xdf144c0100221155,0x22f75df24b221972,0xf24b4b22c75df24b,0x3c272e22b4dfb62d,0xb5df223c0e2323df,0x2b4df3b35d75df30,0xdf684df64c4b1010,0x5df02b474e2df9a3,0x404b4cbb0f2dfe7,0x474743b0e44b4c04,0x3b567552755bb1e7,0x273e4223df70e525,0x742424273b44b70e,0x75544224422423df,0x3df7454245bb3b46,0x2710501510442252,0x34346755085df54b,0x20e52450e3545525,0xe10500e1055223c7,0x140040e153a35152,0xa40e51050151020e,0x2b20027459455254,0xab4df200185df5e0,0xe0427402002252df,0xdfb12dff95df2120,0x5df02b71a1df9285,0xf0e121e121e10058,0x212119292722860d,0xdf54b1155211271e,0x9059c4df6755785,0xe0250025590e505,0x53e1c12df52e1552,0xdf55352dfbc4df51,0x51120e1457415731,0x3df2200e1fb1571,0xdf62b101022b0011,0x551b4b1b50df1784,0xdf6715151270b50b,0x5595150502555d4,0x3535355223c72155,0x1313125331515127,0x5e02b20027155159,0x2df6d4df200c85df,0x620e042640200245,0x200e85df7e082002,0x200277223b7d4df,0xe172727020e07992,0xb8d4df5153e10b52,0x75950e1554b4df53,0x5353858375211511,0x3b30e5095df54b27,0x3270e527590e5253,0x95df24b272323828,0x7992e27233b30e21,0xb2753538583271e2,0x2533b30e5295df51,0xe020270e527590e5,0x990200272960df4,0x200334e02027010,0x2df23e010e011010,0x213df201002155,0x25da20012e0201,0xb4df10e0313df202,0x40600aa0012e0627,0xdf152e1516610e04,0x590e1555b4df5a60,0xdf4d60015e0113e0,0x7442010076066652,0x170e021e10e04772,0x21000e1533152e15,0xe167633163e160e1,0x163e160e12100440,0x20e10047460e1676,0x10403df55495df76,0x13df2b4df66695df,0x555da5152e15176c,0x16175211001750e1,0x1001440e16aa162e,0x2b22795df21b2e21,0xe2424247f285f22b,0x270702df3c0e23c0,0x150dfde2df895df0,0x44152e150e151760,0x95df4e02b3e02100,0x2152df6b4df25e0a,0xc2720703c773c1e0,0x9943e0723a359e03,0x320017e010027004,0x4994014e021123a,0xe02b3e012121011e,0xf450df25e0b95df4,0xe03c773c1e02142d,0xf5e0123e03c27212,0x24e0273a3200c95d,0xa22322720e049940,0x27723a327e07070,0xf7e01e41e041143e,0x4df4dc32df4d954d,0x10e43e07430f7726,0xe04421e41e04112,0x50dfd95df2b02b04,0xb32df0e230f230f4,0x2b0704774200230f,0xdf22aa450dfe95df,0xfe0477420027f62,0x1e02b32dfbb4df20,0xe12e01e41e01e4,0x101103a35151e105,0x500e1020e145941,0x11052b3a35153e1,0xe107520e1400411,0x504f3a35153e1050,0x1511459411051e10,0x5df1b1b710107521,0x34341b25f1a5df0a,0x7743341001011077,0xdf31b5df0e71a1df,0xdf02b104fa5353a5,0x10ae2df5250df4a5,0xdf3a35151e10500e,0xe140041101105db4,0x11250df2a5df0e40,0xdf1104f9e2df55aa,0x2e010044150df150,0x123a350011e02b1,0x102111e04994014e,0x214144b4b0e24b10,0xe2420e324500522a,0x355e01e2eb4df3b0,0xe0260045943e03a,0x5e03b23b43b193b4,0xb0049943e0a21a15,0x3b18f9141f2df923,0xf9403b24920a2df2,0x2ba9f6a5df223f2d,0xdf424211aa3b3b2b,0x127e02200223b2f2,0x41143e02a30f21a,0x2a30f200fe01e41e,0x13e01e41e01e41e0,0x5943e03a320015e0,0x1e01e100fe021004,0xe0123e01e11e01e4,0x260045943e037325,0xc940b105c24920b8,0xcba5dffcaa5df227,0x24211335c5c2b2bf,0x10220022c50df7c4,0x1103131acca5df10,0xdfc50df400410010,0x9947e031315e0c50,0xe107ddcf6c4df004,0x20e4142bb740e120,0xe160e144e1970e47,0xe46414822df4160,0xee125a2df741e176,0xb21e1471e41601df,0x21e172e41412bbb,0xb4df125b4df72070,0x1e42e110fee1002d,0x1e42e141e16bbbb6,0xde13b413b143b3b1,0x15bbbb51e42e135f,0xbb10ebb1e42e141e,0x1203fbb0e5bb5dc1,0x403f0bbbb747412,0x7720e043e0477470,0xd1df421e4007af42,0x110400947441e042,0xa05151e10500e10,0x5745942e10102b5,0x5df5cc4df1050151,0x1215a504046755da,0x775450e354552252,0x151e10500e101155,0x5942e10103b53a35,0x10500e101e101574,0x2e1010a50a05151e,0x3e10500e10574594,0x5a04f50a05107f5,0xdf9e12e40044e101,0x11e45a04f56e1312,0x56610105b5b1e45e,0x94100110103b63a3,0x1e42e1901dfde145,0xe10111e45e15adc5,0x2b53a35151e10500,0x99875705902e1010,0x71e4a51df40b2b44,0x74007d1df4744764,0x2b2b51e42e12bde1,0xe10500e101e45e15,0x5942e10103a35151,0x2211336715151554,0xf101070e59515151,0xdf0303079c0d2b5d,0x41141001710108b4,0x30300e1fb1e1010,0x161049941001e101,0x110103939661060,0x1493696366459410,0x2b070100606166fc,0x2770e272fde0f4c,0xfab5df46d1df7420,0x9f02bde1df17611d,0x5902df3b720e400b,0xdf4b5df50f02df3b,0x1200200c3b72c72,0x2e00e200228af23e,0x92e02e2a22e0209,0xca535550df32c5df,0x50df6b5df02b56c6,0x5b5df0e0c3b55355,0x5accf6c0b0b550df,0xb3b792df6c220e5a,0x5df33c5df990c6c3,0xb5df02b3b1a5357b,0x774b0e04de03b3b8,0xe01e41e01e41e04b,0x4c71010c9fbb5df1,0xe70505771414424a,0x7201fe0110de1df0,0xe01e41e01e41e027,0x42b02b0e0fcb5df1,0xd4020272720e4fd4,0xf3f3b7e08c5df00f,0xfd77c84dff3f3b,0x5df7e04242929207,0x7244a42b070e0fdb,0x7083f4c74020272,0x76fd77594df3b42b,0x5df24020291e4244,0x57fb40401010fbeb,0x7900cd4df0303121,0x63a3a1010160e109,0x6220101e1010117,0x49b9b10102205290,0x220505221212141,0x2940213bfc020e32,0x42b2b17f0c5df010,0x40091e424466aa3b,0x151010d9f1c5df3b,0x90010110103b3b1a,0xe41e02afd201fe09,0x2101e21e01e41e01,0x1010223a32881020,0x1e101fe01100505,0x221e01e11e01e41e,0x1313414110201210,0x920220b809900505,0x215c7b4df0b10502,0x4fc4c5df01029402,0xe42446633942b2b4,0xdf45497e06c40091,0x892df6c121203b4,0xd6c1010dd5c5df7e,0x992df6c04043939d,0x123201100c0c0505,0x5df10fc6c5df3112,0x31313b3b10fc017c,0x212099001011010,0xb53b10b10b0c0c01,0x2120c4b4df660e53,0xfe069960c6c3b3b1,0xe11e01e41e01e100,0x71e41e01e104fe01,0x1e106fe03e11e04,0xe11e01e11e01e41e,0x61e1471e41f01dfd,0x1e172e41416bbbb,0x3df77364df6e047e,0xe41e04c51df1e435,0x1fe042e04a02df1,0xe11e0471e41e01e1,0x1e17e015e015e03,0xe11e01e7b84df71e,0x4b27535385833e03,0x52533b30e59c5df5,0x32e1270e527590e,0xe17992e21211211,0x5002ba1000b13152,0x10e5a6590e52115a,0xe4df510101e1002e,0x151175950e1553ba,0x512113110b22e121,0xb131520e17992500,0x521151e02b2b1330,0xb52e15002b6590e,0x52b53beb510101e1,0x7521100175951100,0x212112110300e10,0xfe020e13b28220,0x1e11e08a8a1e01e1,0xe01e41e01e104fe0,0x1002b13151e01e11,0x570e52115a5002ba,0xb56e10107e10e5a6,0x7e175755e11e75a2,0xe11e46a2ba6e1010,0x2b56e10107e11e45,0x1e45e11e452b]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_6:=[[w74,w13,w0,w1,w2,w3],[w74,w70,w0,w1,w2,w3],[w74,w15,w0,w1,w2,w3],[w74,w11,w0,w1,w2,w3],[w74,w0,w187,w1,w2,w3],[w74,w0,w6,w1,w2,w3],[w74,w0,w6,w1,w3],[w74,w0,w1,w40,w2],[w74,w0,w1,w14,w2,w3],[w74,w0,w1,w2,w3],[w74,w0,w1,w2,w67],[w652,w0,w1,w2,w3],[w655,w0,w6,w1,w2,w3],[w262,w0,w6,w1,w2,w3],[w262,w0,w28,w1,w2,w3],[w262,w0,w1,w14,w2,w3],[w150,w11,w0,w1,w2,w3],[w150,w0,w1,w2,w3],[w132,w13,w0,w1,w2,w3],[w132,w0,w1,w2,w3],[w45,w0,w230,w1,w2,w3],[w45,w0,w79,w1,w2,w3],[w45,w0,w59,w1,w2,w3],[w45,w0,w6,w1,w5,w3],[w45,w0,w1,w44,w2,w3],[w45,w0,w1,w2,w5,w3],[w172,w7,w0,w1,w2,w5,w3],[w172,w7,w1,w2,w5,w3],[w172,w0,w1,w2,w5,w3],[w117,w0,w79,w1,w2,w3],[w117,w0,w1,w2,w5,w3],[w13,w123,w0,w1,w2,w3],[w13,w7,w0,w1,w2,w5,w3],[w13,w7,w1,w2,w5,w3],[w13,w11,w0,w1,w2,w5,w3],[w13,w0,w230,w1,w2,w3],[w13,w0,w469,w1,w2,w3],[w13,w0,w79,w1,w2,w3],[w13,w0,w59,w1,w2,w3],[w13,w0,w50,w1,w2,w3],[w13,w0,w6,w1,w5,w3],[w13,w0,w1,w44,w2,w3],[w13,w0,w1,w2,w197,w3],[w13,w0,w1,w2,w165,w5,w3],[w13,w0,w1,w2,w62,w3],[w13,w0,w1,w2,w5,w3],[w13,w0,w1,w2,w5,w3,w166],[w13,w0,w1,w2,w5,w3,w49],[w13,w0,w1,w2,w290,w3],[w133,w0,w1,w2,w5,w3],[w161,w0,w1,w2,w5,w3],[w320,w0,w1,w2,w5,w3],[w70,w0,w1,w2,w5,w3],[w100,w0,w1,w2,w5,w3],[w123,w0,w1,w2,w3],[w106,w0,w1,w2,w5,w3],[w455,w0,w1,w44,w2,w3],[w152,w0,w79,w1,w2,w3],[w152,w0,w1,w2,w5,w3],[w101,w0,w59,w1,w2,w3],[w101,w0,w1,w2,w5,w3],[w15,w7,w0,w1,w2,w5,w3],[w15,w7,w59,w1,w2,w3],[w15,w7,w1,w2,w5,w3],[w15,w91,w0,w1,w2,w3],[w15,w0,w230,w1,w2,w3],[w15,w0,w79,w1,w2,w3],[w15,w0,w471,w1,w2,w3],[w15,w0,w59,w1,w2,w3],[w15,w0,w50,w1,w2,w3],[w15,w0,w6,w1,w5,w3],[w15,w0,w1,w44,w2,w3],[w15,w0,w1,w2,w62,w3],[w15,w0,w1,w2,w5,w3],[w15,w0,w1,w2,w5,w3,w16],[w71,w0,w1,w2,w5,w3],[w264,w0,w472,w1,w2,w3],[w264,w0,w1,w2,w5,w3],[w75,w0,w1,w2,w5,w3],[w134,w7,w0,w1,w2,w5,w3],[w134,w7,w1,w2,w5,w3],[w134,w0,w1,w2,w5,w3],[w210,w0,w1,w14,w2,w62,w3],[w210,w0,w1,w2,w62,w3],[w7,w11,w0,w1,w2,w5,w3],[w7,w11,w1,w2,w5,w3],[w7,w0,w59,w1,w2,w3],[w7,w0,w6,w1,w2,w5,w3],[w7,w0,w6,w1,w5,w3],[w7,w0,w28,w1,w2,w5,w3],[w7,w0,w1,w14,w2,w5,w3],[w7,w0,w1,w2,w5,w3],[w7,w59,w1,w2,w3],[w7,w6,w1,w2,w5,w3],[w7,w6,w1,w5,w3],[w7,w28,w1,w2,w5,w3],[w7,w1,w14,w2,w5,w3],[w7,w1,w2,w5,w3],[w266,w0,w1,w2,w5,w3],[w266,w1,w2,w5,w3],[w324,w0,w1,w2,w5,w3],[w267,w0,w1,w2,w5,w3],[w267,w1,w2,w5,w3],[w91,w0,w1,w2,w5,w3],[w91,w0,w1,w2,w3],[w184,w0,w473,w1,w2,w3],[w184,w0,w1,w2,w5,w3],[w211,w0,w1,w2,w5,w3],[w211,w1,w2,w5,w3],[w11,w0,w78,w1,w2,w3],[w11,w0,w332,w50,w1,w2,w3],[w11,w0,w79,w1,w2,w3],[w11,w0,w59,w1,w2,w3],[w11,w0,w50,w1,w2,w41,w3],[w11,w0,w50,w1,w2,w61],[w11,w0,w50,w1,w2,w16],[w11,w0,w50,w1,w2,w49],[w11,w0,w6,w1,w5,w3],[w11,w0,w154,w1,w2,w5,w3],[w11,w0,w1,w44,w2,w3],[w11,w0,w1,w103,w2,w5,w3],[w11,w0,w1,w2,w156,w3],[w11,w0,w1,w2,w5,w41,w3],[w11,w0,w1,w2,w5,w3],[w11,w0,w1,w2,w5,w61],[w11,w0,w1,w2,w5,w16],[w11,w0,w1,w2,w5,w49],[w11,w0,w1,w2,w5,w167],[w11,w0,w1,w2,w241,w3],[w268,w0,w1,w2,w5,w3],[w95,w0,w1,w2,w5,w3],[w54,w0,w1,w2,w5,w3],[w173,w0,w50,w1,w2,w3],[w173,w0,w1,w2,w5,w3],[w118,w0,w333,w1,w2,w3],[w118,w0,w1,w2,w5,w3],[w212,w0,w334,w1,w2,w3],[w212,w0,w1,w2,w5,w3],[w327,w0,w1,w2,w5,w3],[w327,w1,w2,w5,w3],[w0,w36,w1,w2,w5],[w0,w36,w1,w2,w5,w3],[w0,w78,w1,w2,w3],[w0,w58,w1,w2,w5],[w0,w58,w1,w2,w5,w3],[w0,w162,w335,w1,w2,w3],[w0,w162,w1,w2,w5,w3],[w0,w724,w1,w2,w5,w3],[w0,w66,w1,w2,w5],[w0,w66,w1,w2,w5,w3],[w0,w230,w6,w1,w2,w3],[w0,w230,w1,w2,w3],[w0,w469,w1,w2,w3],[w0,w79,w6,w1,w2,w3],[w0,w79,w28,w1,w2,w3],[w0,w79,w1,w14,w2,w3],[w0,w79,w1,w2,w3],[w0,w471,w1,w2,w3],[w0,w59,w6,w1,w2,w3],[w0,w59,w28,w1,w2,w3],[w0,w59,w1,w14,w2,w3],[w0,w59,w1,w2,w3],[w0,w472,w1,w2,w3],[w0,w473,w1,w2,w3],[w0,w50,w6,w1,w2,w3],[w0,w50,w1,w2,w3],[w0,w333,w1,w2,w3],[w0,w334,w1,w2,w3],[w0,w335,w1,w2,w3],[w0,w51,w6,w1,w5,w3],[w0,w51,w1,w44,w2,w3],[w0,w51,w1,w2,w5,w3],[w0,w6,w276,w1,w2,w3],[w0,w6,w28,w1,w5,w3],[w0,w6,w1,w280,w2,w3],[w0,w6,w1,w44,w39,w2,w3],[w0,w6,w1,w44,w2,w3],[w0,w6,w1,w44,w2,w3,w112],[w0,w6,w1,w39,w2,w5,w3],[w0,w6,w1,w39,w5,w3],[w0,w6,w1,w14,w5,w3],[w0,w6,w1,w2,w62,w3],[w0,w6,w1,w2,w5,w3],[w0,w6,w1,w2,w5,w3,w112],[w0,w6,w1,w165,w5,w3],[w0,w6,w1,w5,w26,w3],[w0,w6,w1,w5,w3],[w0,w6,w1,w5,w3,w112],[w0,w6,w1,w5,w3,w293],[w0,w6,w1,w5,w3,w49],[w0,w6,w44,w2,w3,w16],[w0,w6,w60,w5,w3],[w0,w6,w2,w5,w3,w16],[w0,w6,w5,w41,w3],[w0,w6,w5,w80,w3],[w0,w6,w5,w3,w16],[w0,w30,w1,w2,w5,w3],[w0,w30,w2,w5,w3],[w0,w76,w1,w234,w2,w3],[w0,w76,w1,w2,w5,w3],[w0,w76,w1,w5,w3],[w0,w77,w1,w2,w5,w3],[w0,w765,w1,w2,w5,w3],[w0,w480,w2,w5,w3],[w0,w276,w1,w2,w3],[w0,w141,w1,w281,w2,w3],[w0,w141,w1,w2,w5,w3],[w0,w28,w1,w44,w2,w3],[w0,w28,w1,w2,w5,w26,w3],[w0,w28,w1,w2,w5,w3],[w0,w28,w1,w2,w5,w49],[w0,w481,w1,w2,w5,w3],[w0,w142,w1,w2,w5,w3],[w0,w163,w1,w2,w5,w3],[w0,w483,w1,w2,w5,w3],[w0,w339,w1,w2,w5,w3],[w0,w1,w340,w2,w5],[w0,w1,w340,w2,w5,w3],[w0,w1,w40,w2,w5],[w0,w1,w40,w2,w5,w3],[w0,w1,w92,w282,w2,w3],[w0,w1,w92,w2,w5,w3],[w0,w1,w92,w5,w3],[w0,w1,w342,w2,w5,w3],[w0,w1,w490,w5,w3],[w0,w1,w280,w2,w3],[w0,w1,w44,w39,w2,w3],[w0,w1,w44,w14,w2,w3],[w0,w1,w44,w2,w3],[w0,w1,w234,w2,w3],[w0,w1,w281,w2,w3],[w0,w1,w282,w2,w3],[w0,w1,w215,w495,w2,w3],[w0,w1,w215,w2,w5,w3],[w0,w1,w215,w5,w3],[w0,w1,w492,w2,w5,w3],[w0,w1,w88,w14,w2,w62,w3],[w0,w1,w88,w14,w2,w5,w3],[w0,w1,w495,w2,w3],[w0,w1,w14,w2,w237,w3],[w0,w1,w14,w2,w62,w16],[w0,w1,w14,w2,w5,w144,w3],[w0,w1,w14,w2,w5,w3],[w0,w1,w14,w2,w5,w16],[w0,w1,w14,w5,w26,w3],[w0,w1,w72,w2,w238,w3],[w0,w1,w72,w2,w5,w3],[w0,w1,w86,w2,w288,w3],[w0,w1,w86,w2,w5,w3],[w0,w1,w86,w5,w3],[w0,w1,w235,w2,w504,w3],[w0,w1,w235,w2,w5,w3],[w0,w1,w96,w2,w239,w3],[w0,w1,w96,w2,w5,w3],[w0,w1,w96,w5,w3],[w0,w1,w2,w23,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_6 : LevelN true s13_T 6 s13_d_6_6 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 6284 [0x5121131e12d21e10,0xe101120e17272500,0x11e75005101e17b3,0x2b1332b131511551,0xe521150e02b052b,0x681616255002b657,0x12776733881e23df,0x162e761e76500521,0x51101551e131101e,0x12d511e0111e7500,0x52df7b5101100e10,0x7575110052b2b55b,0xe175752112b01101,0xf0f4df58e11d2df5,0x512b11e71e15a52d,0x2e110fee171e1757,0x171e15e3fe3f51e7,0x510b58151557754e,0x2b5d51df7b567080,0x570e0550e2512155,0x56e11e00e1001e10,0x5053e100111e7500,0xccfccf56e10b9e10,0x107e175757e11e75,0x7e11e752b2b56e10,0x10101e1002e17575,0x51165650e1535b35,0x10101e1353e10211,0x656511002b535b35,0x21124e1562110101,0x2121e15005123ec3,0x5680013531513802,0x60e05522121539b3,0x338817cf68061605,0x6866566521128668,0x109e10e683a1df1e,0xe1688652b2b56e10,0xe128f2100e165657,0xe162825225121131,0x2b2b56e1010be120,0xb5a565657e168865,0xb2a2556560e52504,0x5a50e2a3b282e204,0x60e525733df633df,0x5d3f1e5a650dfa65,0xdfe44df5473df20e,0x57f4df55b6565f44,0xdf525aa3df4f4df5,0x2626f4df7b2df6b2,0x60e534b525662df5,0xf0e52582f0e52665,0x55b6565154df054d,0x14b525ba3df5f4df,0xf11ca3df21434df1,0x14df005f4df1d53d,0xf4df534df1c24dfd,0xd53df0e1d44df88d,0xe1650df0e1ca3df,0x1628228f12500512,0x3b4e20b4b2a2123e,0x5221c2e24b4b0e2a,0xdf144df20e022500,0x2da3df205df62244,0x1e3203366b224b2e,0x33544df2215df2e2,0x34df011001323321,0xdf13110e01133214,0xdf0011d14df005f4,0x88205df534df1e24,0xe13e53df0e1644df,0x168634df81212130,0x5120134e19d3df12,0x4e13120e16282522,0x20e142841e212013,0x3b282e2130131121,0x33df1203e12130e1,0x132e162825005134,0x2ba13533df1a4e13,0x11daf130e14a846a,0x4df120100e125025,0x21120e122621b273,0x31302e121121e121,0x312120e162825005,0xe14df220e0220e32,0xb228f834df20e012,0x5df0e3233744df20,0x34df062823322340,0x122e150051211689,0x13120e14284824df,0x8f120e0115005131,0xf8131e130e162822,0xe2e34df0622d34d,0x28f1220021211600,0x21e120e1844df282,0x16332100150054e1,0x53313311ac11661e,0x36112724df002500,0xe2805df223705df3,0x1000e13362c82df0,0x8f1034df00115005,0x17b0e17b1e168862,0x886100150051001e,0xe00e17b1e155116,0x8f12001150051311,0x5df20e130e162822,0x115df27e3133e1d0,0xdf4b315df4b204b0,0xf2415df2e2be3524,0xee1df2515df2a92d,0x25002052331001,0x15df1e36282224df,0x82df252815df5237,0x4b101e1fe1df233d,0x2b4b2e1688650051,0x2a2b22e13114b12b,0x14b13a1130e18a8a,0xdf0e01150051000e,0x31132b1168861f04,0xbd23df5a5131131,0x5a750dfa60e52115,0x115b1f0e52263b0e,0x65104df004df0e52,0xe253b3df025df59b,0x303030068b559b50,0x8a33173df11a2e03,0xf4df1e0300a003ba,0x5df30303273df115,0xf0330e0904df8802,0x5653325256e0125d,0x65523003300308d6,0x5211504b00e135a5,0x32000e5a2ba6560e,0x233211204b00e122,0x35a500320e3a3b28,0x56455211502b00e1,0x321154e00e5a2ba4,0xa3a0030030a65653,0x373df11a02b00e1a,0x51e03a0e3a4a6433,0x3df250e10e530e13,0xdf3535365655b547,0xcb2df5004b3df125,0x52115002600db2df,0x2b6560e534b30e13,0x30e521151e05000e,0x5002b456432b30e1,0x115002b005252b2b,0x30e06565303032,0xb04df11522fc0e05,0xe00d2e021120e056,0xdf66000d0e063352,0x33211503e30e0425,0x50330652e33b6565,0x25df3360052e3211,0xe021150065332535,0xb1e02268862e0fb2,0x3df880e0825df00f,0xdf4df885b3df68dd,0xdf00025df763df11,0xdfed3df8bd3df593,0xf3df1e85b3df8bf3,0xdf6b86a1dfa25dfb,0x5211286888b88750,0xf0e688667cf86500,0xcc4686686687a1d,0xe51dfb25df4852b4,0x408419b50053e19b,0x2b1889b0e12b2b11,0x833dd3df08680806,0xcf3df0e833088080,0x25df943df11205df,0xd3df0088593df000,0xdfc25df33ed3df8c,0x1e0888b8336b88a1,0x1e0116a8a30031e1,0xf35003a3a300a1e1,0x5f4df5005213232d,0xdf00125df3d52df3,0x1e0fb2df7b3df283,0xf2e15132df985df5,0x1b615b563df1f53d,0x2dfa35df4f4df61b,0xf15b002e1833dfc5,0x3df1b1bc25df8b3d,0xc2df1eb2df002f,0xdf682121c1c21b10,0x59b3df3922df3205,0xdf3025df685030b3,0xfab3df383df03f51,0x31e01e1009bb11d,0x8383034e01e16886,0x8a8a300a1e13e013,0x82e1003e11e02e1,0x32dfc35df5f4df08,0xf00125df163df130,0xdf010e07b3df283d,0x88835df3c2df01c2,0x1b10013e0513df,0xdf4f4df01b0b35df,0x2e1833dff22df935,0x25df18b3df1263df,0xdf10e0df3df1b1ba,0x1b735df4c2df12c2,0x1b2e11e01413df1b,0xfd35dfdf4df01011,0xf363df1753dfd12d,0x5df18ef3df819b3d,0x84e1001082df0083,0x25df11bb81f40df1,0x3df036b0dfe35df0,0xdfff3df80ab3df38,0xb35df13d1df1835,0xe0f9f0c11df084c8,0x1e10e0800950df1,0x1e15e0101e8032e,0x1e163365e01e1ae,0x7e01e10e0168865e,0x88e01e15e0106886,0xe3003211200e300,0xdff35df82e386006,0x65e01e10066339a1,0xe011e85e01e1688,0xe15e0101e87e01e1,0x32e03211200fe01,0x3008d030e036886,0xe82df0020345df3,0x8d3053f060545df0,0x2e12df445df20e03,0x3690f745df631e03,0x5df250052e31e02e,0x1df050645df56284,0xb28220021e12e00f,0x26e01e13e011013,0xe12e011e01162823,0xe01e1688606d6e01,0xe011e8bb3df06d5,0x1e80bb3df7e01e1,0x600e368e01e15e01,0xe31e6a43df6f55df,0x40e6945df3366362,0xa3a43b43df14b311,0xa2b221120b8a0e1a,0x86b0e8aaf83a1e32,0x1120b8a011aa3a8c,0x80e3a0e3a3350052,0xdf1f3df11400e686,0x8c46b40343448971,0x48c86b8448c83e34,0xdf84693df46b4848,0x46688871df8336f3,0x64c43df484848c84,0x4686866337f3df64,0xf260e16256651b64,0xf5e3df601066d43d,0xb3dfc25df1e66e3d,0x65c2df6c1f1e65bc,0xb66d45df66b1b1b6,0x367e3df021211266,0x662112868aa1df68,0x665005183df860e1,0xf1211e6833680e68,0x3638ad1df0e69e3d,0xe066e43df63b5df6,0xdf60e066793df660,0xe3325df1e37cfae3,0x6336e45df6bf6360,0xf62002be3df068b6,0x66500521123668c1,0x360e38337cf860e0,0x6b3868663368c1f6,0xdf8fd3df888c8c6b,0x6b86b6b3e3833de3,0x46849f1df88b8833,0x3df80e3df881e288,0xf66b330e85f3dfee,0xe80b668866bd45d,0x55228688ff1df88b,0x6338866fe3df80e6,0x6b6b88686686688b,0xf3df81e3df888b8b,0xb3df89d0e88f3df0,0x80b6b86b6b38338d,0xf11680e69f1df88b,0x8667cf866006f43d,0x668668fa1df1e60e,0x86500521128868,0xb8830037cf82e3df,0xb6b87bf455df0e8e,0x5211255888b880,0x8551c1c300380085,0xb92df89bf555df1e,0x52110e2888b880b,0x55df223113800850,0xb1df655df1e82af7,0x31188f7f880b6b84,0x30e143346a2ba2e1,0x50053e12b1a33a11,0x1300317d3df0e011,0xe1311833131132b1,0x783dfa2ba1e101a0,0xe1c71df1a8118a8a,0x15d3df0e01150053,0x11881e132836d3df,0xa243df11a2e010b,0x21e0a60e0a6a6a60,0x1e035633066e0211,0x309d6e01e12e00e6,0xb3df09d5e01e1388,0xdf7e01e10e011e8e,0x1e15e0101e80eb3,0xe3e25df7e381e38e,0xdf82e6f33df66b61,0xf63e3df4e3df6d55,0x6b65b1df8b6bc55d,0xe380630301e36b88,0x66500521123862,0x8866b1df6337cf86,0x668d55df682e6336,0xf065dff05df00fe3,0x165df6b33dfa22d,0x265df63e360b71df,0xb365df0b667b1df,0xf66465df66c92df6,0x21e3f25dfae32f1d,0xf68b6566526d65df,0x5c7f22b65df5893d,0xf0301e3f82df28b2,0x6500521122e3035d,0x2bb1df633993df00,0x8b665653362e65df,0x2e3135df1313656f,0x252e365653321150,0x20053235df331010,0x10100e32565652e3,0x3300310013133e10,0x5dfbe3131e168861,0xb62662266b21e353,0xf22875df2043df66,0x311e36b26b22cb1d,0x521122e3635df1,0xb1df633143df0065,0xf6b6626233626b2d,0x1002e15a5b560b0d,0x1165650e1510101e,0x6a8a5a2b55e12115,0x5e16565ae10103e1,0xe10103e11e42a2b2,0x1002e1213a321e4a,0x3df2820e1210101e,0xe1213a3221121161,0xe2121e11e2121122,0x1071df2812123a30,0x228282e212128800,0x2ae10103e15e35e1,0xe11e45a2b55e1828,0x3a35011e4ae10103,0x1e1772df52e152b,0x1100165651100101,0x21122e13a3211652,0x350822121e150051,0x510b58151552b3a,0xe0550e2512156808,0x31e10e00e10560,0xe1003e11e02e12e3,0x103e15e37e105052,0xe10e00e16565ae10,0x11e02e18a8a20021,0x13a3a02022e1003e,0x610101e1872df62e,0x5e161161146640e1,0x4ae10103e11e41e3,0x18a8a2ba2ba5e11e,0xe00e11e8ae10103e,0x2e16a8a600a1e10,0xe106062e1003e11e,0x65ce101104e15e37,0xd75df5c62df5b565,0xf20e5ac3df735df5,0x5656e2df5e2df5fb,0x55658c2df7c2df52,0x564c22c75df6221b,0x50b4b5255d62df5b,0x4b5522f75df6260e,0xe75df3e62df30e56,0xe525bc3df835df5,0x6225658e2df7e2df,0xf5b56bb55654b522,0x16565113e05362d,0x1c5b221100110101,0xb10e212120525112,0xb5df50e125e10011,0x110103e155562df0,0x1010121151e14564,0x2df5b55b662df355,0x1016565112e0566,0x3df5853101012110,0x7b82f55352b51b02,0x5b1001eb1df495df,0x5df552255b7f4df5,0xd3ffbeb1df665ba3,0xdfd75df7bdc2df5b,0xb0df595df1012713,0x985df13f695df5,0xdf5b559b61b1b65b,0xdc3dfb35df5061,0x2dfcd2df51551515,0x1fbf521510e565dd,0x11df522795df6200,0x2b55862df9b51e0e,0x4564ba2df154e100,0x355600e1021e1001,0xd05011e05005382f,0x500210013e065652,0xf1c123df3357b050,0x1161b1b60505b3,0x2e1661e2df166565,0xe016160e10011b6,0x2df0e05005b5b061,0xdfe75df0ee2df00d,0x1f895df100200813,0x5d3f5b501b061e09,0xe061b1b611003e1,0x11e01656511d2df1,0x65b1b1b010111b2e,0xb51babdbb3f0e61b,0xb12121e1bf13df51,0xb1b61b61e1b01b01,0x1b0e65651b6db661,0x106016121b62621b,0x61b6005501b061b6,0x20e0665650600600,0x6053e013e021b626,0xdf620e161b6a62df,0x222e161e1662f75,0xe14bf52df5b4b120,0x2df10e01e1b11003,0x11e011b4b1b4b13d,0xf895df6010111b2e,0xe2df16111b61163a,0x795df62161662623,0x110101010161b626,0x5062df495df51200,0x4d2df061c1c67e0,0x1bbe065650703df0,0x162df595df6f4df0,0xdf0fb3df3e0933df,0x5d2df01e1b3e00d3,0xe1b903df0803df00,0x2df695df601b8e01,0xe1bd45df63e1626,0xc75df616d2df2e16,0x106e1d13df161b66,0xf23042df3211b101,0x21e0202522dfe95d,0x185df0261155e010,0x5df220e0621b26e0,0x483df2e02f32dfd9,0x185df061b1b63e0,0x52e01b4e0621b25e,0x2a5df5832df1b5df,0xe16565110151e15,0x3932df3565150e12,0x10115b31df4a5df5,0x16005aa2df151101,0xf3a5df565651522e,0xe161b1b67e15732d,0x5e1656519a2df102,0x22df2182f152e11b,0x62825e01021e0206,0xdf320026a5df3e02,0x4e12500512113b22,0x68867e03e1221212,0x55e18e01e15e010,0x10e00e161c5b650,0x51a1f2e11e03e11e,0x10012e00e3131050,0xa5df0e037a2df282,0x1022e01e3131002a,0xf3e0262822d026e0,0x221c5b202002ba5d,0x21122e15005100e1,0xb1c0020e75df2211,0x15005121131c32b,0x81c2112212124e10,0x6a2df62825250e28,0x131c321162821122,0xe1001500512112,0x123e1685df20e10e,0x8821c31c32112212,0x218002500205255,0x28252785df52120e,0x11c120e80e280e28,0x20085df50e2881c2,0xe2120e3218002500,0x280e2882280c1df1,0x50e380e3131882,0x2332822128180025,0x5615e01021e031c3,0xc61e10200263e021,0xe187e16bbbb661c1,0x31c36110f2e11e68,0x3e10610101688611,0x6160e10015005186,0xbbbb561c1c65e11e,0xe156658e123f7e15,0xc1c61131c36110f2,0x23f63e1061010161,0x565160e100150051,0x5115762df2b51e16,0x565110153e1c31df,0xb5082f0556150e16,0xf154e10101154af5,0xe16565156565432d,0x5b63e15462df5b51,0x1332df7e101e161c,0xc61131c321e16565,0x160e100150055e11,0x1001152b2b53e166,0xe10010e00e168861,0x55e10101656512b3,0xe1010be11e452b2b,0x2661e54b4b221e42,0x861001331014b101,0x212155161df5b568,0x55680010b5815152,0x88650055e10560e0,0xe11e03e100100116,0x8652b2b55e105052,0x165652e1010be168,0x100100112e30035e,0x57e102022e11e03e,0x1010be1688652b2b,0x3e133111e365652e,0x65130e1656511013,0x134e1010112e3030,0xe31e165651365653,0x137e101e11e33e11,0xe133111e31e16565,0x166130e100150055,0xf1532b51cd1df141,0x15e37e1ab051dd1d,0xf9b565652e1010be,0x25225e31df55361d,0x805600584e055225,0x480e24244461df40,0x22b02df848420e,0x1f3550b1feb53588,0x52205121500503b,0x61df20e053e00b05,0x95df3e28824b5df7,0xf820b80e26280e27,0xb9b0e0800282c02d,0x25d1dfe75df05009,0xf11dfd92df4b5df0,0x2c5df585e0b61df0,0x158855b5df5b41df,0xe155080e50e2512,0x356855650b80e565,0x2058856b5df36af,0x50e1500b80e50e25,0xdf2b56855650b850,0x121588f31df55561,0x6558655080e52252,0x1f056855860e5885,0x215885041df9b50b,0x3500b80e52252251,0x3cf655865585050e,0x859af9b521c9b268,0xbf22085df568863e,0xe92df6288282825a,0xe863cf6586580b8,0x1e3251215383e386,0xe3030562e365650,0x305602e325121538,0x5441df3c5df5560e,0x65650155e1141df5,0xf53541df355651e1,0x4e10101155af8b5d,0xe165651505600b15,0x3e15341df7b5df51,0x6510b7e101e16886,0xdf2e024c4c21e165,0x6521dfcb5df6683,0x624c21e0c85df4e,0x5e016f5e]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_7:=[[w0,w1,w2,w23,w5,w3],[w0,w1,w2,w126,w5,w3],[w0,w1,w2,w237,w3],[w0,w1,w2,w62,w144,w3],[w0,w1,w2,w62,w3],[w0,w1,w2,w238,w3],[w0,w1,w2,w288,w3],[w0,w1,w2,w504,w3],[w0,w1,w2,w239,w3],[w0,w1,w2,w5,w505],[w0,w1,w2,w5,w289,w3],[w0,w1,w2,w5,w26,w3,w16],[w0,w1,w2,w5,w355,w3],[w0,w1,w2,w5,w242],[w0,w1,w2,w5,w48],[w0,w1,w2,w5,w67],[w0,w1,w2,w5,w198],[w0,w1,w2,w5,w217],[w0,w1,w2,w5,w218],[w0,w1,w2,w5,w159],[w0,w1,w2,w290,w3],[w0,w1,w2,w822,w3],[w0,w1,w2,w241,w3],[w0,w1,w195,w5,w3],[w0,w1,w136,w5,w3],[w0,w1,w93,w5,w3],[w0,w1,w157,w5,w3],[w0,w1,w175,w5,w3],[w0,w277,w2,w5,w3],[w0,w21,w2,w5,w3],[w707,w1,w2,w5,w3],[w458,w1,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6_7 : LevelN true s13_T 6 s13_d_6_7 := levelStep_fast (nl := 1370) (nx := s13_x_5) (decHints s13_P 651 [0xdb5df60030af3660,0x624c21215066d2f,0x3569e016f64e062e,0x121206f1f6003b1f,0x521c9b2de060c5df,0x82500568861e8500,0x5005f92df6288282,0x550e088600500500,0x3312121e49bb25df,0x1e100e4101cc0505,0x7e10011e41e15005,0x1e10011040400100,0xee168863e152b2b5,0xb2b55e1656510110,0x110be168863e152,0x1e33e11e35e16565,0x55e1656510110ee1,0xbe168861e152b2b,0x8867e05e16565011,0x63e3ae01e15e0106,0xb6ae064c5df12120,0xf1ba5df895df2e00,0x84c5df08b5df4b5d,0x131c320e0106c5df,0x1e87e01e1de03e10,0xe01e18e0995df010,0xdf01e87e021c1c28,0x82828e0a95df0e85,0x50c0c51e15e081e0,0x56510bce168863e1,0x3df0c0c225df5e16,0x4d3df10c3df3e158,0x31e11e810bce11e8,0xdf22195df25e386e,0x20e38282828224c1,0xdf55e386e33e8288,0x2828255c1df22295,0x68868656850e3628,0xb85df1e382e386e3,0x1c6c1dfcbcb395df,0x87e01e17e80e35e8,0x1e18e01e15e0101e,0x7e10011e41e13003,0x1e10011040400100,0x1e15e01068867e0,0x7e00d1c1c605df8e,0x1e85e0c95df01e8,0xcfbf45df7e01e1be,0xe1be01e15e010fb1,0x2fdbdb055df67e01,0x100fe03e15e0106e,0x18e030101e87e01e,0x55df67e01e1be01e,0xfe03e15e01060e81,0xe8255df67e01e100,0x1e1ce03e15e01060,0x44f1c1c355df67e0,0x1e1ce03e15e0106,0x8e02e16e0101e37e,0xe15e0103e37e01e1,0x88e01]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ (s13_d_6_2 ++ s13_d_6_3)) ++ ((s13_d_6_4 ++ s13_d_6_5) ++ (s13_d_6_6 ++ s13_d_6_7)))
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 s13_l_6_1) (LevelN_append s13_l_6_2 s13_l_6_3)) (LevelN_append (LevelN_append s13_l_6_4 s13_l_6_5) (LevelN_append s13_l_6_6 s13_l_6_7)))
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_6 : 1824 = s13_d_6.length := by decide +kernel
def s13_d_7_0:=[[w357,w4,w13,w0,w1,w2,w3],[w358,w4,w15,w0,w1,w2,w3],[w27,w9,w0,w1,w2,w3],[w27,w17,w4,w0,w1,w2,w3],[w27,w8,w4,w0,w1,w2,w3],[w27,w18,w4,w0,w1,w2],[w27,w20,w4,w0,w1,w2],[w27,w57,w4,w0,w1,w2],[w27,w4,w13,w0,w1,w2,w3],[w27,w4,w15,w0,w1,w2,w3],[w27,w4,w0,w6,w1,w2,w3],[w27,w0,w1,w2,w5,w3],[w244,w4,w0,w6,w1,w2,w3],[w24,w9,w0,w1,w2,w3],[w24,w17,w4,w0,w1,w2,w3],[w24,w8,w4,w0,w1,w2,w3],[w24,w18,w4,w0,w1,w2],[w24,w22,w4,w0,w2,w3],[w24,w20,w4,w0,w1,w2],[w24,w42,w4,w0,w1,w2,w3],[w24,w43,w4,w0,w1,w2,w3],[w24,w57,w4,w0,w1,w2],[w24,w4,w13,w0,w1,w2,w3],[w24,w4,w15,w0,w1,w2,w3],[w24,w4,w0,w6,w1,w2,w3],[w24,w4,w0,w6,w2,w3],[w24,w4,w0,w1,w2,w26,w3],[w24,w0,w1,w2,w5,w3],[w65,w9,w0,w1,w2,w3],[w65,w17,w4,w0,w1,w2,w3],[w65,w8,w4,w0,w1,w2,w3],[w65,w18,w4,w0,w1,w2],[w65,w20,w4,w0,w1,w2],[w65,w42,w4,w0,w1,w2,w3],[w65,w43,w4,w0,w1,w2,w3],[w65,w57,w4,w0,w1,w2],[w65,w4,w13,w0,w1,w2,w3],[w65,w4,w15,w0,w1,w2,w3],[w65,w4,w0,w6,w1,w2,w3],[w65,w4,w0,w1,w2,w26,w3],[w65,w0,w1,w2,w5,w3],[w53,w0,w1,w2,w5,w3],[w514,w4,w0,w1,w2,w3],[w515,w4,w0,w1,w2,w3],[w360,w4,w0,w1,w2,w3],[w360,w0,w1,w2,w5,w3],[w176,w4,w0,w1,w2,w3],[w176,w0,w1,w2,w5,w3],[w294,w4,w0,w1,w2,w3],[w294,w0,w1,w2,w5,w3],[w9,w17,w0,w1,w2,w3],[w9,w8,w0,w1,w2,w3],[w9,w18,w0,w1,w2,w3],[w9,w33,w0,w1,w2,w3],[w9,w22,w0,w1,w2,w3],[w9,w20,w0,w1,w2,w3],[w9,w13,w0,w1,w2,w3],[w9,w15,w0,w1,w2,w3],[w9,w11,w0,w1,w2,w3],[w9,w0,w6,w1,w2,w3],[w9,w0,w28,w1,w2,w3],[w9,w0,w1,w14,w2,w3],[w9,w0,w1,w2,w41,w3],[w9,w0,w1,w2,w3,w16],[w9,w0,w1,w2,w3,w49],[w145,w0,w1,w14,w2,w3],[w245,w4,w13,w0,w1,w2,w3],[w245,w4,w0,w1,w2,w3],[w527,w4,w0,w1,w2,w3],[w17,w33,w4,w0,w1,w2,w3],[w17,w22,w4,w0,w1,w2,w3],[w17,w20,w4,w0,w1,w2,w3],[w17,w43,w4,w1,w2,w3],[w17,w4,w13,w0,w1,w2,w3],[w17,w4,w15,w0,w1,w2,w3],[w17,w4,w15,w1,w2,w3],[w17,w4,w11,w0,w1,w2,w3],[w17,w4,w0,w6,w1,w2,w3],[w17,w4,w0,w77,w1,w2,w3],[w17,w4,w0,w28,w1,w2,w3],[w17,w4,w0,w1,w174,w2,w3],[w17,w4,w0,w1,w14,w2,w3],[w17,w4,w0,w1,w2,w126,w3],[w17,w4,w0,w1,w2,w3],[w17,w4,w0,w1,w2,w3,w291],[w17,w4,w0,w1,w2,w3,w16],[w17,w0,w1,w2,w5,w3],[w29,w4,w0,w1,w14,w2,w3],[w29,w4,w0,w1,w2,w3],[w220,w4,w0,w1,w2,w3],[w529,w4,w0,w1,w2,w3],[w8,w33,w4,w0,w1,w2,w3],[w8,w22,w4,w0,w1,w2,w3],[w8,w22,w4,w0,w1,w3],[w8,w22,w4,w0,w2,w3],[w8,w20,w4,w0,w1,w2,w3],[w8,w42,w4,w0,w1,w2,w3],[w8,w43,w4,w0,w1,w2,w3],[w8,w82,w4,w0,w1,w2,w3],[w8,w83,w4,w0,w1,w3],[w8,w4,w13,w0,w1,w2,w3],[w8,w4,w15,w0,w1,w2,w3],[w8,w4,w75,w0,w1,w2,w3],[w8,w4,w11,w0,w1,w2,w3],[w8,w4,w0,w102,w1,w2,w3],[w8,w4,w0,w6,w1,w2,w3],[w8,w4,w0,w6,w2,w3],[w8,w4,w0,w28,w1,w2,w3],[w8,w4,w0,w1,w88,w2,w3],[w8,w4,w0,w1,w14,w2,w3],[w8,w4,w0,w1,w2,w23],[w8,w4,w0,w1,w2,w23,w3],[w8,w4,w0,w1,w2,w3],[w8,w4,w0,w1,w2,w3,w48],[w8,w4,w0,w1,w2,w3,w112],[w8,w4,w0,w1,w2,w3,w16],[w8,w4,w0,w1,w2,w48],[w8,w4,w0,w1,w5,w3],[w8,w4,w0,w1,w41,w3],[w8,w0,w1,w2,w5,w3],[w8,w0,w1,w5,w3],[w46,w4,w0,w1,w14,w2,w3],[w46,w4,w0,w1,w2,w3],[w248,w4,w0,w1,w2,w3],[w297,w4,w0,w1,w2,w3],[w18,w33,w4,w0,w1,w2,w3],[w18,w22,w4,w0,w1,w2,w3],[w18,w42,w4,w0,w1,w2,w3],[w18,w43,w4,w0,w1,w2,w3],[w18,w4,w13,w0,w1,w2,w3],[w18,w4,w15,w0,w1,w2,w3],[w18,w4,w71,w0,w1,w2,w3],[w18,w4,w11,w0,w1,w2],[w18,w4,w0,w125,w1,w2,w3],[w18,w4,w0,w6,w1,w2,w3],[w18,w4,w0,w30,w1,w2,w3],[w18,w4,w0,w30,w2,w3],[w18,w4,w0,w28,w1,w2],[w18,w4,w0,w1,w21,w2,w3],[w18,w4,w0,w1,w88,w2,w3],[w18,w4,w0,w1,w14,w2],[w18,w4,w0,w1,w2,w3],[w18,w4,w0,w21,w2,w3],[w18,w0,w1,w2,w5,w3],[w113,w4,w0,w1,w2,w3],[w369,w4,w0,w1,w2,w3],[w121,w4,w0,w1,w2,w3],[w539,w4,w0,w1,w2,w3],[w540,w4,w0,w1,w2,w3],[w541,w4,w0,w1,w2,w3],[w84,w0,w6,w1,w2,w3],[w222,w4,w15,w0,w1,w2,w3],[w222,w4,w0,w1,w2,w3],[w373,w4,w0,w1,w2,w3],[w33,w42,w4,w1,w2,w3],[w33,w4,w13,w0,w1,w2,w3],[w33,w4,w13,w1,w2,w3],[w33,w4,w15,w0,w1,w2,w3],[w33,w4,w11,w0,w1,w2,w3],[w33,w4,w0,w6,w1,w2,w3],[w33,w4,w0,w1,w92,w2,w3],[w33,w4,w0,w1,w14,w2,w3],[w33,w4,w0,w1,w2,w136,w3],[w33,w4,w0,w1,w2,w3],[w33,w0,w1,w2,w5,w3],[w127,w4,w0,w1,w2,w3],[w19,w4,w0,w6,w1,w2,w3],[w19,w4,w0,w1,w2,w3],[w551,w4,w0,w1,w2,w3],[w223,w4,w0,w1,w2,w3],[w22,w42,w4,w0,w1,w2,w3],[w22,w43,w4,w0,w1,w2,w3],[w22,w82,w4,w0,w1,w2,w3],[w22,w63,w4,w0,w2,w3],[w22,w261,w0,w1,w2,w3],[w22,w4,w13,w0,w1,w2,w3],[w22,w4,w70,w0,w1,w2,w3],[w22,w4,w15,w0,w1,w2,w3],[w22,w4,w11,w0,w1,w2,w3],[w22,w4,w0,w187,w1,w2,w3],[w22,w4,w0,w6,w1,w2,w3],[w22,w4,w0,w6,w1,w3],[w22,w4,w0,w1,w40,w2],[w22,w4,w0,w1,w14,w2,w3],[w22,w4,w0,w1,w2,w26,w3],[w22,w4,w0,w1,w2,w3],[w22,w4,w0,w1,w2,w67],[w22,w4,w0,w60,w2,w3],[w22,w4,w0,w2,w41,w3],[w22,w4,w0,w2,w3,w16],[w22,w74,w0,w1,w2,w3],[w22,w0,w1,w2,w5,w3],[w105,w4,w0,w1,w2,w3],[w56,w4,w0,w1,w2,w3],[w56,w0,w1,w2,w5,w3],[w555,w4,w0,w1,w2,w3],[w20,w42,w4,w0,w1,w2,w3],[w20,w43,w4,w0,w1,w2,w3],[w20,w4,w13,w0,w1,w2,w3],[w20,w4,w133,w0,w1,w2,w3],[w20,w4,w15,w0,w1,w2,w3],[w20,w4,w11,w0,w1,w2],[w20,w4,w0,w272,w1,w2,w3],[w20,w4,w0,w6,w1,w2,w3],[w20,w4,w0,w76,w1,w2,w3],[w20,w4,w0,w28,w1,w2],[w20,w4,w0,w1,w14,w2],[w20,w4,w0,w1,w2,w93,w3],[w20,w4,w0,w1,w2,w26,w3],[w20,w4,w0,w1,w2,w3],[w20,w0,w1,w2,w5,w3],[w147,w4,w0,w1,w2,w3],[w556,w4,w0,w1,w2,w3],[w202,w4,w0,w1,w2,w3],[w35,w4,w0,w6,w1,w2,w3],[w35,w4,w0,w1,w2,w3],[w122,w11,w0,w1,w2,w3],[w130,w15,w0,w1,w2,w3],[w116,w13,w0,w1,w2,w3],[w178,w4,w0,w6,w1,w2,w3],[w42,w4,w0,w6,w1,w2,w3],[w42,w4,w0,w28,w1,w2,w3],[w42,w4,w0,w1,w14,w2,w3],[w42,w4,w0,w1,w2,w41,w3],[w42,w4,w0,w1,w2,w3,w16],[w42,w4,w0,w1,w2,w3,w49],[w42,w0,w1,w2,w5,w3],[w38,w4,w11,w0,w1,w2,w3],[w38,w4,w0,w1,w2,w3],[w34,w4,w15,w0,w1,w2,w3],[w34,w4,w0,w1,w2,w3],[w43,w4,w0,w6,w1,w2,w3],[w43,w4,w0,w28,w1,w2,w3],[w43,w4,w0,w1,w14,w2,w3],[w43,w4,w0,w1,w2,w41,w3],[w43,w4,w0,w1,w2,w3,w16],[w43,w4,w0,w1,w2,w3,w49],[w43,w0,w1,w2,w5,w3],[w31,w4,w11,w0,w1,w2,w3],[w31,w4,w0,w1,w2,w3],[w10,w4,w1,w2,w5,w3],[w10,w4,w1,w2,w3],[w10,w0,w1,w2,w5,w3],[w10,w1,w2,w5,w3],[w586,w4,w0,w1,w2,w41,w3],[w82,w4,w0,w6,w1,w2,w3],[w82,w4,w0,w1,w2,w41,w3],[w82,w0,w1,w2,w5,w3],[w73,w4,w15,w0,w1,w2,w3],[w73,w4,w0,w1,w2,w3],[w37,w4,w13,w0,w1,w2,w3],[w37,w4,w0,w1,w2,w3],[w68,w4,w13,w0,w1,w2,w3],[w68,w4,w0,w1,w2,w3],[w422,w4,w13,w0,w1,w2,w3],[w422,w4,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 1824) (nx := s13_x_6) (decHints s13_P 13692 [0x24223321366df123,0xe25e4df22fd4dfa,0x2728e4df0e26f4df,0x724b70e20b20b828,0x504e27d1f72995e2,0xa54553055466df2b,0x255845df255c25df,0x8565b35df55235df,0x3b55b5fa50b50b85,0x2f65991e52525a56,0x302e30355220e5aa,0xb8c31df0b0b830b,0xf0b0800b0b83af0b,0x2e30bce38ce3a41d,0x80b80bab90fab21f,0x40f0b80b80ba0f0b,0x30e049a9c3faa009,0xf81dfa091dfa3a03,0xe3d91df4bfa0e0aa,0xe9a43312f77a3a3,0xa0e3a0e370f64f4a,0x7009cb3b60f3b0e3,0xe07979342df8d1df,0x2df172602df70110,0x772002b12df27192,0x740e7f0fa33a3883,0xf31fdbc0f4b0f0e9,0x7fb7711f7db90f41,0x9362df99cb3e7f0f,0x2e9f82df2e90e41e,0x39c40b84884492df,0x7484f734f7451f34,0xb80b80b0e924fe5f,0x840f0be1f80b8770,0x9ccbcbb2f9c7714f,0xe41e97997cb761f,0x4874343df2e972e9,0x54f740e973437477,0xf80b1e780b80b774,0x7c01f1e78a0f0bf5,0xe301e31e77c60f,0x94df2e948f2e90e4,0x874774334334393a,0x1f8e387e38840b84,0xfa79293113711f78,0xf17237424119305d,0x4df25e4df2717f4d,0x394f1e38a1e3279e,0x7471fa74fa0e370e,0xe37373302f4a0e9,0xfaa959033014f0e7,0x5df23a454009355d,0xf5a0345df0a52a33,0x3a4f3e38a1e3b35d,0xe9a433e2f77a3a0e,0x3b0e3a3a3344f4a0,0x59670110b2f3b01f,0x7979cf5dfdc5df79,0x77500521129c5df5,0xb1b783c2f3806f83,0x81f71b21f22ff2f1,0x40e7f0f75b773a3a,0xf0f77f1f4d2f0e97,0x6df8861f0e73c0e7,0xe8547df81810e8be,0x867df8808787df01,0xe3880800e8967df,0x8370f3a4f31c394f,0x2ff2f81e30e83838,0x5f6e81c41f31f1c2,0x1503e8e1f2e80e3f,0xdf5b552c051566df,0x5295df195df55266,0x5d5df550d5df2545,0x4b2750b50b858575,0x553b03f5675513f5,0x20e52dcf75991e52,0xb20b0b0255223c7,0x1af0b3230b0b200b,0x51df00b20b21d0b2,0x941df841df0b2023,0xe80b20e0b23e0b8,0x2abab20b0b80b80b,0x2f20b880b291fdd2,0xf0b0b80b223f0e23,0x9a1f0b20b820b16,0xe03b93b9cbf3b3b0,0xfa3b0e33ba02b2b0,0xb91df003ba5f3bfa,0x13b0e20b110b3b3b,0x49946c3becf23b17,0x3b3b2ccf3b91f20f,0x3bb4f3b3b26f36f2,0x29352df220090c3b,0x2df2fb20110e049,0x11f12df220e01e2e,0x13c223b23d20b112,0xf21eb0df420e9241,0x22711221120e1268,0xf6e99a2df462df99,0x4392df2e90e4b82d,0x7478f488f40b1418,0xe942f214b8f152f,0xb43f82277280b80b,0x220c0c227722a1f0,0x1e12772c4f0e233f,0x172e120202272727,0x7177413c72717171,0x21d0f1d0f0c0df47,0x117123fd0f0b0df1,0x721e7226f56f2117,0xe1053df191c4f727,0xf2e9141b33df2e91,0x16fce1fcfce1243d,0x1e12b4f1b0df22e1,0x4349290c3df22339,0x93df3d20e3223113,0x3e2110b112113e29,0x12112276f420e924,0xf22339227110e217,0x2022b0332929b04d,0x20af3df025223d33,0xb2181225c26f3df5,0xe9240e21126c20b0,0xf223ddd8b0df420,0x1912263e23b22dd5,0x41694df2e900e101,0xe10bce1994df2e91,0xccfdd6b0df2e10bc,0x92931131e166f1dd,0xa20e322424339332,0xb8212113e2fd4df,0x243e21e10e2710b2,0x1e21175b0df420e9,0xf22959022b022711,0x32925df52929555d,0xb82123b2500522a3,0xdf3b22b5f3b10b20,0xe9240e21123b26b0,0x102265e23b98f420,0x22959e85df25b201,0x25224540094f5df,0x2115d5df520dd5df,0xf21277210b20b821,0x277223b3d20e1263,0x3b0df420e924110e,0xe2713c712721221,0x23c23c24b2b22b4b,0x2028f5dfcc5df3c2,0x3c3c73c20203c224,0x3c0df4b21b4b1b4b,0xdf62f1b1b2246f4b,0x73c761b232f4b5c0,0x86f2253fa8f266f6,0x3c7427726776236f,0x3f623c7242b0df62,0x6c0e36c6c02b2b03,0x6c6cec6c095df3d,0xc9e36dfd36df6c0e,0x6df3d6c009006c96,0x10bdd6c0df5c6c65,0xf0e23b23bdd6c10b,0x121db0df3d256f86,0x3b6c1b0df6c6c73d,0x32388249940c0c3b,0x282147df823f6df8,0x8010182667df2020,0xf6c0df221120e18,0x62f63f23e8118822,0xb0df168f215c0df,0x80b881e18280e181,0xb11811843f82882,0xb3530b0b5061df0e,0xb54af20b5b21df0,0xb00b1e0cc0b52af2,0xb808800b200b0b00,0x650052abab20b600,0xdf620b825005688,0x1df03b0b1e00b57c,0xba33a1e02b02b0bc,0x3be81df3b191df3,0x3e04090e0207055e,0x20e03b8c0df3b03b,0xb21e02b020952df0,0xb5e022112d02df2f,0x3f400991e0503b0e,0x20022e09c0df007,0x900ba2df091e00e2,0x995a82df959950e0,0xf8f7be040e82df95,0xf7995e0277203fe0,0x72e9a33df8e9153d,0x40e97474774871e4,0x2277280b80b20407,0x277227c0df0bc8f8,0x23352e28c0df96f2,0xf120e329257c3df2,0x122eb33233217a3d,0xe2e93df2215a3df,0x9245005227202807,0x2722eb722e8f420e,0x955914df5533573e,0x3055df3df2b50434,0x525fe3dfeb50e355,0xb0558850e0552,0xdf4559954552525,0x2503b0562b55000d,0x30900e92e060050e,0x794df2e9594df2e9,0x87477484840e90e4,0x8008070808061e04,0x66006eb7772f00b0,0x53321666df123700,0xdf22925505df2292,0x8071e2112a3327d4,0x27272f70e20b2082,0xc0df420e92450052,0x5766df2b5075e27e,0x5454335335955305,0x52525c25dfa50e35,0x550050b508580e05,0x599545525250062b,0x5225003bdc0df45,0x52c051866df15060,0x5df55955d85df55b,0x2e5df155454115ff,0x8580e0550d5df251,0x75509f51b2750b50,0x455005a6f53beb56,0xc725002d8f455995,0x1e02b02b07005223,0xf6ca16df6ceb33eb,0x556df06c06c916d,0x20a6f050e03b7e,0x9040e06c0096f6c7,0x2852f6df83538850,0xe8bcf85447df2151,0x521c1c20e0277df0,0x9f56886880088500,0x882800259c0df000,0x681e08580b0c8f62,0xf6df83830e800800,0xe088347df81e1881,0x1119f0e00e8bcf81,0xd0df00cd0df7d0df,0xe8d4f8b6f8080888,0xdf00ed0dfdd0df1,0xb0118118100116d,0x7e081e0880080088,0x40e093e0100475df,0xe01e71e01e100fe0,0x575df0e03ce01e11,0xfe042e0066df100,0x11e0471e41e01e10,0x10e010e08d38e03e,0xe1ee010040e093e0,0x3e01e11e01e31e01,0xe010e01d6dfbc6df,0xe180e083e030e010,0x15e0103838036e01,0x75df1e03300fe01e,0xe0994e0100175df0,0xe1ae013e0056df41,0x5e01e13e01e81e01,0xdf5d6df1e0e87df3,0xe0a87df0e01006d6,0x977df81e0d77df84,0xe0df0101e87e01e1,0x3300fe01e1017e02,0x1e0f65dfe65df1e0,0xe06df11e0c56df1,0x1e01e10e01de042e,0xf37e03e11e0481e4,0xd6df2d6df1e0f87d,0xdf11e0c87df11e03,0x182e0b87df0e0b37,0x1060e829f67e01e,0x30dfe08ce03e15e,0x631df0e0e31df0e,0x1e3e41df0e00b3e,0xf4e0df2e01e3032e,0xe0df039f91fe4fd6,0xe036e05cf07fe07,0xdf0b4e02c00521df,0xb26afd41df1e0151,0xffbee0df1e0259ff,0x9f20ce0df2e0fb90,0xe0310fe0de0df26,0x1df141df1e0421df,0x431df331df1e045,0xd1f0df0d89fcc2e,0xb0b5f0df61e099f0,0xbe6f679f2e0640f0,0xe3010b3e06a1f0b0,0xe30e1331313e3100,0xdf7f0df13313f6f4,0xf15afbf0df010df0,0x1dfab0b10bab8f0d,0x1af0df9e31f6f334,0xbabf4f1ab1ab159f,0xf803df2d2d1f0dfa,0x202d107b07b0a53d,0xf12d602dab01102d,0xdf201df3137b7f0d,0x5f12c25f50e0f11,0xa9f60b175f0b35f6,0xf52112f31df041df,0x6ab7b654e0df0015,0xf120ce0df0e025f5,0x50601df5123f207,0xbbd100bbdbd0179f,0xdbd1bd10bac0bac0,0xf1bd60bbd0b60e1b,0x11dfc9f313ac8f0d,0xf6010605f10b0b1e,0xc11b9f1d17f6531d,0xb0b83f6639fac6a,0x17f61de0df166a0f,0x66d9f60b16f0b0b1,0xff86df330367c0df,0xe3d96dfde3036a6d,0x2020245f21e3f6f4,0xbb11dfe9f2611df,0x1e3811df711df0b2,0xf2c11df2e27e3f6f,0xb6df3389f2f9f2b9,0x3303003008d6df0,0xe03303308cf3033,0x7f0df5441df245f5,0x6021df50e3311df2,0x301e3511df60b50b,0xf50321df053e30e0,0x50121df56255f215,0x6dfdd6df330399f0,0xb4e3be6dfde303ef,0x541df721dfe9f630,0x211df111df8f0df6,0x411df60606021df6,0xee0df27f6330bce3,0xf6683f60b65f0b66,0xb05b05f0df66a21d,0xc37dfc17df2c4b5,0xcf9cf2c02c202c4b,0x5b45f52c602c2c0a,0x5b235001dfff0df3,0x21f5b650052af0df,0xb637f52d25f50e06,0x131df0011df60b50,0x1df031df225f50e0,0xb1d0b0505632f223,0x21d200b1d4b021d0,0x147df0e1d20b1d4b,0xabe9f21d60b1d0b6,0x2abab232ef0dfab3,0xb260b0b62d6fcd2,0x901df2020237f20b,0x731df0b1e2bd17f6,0x6247f6217f60b20b,0x20cccc09b09b0e6f,0xc0277dff57df0ecc,0x9b2cc60cc0b0bcfc,0x49f39b021df52f4f,0xf00121df535ae0df,0x237f560b0b657e0d,0x505f50f0df2051df,0xb2601df50741df0,0xb0b5d9f62641df,0x21120bfe00b50b2e,0x32e00af2e0321df0,0x131df06dabab27f,0x41df1e0121202d3e,0xb0e0f41df2e07,0xb0e10b0b10b12e0b,0xb010b100e0b80b80,0xc55ffc11c11df0b0,0xe0b8865f0bfce4ff,0xdf30b0b131d21df0,0x7f169f1231df031,0x10b10b80b731df0b,0xe0b88641df0b0bbd,0xb800b0b101b41df0,0xdababf9f09fe00b0,0x60b88a21df61e09,0x47f61e032e0e21df,0xdf2e0b31df060b88,0x9b000b5e00b00f01,0x77df4cc420cc09b0,0x40cc400cc0bcf004,0xf430e42a51df9b24,0xc51df4e450054485,0x48af445005447af4,0xf123000e42e00b2e,0xdfa27d223321966d,0xdf71e24e4df22dd4,0x24b0ee4df3b222f4,0x22001e2a1e20202b,0x2e00e2a3b23b29af,0xf55df0032e0a66df,0x41e0994e0606df00,0x2afb200fe0e46df,0xf23b21e03ba3ba1e,0x32e0b66df6e0161d,0xd56df11e0355df00,0x2e0c06dfb06df1e0,0x41e09ca9ca00fe04,0xfaa012e01e41e01e,0x3a311311a0a07f2d,0x3c2df2c2dfa0e1aa,0xa0e3a03303b77a33,0xa791df691dfa0e0a,0xa0e3a3b61df3ba3b,0xd53df903df03a0e3,0xb06070e0201052e0,0x1df00a33a1e02b02,0x1df3baafc61df0d6,0xdf591dfe61df3b1a,0x7b004e0df3e0491,0x26f071df0e0d61df,0x3df133dfc71df010,0xb11baf0361df0f5,0x3df11161df660b11,0xf0e9871df47c7cd3,0xa33a02b2b044671d,0x7f1bf00c61df3b3b,0xc7c639f971dfa5f5,0xb4f3b57f60fcaf67,0x4df3008c0dfdaf3b,0x301e30e0301fe045,0x6293f200fe03e30,0xe05dfaa02031131e,0xf4df1a2327d2a010,0x3b77a334e4df2a18,0xa35bf0e30302ba30,0x5f381dfa0e0aa0e3,0xe323a0e33ba3ba9,0x3b030020435df2e0,0x891dfa7e02ba0060,0xa323ba3ba30377fa,0x335e03a3a3030e03,0x50302525ee02bae0,0xe31e0623b21e0656,0xa3a44a09099a0401,0x4a0e9a433185df77,0xa1df0e30302ba304,0x1dfa991dfa3a0e33,0xe3eaf87fa0e0aae7,0xb3bcaf3b3a2e3aa0,0x416dfec5df052e08,0x2b2b006070e02010,0x3a3a004a1df5e0,0x3b97f0d61df0e05b,0xfd61df0e0d71df3b,0xf023e00bf36f881d,0x3e0406df0e01406d,0x3a5e0506df0706df,0x3b2bf4e05b00aa3a,0x10b3b3b00b71df3b,0x70773bf040220b1,0x994ecec2112442bf,0xfd6f5a1df2b02b04,0xb2ecec23a3ae3fe3,0x57f171df0097f3b3,0xbbb57f3b3ba3f67f,0x6df3e0435df2e0b,0x70e0606df406df04,0x3a30ea5e0c16df0,0x1df1e03b3b2e07b0,0x7052e0baf3b3b29,0x90e0556df636df02,0x7e0df5e02b2b0040,0xdf97f09b003a3a00,0xbfc61dfa61df0a1,0x3b2e03bdafa91df0,0x506df0c16df063e0,0x3bae03b0e093b0e0,0xaf3b3b2bfaa3a3a0,0xe0300fe0671df3bb,0xe093e0606df0e010,0x3032e01e300fe040,0x67f3b3ba5f1e01e,0xb5e0706df0703b6e,0xa30ea03b7e043b03,0xb3bd81df871df3b3,0xb0b110b5e0a71df3,0x6df906df3b0e11e3,0xf43b0e93b45c3ba0,0xb010113b03b0c46d,0xe4f6a1dfd46df3b3,0xb3b93f0e3b2b02b0,0xf071df881df3a3a3,0xa91df3b67f0e3ba3,0xb0f91df3be91df3b,0xe08cf003b3b03b03,0xe08be0937df0e010,0x3b61df35bf177df0,0x70f33a1df4e032e0,0xf5a1df5e04a1df03,0x89e0971df20f6a1d,0x5005349b27724408,0x49babf4eb1df1e40,0x4c7f49f6c1df485f,0xc1df0e4550e49b1e,0x443b44bb1df46bf0,0x1df0a0e4cb1dfc1f,0x61dfa0e409b1a14b,0xdf7b1df1a18b1df4,0x9db1df0a09b9a206,0xba9b9ba443a33b04,0xf9b1b1df9b9b1df9,0x48bfae0df9bbbfb3,0x9ba9bf43b3c1df3b,0xbf9ba9b5b1dfa9ba,0x1df6b1df44a3b447,0x4c1df3b4b7fa7f1c,0x5c1df3b4fa1df43b,0xe037e030e0c1f43b,0xe0106df0e010e030,0xe02b0032e040e093,0x130e02b3e05d1df4,0xd1df12e02e32e031,0xf0e03ce0fbf01813,0x8f5df4f5df00165d,0x7200fe0346df42e0,0xe01e41e01e41e027,0xa1e1003df1dd1df1,0xdf2e70e19d1dfa33,0x12101104c2df7ad1,0x159f0e171712000e,0xf100e19d1df1fb0e,0x213df07b2e0263d,0x10c13df700771e01,0x202df1fb11e02b0,0xdf711622df711010,0x20ce0df0014e0c12,0x20e0d7f012002211,0xdf1ae1df10202121,0x1fd1df00cf2e0363,0x103e1df707701d7f,0xe02e1011a22df0e,0xe1010101010103e1,0xdfa03df001e11e72,0xb3e0023df7de0463,0xed1df11e1df10e02,0xdf715e1df710d7f0,0xf1e0677600fe04e1,0x1df1e1673df1ce1d,0x40e16933df7c7c16,0xfb10110442cf0e97,0xe1212000e1102df1,0x671cfe7f11de0df0,0xed3df220302273e1,0x20e3223110e32020,0xdf7221122893dffb,0xa3df1a3df223a3,0x2df220e01e211011,0x12df22722df72241,0x212ee1df21512df6,0xdf20e7f221121fb1,0xf1e050fb032e0554,0x7f3df6008f3df50,0x7220221123e02b02,0x12df312df22822df,0x22e0200fe1df1e02,0x4df3bbf1df040200,0x3b388344fb03b065,0xe96f1df477663b33,0x12770110445f1df0,0xffb602dffb200221,0x7767fb70efb4cf08,0x15e05cf6e01ce06,0xfbdbdbff1df1e1ee,0x3033202031131e1,0xdd4dfa20e3227d22,0xdf223f4df7221122,0x202b210be4dfce4,0x1e20e12b22df211,0xf1df272df1df220e,0x211221002df1fbe,0xe050a030795df22e,0xe35df600f35df3b1,0x1e0c22df5e02b200,0xe0cf1df272022112,0xe03fb3e02020020,0xf3b1e0a55df1e0fb,0xd55dfe55df00065d,0x21121e0d22df5e0,0x22af1df77402df1e,0x4038830fd1df1e0,0x895df975df112df,0x33a44402df0fd0df,0xdf0e9702df47766a,0xf02b032df1044502,0x132df902df10de1d,0xcff1dfee0df232df,0xa02df22112778c8,0x70efbf7f20f1df0e,0xb1cf802df6776fb7,0xf55dffb0fb7e08b8,0xc95dfb95df1e05b0,0xf5e0995dfa95df00,0x211200221e0332d,0xcf00fb77012df1e,0x100a55df05b3e0,0x7d5df6008d5df7,0xfb200432df7e02b2,0xd1df812df22cd1df,0xe0be1df27210129,0x9e062a12df2d7f01,0x7e0ee5df3c3e032c,0xdf55e0532df4e02b,0x2df61e05bd1df712,0x65650d7f06f0f91,0xb55df2ec20b1121e,0x1122442090992040,0xdf2110104420e924,0x2e2727720e12732,0x212712112117220e,0x1812dffb33fb1e12,0x2e711036df1d12df,0xe1010436df7e12df,0x1211002df1fb1fb1,0x1002170e1812df0e,0xc55df09b2e01717,0x2004400991e07205,0xfb21e0832df3e02b,0xe202001212022a7f,0xe0995df9e022e00,0xf2e07d5df00d55df,0x5e0a32df9e09546d,0xf1e02ad1dfe12df2,0xdf561df122df302d,0x2df203e1df2e02f1,0xf0a95df6e02cf232,0xf71e0970e060e55d,0xf7e0b32df2e0546d,0x502dffbb1ffb402d,0x7005f1dfb0f222df,0x2cf2322df212120,0xc00f55df0e0303fe,0x346df41e0994e02,0xf1e021125e05cf9e,0x212012e0fb77602d,0x3c703b0b95df6e01,0xdf00470546df76e0,0x1df77702df7e0e32,0x20700fb77b02df6f,0x3b38837e01212727,0xe9740e7912df3b33,0x7070646df4222df0,0x846df7422df03033,0xdbfbf32df932dfdb,0x12df7fb0e7fb1010,0x22df7212120e79,0xb5c5c3b1e1770702,0xe974113c1a12df3,0x522df746df4322df,0x10169f0e1946df1,0xfb11f02df7802df1,0xe21e171e1a12df,0xf0e0c95df8e01201,0xee5df8d5df00065d,0x9e0346df546df2e0,0xf1e027725e0042df,0x72e09f1df77c02d,0x35e01ae034e07272,0x10e010e010e016e0,0x2df3e02e10e013e0,0x1e1013e0fbdbdb90,0x1e106fe030e01be0,0x34e01e10101e71e0,0xce09cf00eb6df0e0,0xdf077df1e0e77df8,0x2e0c22df02112f67,0x2df132df3e0fe1df,0xf0432df008f31f93,0x12124e010e0532d,0x9c0df0e0832df1e,0x2dfd22df0332df4e,0xc0e030acf532df43,0x2df0042dfe32df0b,0xdf11b22dfa32dfb3,0xf00f22dfe22dfee1,0x32df232df4f1df3c,0x100632df14cf41ff,0xf168f1732df6e1df,0x2028006d0df0c32d,0x514244755df29b,0xdf4f42df2e494205,0x42df2247af44b752,0x421e46bf152df44d,0x42df4421e424550e,0x204b1214b020e424,0x2df323a42df461df,0x202920e4855df94,0xdf4921552df70492,0xb42df4b346df4e42,0x52df22772742df4b,0x7420f0df4b852df0,0x2772842df47452df,0x47742a61df252df2,0x44542df0e2c42df2,0x744642df42552df7,0x30e0442df42652df,0x11e0655df0e037e0,0xf41e0994e02c1e03,0x1e02b5e02b00146d,0xe04b114b5e0b52df,0x7013e0fb77a52df1,0x10e030e03ce0171,0xf9e040e093e02c0e,0xe32e031135e0062d,0xf52df0171712e02,0x103df7d62df012e,0x177a33a311311707,0xf771c2df7662df0e,0xe76cf707807762d,0x862df4470e974600,0x7562df79c771f0df,0x73df700e7762df0e,0x1100113df07b2e0b,0xb07050e0813df200,0x700682df79c71e02,0x79f3e04470e9740,0xe0c4f72720e07766,0xe3df9c872df03070,0x39c3110e39c09c08,0x16a3df1272df29c3,0x2277c93df2172df,0xc460066cf9c77088,0xc0d372df449c0e99,0x7270e29c9c79c79,0xf009c032e0164df6,0xf3df200cf3df4f3d,0x7763e02b06050e01,0x4460e96406882df,0x9c60e0600972df1e,0xf020311360e02260,0xf0815dfcd4df982d,0x3a9c4df2e72df0c6,0xf19f4df1382df2a3,0x8022773e4df2082d,0xf80f62df02b592df,0xdf69c9c7789f692d,0x72df6b72df0e0282,0xf9c779c49929442c,0x2e07270e214ff72d,0x35df00a0304a5df6,0xe0035df200945df6,0x60099f7e02b60050,0x995944506772df77,0xe02206b2f660e04,0xf2e09c0e039c2e06,0xf45df00455df155d,0x72df7e040e0055df,0x1f1e41e0672df77e,0x8f4451f0e4004945,0x34e4cb4df0e40e07,0x85df385df4e434e4,0xd8b9c8b3e493e4c,0x792df8b68c8b8c8b,0xdf2e494465f0df8b,0xf72dfa72df4e4472,0x668b8b69c562df9c,0x5df9c09c7e068b8b,0x8a5df7a5df0035,0xe040e06a5df5a5df,0x9c77782df49c0e49,0x88f44949c1e41e0,0x70e45df05b2e040e,0xc5df2003e5df1007,0x2df5e02b60050e0c,0x6066c62df9c60089,0x49959445070061f,0xe070e033f626270e,0x170f45df05a5df2,0xf7e043e05f5df71e,0x2df9cb62df9ce72d,0x72df662dfd82df08,0x49421e43e0e5f41,0x40e0442f421e41e,0x55df0e06a5df8e,0x42e0066df5f5df0,0xdfc82dfd72df00fe,0x4f1e41e0072dfa62,0x43e0442f1e41e042,0x414d16df6e41410e,0xbb91e414816df12e,0x227721e4e3fbbe3f,0x1e42e6fbb992dfbb,0x442bbbb22772482f,0xf2e01e2e62df4e49,0xdf74e0155df07a5d,0xdf40e04f5df705f5,0x2df77382df7e0026,0x3e0749c77482df27,0x71e41e0452f471e4,0xc339c311340e0494,0xf5df7d82df0e1779,0x7192df0101170707,0x707292df77f26df,0x79c0e79c0da92df8,0x70070092df63e79c,0xe7292df49979447,0x3e0f56df026dfae0,0xf292df26e04ae034,0x41e04c1f1e42762d,0x39e042e04442df1e,0x66df11e0355df0e0,0xe08f5df4f5df1e00,0xe09c776cf00fe042,0xe0491e41e0491e41,0x5df0e08a5df8e043,0xe08f5df5f5df0045,0x82df00fe0f56df42,0x4f1e41e0572df775,0x43e0452f1e41e043,0x11e0bb6df0e030e0,0x7df437df1e0d87df,0x2df692dfbcfae053,0xf2e0372df862dfa9,0xf88792df63e0972d,0x2df65e0892df06e1,0x36e086e0643f8899,0x11e0c45df0e037e0,0x5df0f5df1e0166df,0x2b0041e0334e01f,0xb92df96e0f92df8e,0xdf91e0c92df00d11,0xe92df912e01e9d92,0x30e039e093e01991,0x93e0fe5df0e010e0,0xe01e32e03ce040e0,0x1e91e01a2df04e32,0xb45df0e039e091e0,0xe02c1e0066df11e0,0x7a2df9e041e0994,0xf02a2df113a2df5e,0x1e95a2df91e04a2d,0x19916a2df9013e0,0xb10103e132e1093e,0x6e131e140e190e12,0xe11e75e15e36e13,0x25df0e130e1976df,0x1e1991e12b110e01,0x10101010c26df4,0x750052e101002b01,0x3e105053e100111e,0x10103e1025df0e13,0x2b66e12b9e14112b,0x471e47e1471e462b,0xf027df2c4b5b05b0,0xc002c202c4b0457d,0x2c02c02c0acf9cf2,0xf35b4b2df52c602c,0xdf5b2351b2df0b2d,0x6c2f5b650052fa2,0x5b2df52d2b2df50e,0x2df03b2df60b50b6,0xb2df22b2df50e07b,0x505646f28b2df6,0x7d553055c66df2b5,0x735df5525a05dfa5,0x835df655045df655,0xdfa19b2df57b1515,0x2df251155a0e5e50,0xe1010e5a6570e5ab,0x5df11301e1d66df0,0x1991e1526df2e1e0,0x7f0df9e1926df41e,0x755e11e75a7b56e1,0x1e1e66df0e10175,0x56df04e1305df113,0x1726df626df1101b,0x7ca6e18f0df9e141,0xdf3111e45e11e46a,0x5e17e31302fe1564,0x4df133e17272ae13,0x3e1332e1717121ae,0xc2dfa5c2dfa3133,0x7373a323130e11e7,0xe1bb2dfce1333e13,0x17272e2133e1f6f6,0xfaa151033072725e,0x50e327d5a001f55d,0xa735df5a0445df0a,0xdf3310e31a136a3b,0xb2dfa0e1aa3a37c2,0xe323b77a33eb2dfd,0x471919971412e3a3,0x97467585df70e374,0xf3310e31a134470e,0x7a0e177370e38c2d,0xb2dfa6c2dfacb2df,0xf0e73733a1e3733f,0x2d5df1210110562d,0x171715000e1036df,0xaf0df3e13fa2df2e,0x19d1df15b113a3a1,0x17119d1df111e70e,0xf0e10426df0e122e,0x2df2e17171e1426d,0x5b0e1bf0df1e13ca,0x7803e75e1aa3a3a1,0xdf536df714177220,0x9945005447171246,0x3a51df319c2df134,0x9b724c7f4fac2df1,0x62df1e717173a3a2,0xdf10110762df1e77,0xdf1426df003e1ae4,0xf0e17171526df426,0x3a30ea1fb4e1df0d,0x131102e1013e75e1,0x190e1526df10103e,0x15e3137e139e140e,0x4e1d96df111e75e,0xdfd47df1101887df,0xe182e10100e1e47,0x37c2df132e1f47df,0xc38c2df3e13b61df,0x1c1cac2df13ce131,0x71717071e1862df,0x700e7971717970e4,0xa44373714226df70,0xfdc2dfcd1e7aecec,0xbc2dfef0dfcdec2d,0xeca3e7cc2df40e74,0xe741e7447744eca,0x55011082f40e7474,0x7765001211035b5b,0x2df8f2df2f2df5b6,0xdf1b2df0b2df5bbf,0x2dfed2dfce2dfdd2,0xf0dfaf2df9f2dfae,0xb5b4e2df5a0e2dff,0x1df6655229d2df55,0xd2df5d2dfcd1dfbd,0xf8d2df3b3b8e2df6,0xdfbd1dfde2dfbe2d,0x2df0a53fee2df5d2,0x7d4e2dfa05b1a13e,0x6dffe2df1a15b0a,0x6df1f2df0a05b1a6,0xb5ba43b9a93b4a52,0xfd2df5b3f2df5ba5,0x1df5bcf2df18f5b,0xe2df3b3b5b1e2df0,0xd2df5ba5b5e2dfa2,0xd2df5ba5b6e2dfaa,0xd2df3ba3b7e2dfab,0xcd1df6f2df9e2dfc,0xdf3b3b0f2df6d2df,0x62df3b3b4f2df7d2,0x1310130e102e101c,0x190e1126df10103e,0x5e16e37e13be140e,0x1e1f66df0e1011e7,0xe1015df0e130e130,0xe1d16df411ff5df2,0x1df703df56e105f9,0x211e4145e11e45c6,0xe18a3df0e1584df,0x3df71120e17b1313,0x110110f93df7114a,0x3df7227722500512,0x1312123e1220e151,0xb50335151474df55,0x50e3553055ef3df2,0x3df61e500ee3df7b,0x50e1503f3df6559f,0x3df250e155002d0,0x413df655771e5f,0x26020507b00e522b,0x7171684df6714165,0x373377644df87344,0x4470e97460e73b3,0x3df260e17277011,0x3e70e67b7765005e,0x3e130100e12e0776,0xe170e11e0be12b,0x2101002b0100101,0x102027b77d03df20,0xdf0e130e1976df0e,0xdf71e12c110e07b4,0x10108b4df71e19b4,0x1002d0100110110,0x10e0111e750052e1,0x6df0e10505171e10,0x131ea5df2130e107,0x7114f4df71120e1a,0x1e12d200e106e4df,0xe17272500512112,0x1176df0e12120e12,0x7b0e137b17b4df0e,0xf05df711b05df3e1,0xdf3e1010c05df711,0x11e75005101e1201,0xb5071ed1df0e1551,0x3351513055276df2,0xdfa50e3557d55131,0x55145df61e500a05,0x12d501510535df6,0x550015f57b5522b0,0x6570e5c03df250e1,0x26020550013df07b,0x71413377376df873,0xa337447171fa5df6,0x16104470e97460e7,0x76766d03df712d60,0x5b03df260e1727,0x13df7760e761e765,0xe1476df0e160e73,0xe1e05df7b17b3e13,0xdf7111b5df7115b0,0x1e17b1e1010110b5,0xe11e75005110155,0x1576df110711e1df,0xe0b05df15b12c01,0x1d5df7119d5df711,0x125f55e12d500e10,0xf713df556d2df7b5,0x110175750e05d61d,0x6df1e1757521d7f0,0x2b2dfee132c7e167,0x155d2df613df58e1,0xe175751d7f11e71e,0x4df2e1776df3e171,0x5df0e10b5df0e18b,0xe11d5df11972e1c0,0x3df51e72e1a9f00f,0xf4e171e15e61dfa1,0x876df85057754e1d,0xd05df59b5cc055,0x5455445151955141,0x2d50151027445599,0x67601df5b50df551,0x5155b13df5b7f7b5,0xf7202051542df521,0xb00570e05522e13d,0xf007b337b1e02b02,0x416df0913df0713d,0x56df6cd13df703df,0x6dff16dfa13df6ca,0x500013df07b5e0e1,0x3df10020e0713df0,0x7060b13df0056ff1,0x1011976df0e10e0,0xe0e05df0e130e13,0x6df41e1991e12c11,0x1001101101010d1,0x1e750052e101002d,0x505171e1010e011,0x9b4df2e1a76df2e1,0xf05df0e11b5df0e1,0xd16df7119d5df2e1,0xfd13df56e135fbe1,0xe15e1df3e11e75aa,0x10100e1007575171,0x3e12b1131e11e01e,0x2b01001e12d0110,0x11e72b002b2e1010,0xe0707172e1010e01,0x130100101e10e010,0x1078e01e70afe03e,0xf1e100e144e13c9e,0xdf68e107f5e1066d,0x7313df76071dff13,0xe11e7e13df71e11e,0xf0e131e171101100,0xf2e1176df0e1476d,0x6df71e1676df576d,0x2dbe1776df71e1a7,0xb3e11e752b2b56e1,0xe130e17575171e12,0xcf9cf110e04a6df0,0x7df81e1c37df0e1a,0x1a47dfb47df1e1f7,0xc1c611001150051e,0x2e11e01010e01161,0x1050512d010b0df,0x7715b76df1770501,0x95705df735377530,0x49507711e4921502,0x23df050dfd16df47,0x52772123df050df3,0xf050df623df423df,0x2223df40e745901d,0x45171df523df5277,0x4720e74572275477,0x1004e62df4577447,0x30e101011976df0e,0x10110e0605df0e1,0x41e1991e12c11003,0xe1012d0110b16df,0xe101002d01000e10,0x111e77b00c23df2,0xe10707172e1010e,0x10110e03a6df0e13,0x4e1acf9cf1100bc0,0xdf947df1e1087df8,0x3df00d23df1e1847,0xdf1923df10101182,0x1b23df88e23dfa23,0xe00e16e1df010e01,0x23df12d0181e1010,0x1001e10e0101080f,0x11e0110e030e130e,0x10101040e190e12c,0x3e10100301001101,0x172e11e012e30033,0x32e1f84df7c10707,0x121212a3df0e17c1,0x7467c443df617c3e,0xe17cac0e1447c0e9,0x312270e1e7f177c0,0xb0336161e74df661,0xdf0655c67c336062,0x166222f3df560bf3,0x3df1167c6bd0b60e,0x7cac4460e9646683,0x12262627c667c1e6,0xa1317b5df0e4df2e,0xf2e12121de4df0e1,0x17c11b9f11bd233d,0x94426161df543df6,0x17733df7c0e14992,0x7c0e137c2e12270e,0x41005df1105df3e1,0xf643df63e1c9f2e1,0xe41149471e46361d,0x51062b07440e1470,0x4df56161da5df661,0x62250053b6a33aac,0xdff50df1bd60b161,0xf60e16667f0e6f50,0x2944266533df433d,0x2626201f1e67c499,0x34e434e41c4df442,0xac6e4685df4493e4,0xf6b66b776b6b7c6b,0x4e4944683fac843d,0x3df633df2e4333df,0xf766caf7c67c7773,0x305df7c17c7e171c,0x418b5df19b5df0e1,0x1e1470e41e1ac2e1,0x49471e46cc1df7c6,0xdf15b101107440e1,0x13c11946df61ff4,0x6163e1bd62e12150,0x420e167667d2df7c,0x12271e1611499294,0x61005df18b5df2e,0x62e141e160e13c11,0x6fc2df7c6161e1bd,0x421e43e1746c33df,0x1349e1421e42e149,0x117f01fe1516df2e,0x7f043df21e1471e4,0x2b441e172e414125,0xe404346df1e496e4,0xdf4cc40df440402,0xdf4c23e427724cc4,0x27722d9fc40df943,0xf143df24fa1df1e4,0x1e244642df2e42da,0xdf19b5df10110944,0xff5df616003e1105,0xdf2e160e1516df41,0x1746361df7c66743,0x49472e470e41146e,0x5c6c7c337c02b2b0,0x3df0e0743df703df,0x17c1006dfef5dfc3,0xdf7cf33df001007c,0xca43dfec043df316,0xc0e67c67c10b10ba,0x43df17c1e33df7c7,0xf7c67f6c1b0df6c0,0x997c9447c96f143d,0xdf0e130e102e1014,0x1ff5df10103e1305,0x67f7c66e1bd9e141,0xe1492e47e1491e46,0xdf04e11a6df0e130,0x37df737df1101987,0x1147df1e10100e18,0xe16971dfa43df61e,0xde16f5f88843df63,0xc8f66943df61bd18,0xe130e102e104e16,0xf5df10103e1df4df,0xbd1e141101331e1a,0xb2bb43df6e1bd8e1,0x97e11e9c43df9ac2,0x2e1011e9d43df91,0xf10103e130e130e1,0x39e140e190e19f5d,0x1e9195e18e37e1,0xf4df0e130e1001e1,0x91e12c11e0110e0c,0x110110101041e19,0x62e10100f01df010,0x1e011e9e43df9600,0x990f43df9194e1,0x977bc4df65b6011,0x5001cc5df2613c16,0xed273df6d63df60e,0x63dfc63df63b2df6,0xf0e6173df6b63df7,0xf6d2f668d2dfe63d,0x7dcf75744577be1d,0x4552b0df6262766,0x4df0e430e4041414,0x4f5df441414404cc,0xf5df40404148f5df,0x3dfeda63dfed0e4f,0x63df6863df77ed66,0xe46011dfed373dff,0xdf6563df77963df1,0x4f1f1e46d71df073,0x3b0df2e47be1df76,0x3517df4344d8f3e4,0x2e43440e39e6df7e,0x73df0e4383df0e43,0xe4f73df40400e4e,0xdf083df62e4345e3,0xdf2e4183df446de1,0x7df4b6df330e4283,0xcf00303030030011,0xdf50e03303300308,0x29b2df5983df2783,0xb6883df50e3583df,0x301e3683df60b50,0x5623b250053e30e,0xe3c07df596df3305,0xe3bb2df7e3a96df7,0x83df20202d83df21,0x3b0b20b3be83df2b,0x7e3bb2df1e3c83df,0xf23b2233df23b2e2,0xc051c76df150f62d,0x5315df257d555b52,0x55ad5df755aa5df5,0x3193df54b3bb5df6,0xe5093df54b24b535,0xe5259d2df55b3530,0x110110260e526560,0xd52003606df22353,0xdf520ed5df025227,0xdf622bd5df722aa5,0xb1323ba3df2132b5,0xb323212aa3df2124,0x12215b123ad2df25,0xb93df21563df2721,0x3110b1122a93df12,0x243e244239399244,0x110e2713134420e9,0x13e2171237273232,0x802212d93df71221,0xa46df22443227202,0x20e9245005442323,0x221323da3df21344,0x1239b3229b229b9b,0x1011022729c2e212,0x22ea5df122002121,0x21e1214b5df72277,0xe1b93df2131120e1,0x5c13b4e121212121,0xe974ba5df5cb46df,0xb5df15c5b5df45c0,0xc75c0e13b1e1fc17,0x93df711a93df3115,0x122a2df110e21e1d,0x974600673b770880,0x73736b5df49d0e,0xea3dfab5df79d003,0x9d79d0e73b13139d,0x79c72721210e2373,0xe3d96df330e122,0xf3010133207df303,0x1e3187df81e3307d,0x30e133407df507df,0xf23e3119a3df2e31,0x122e1ee1df21aa3d,0x72df2ea3df20e312,0x88317d0df1ca3df3,0x785df64493391473,0xe4948b3df46fd0df,0xf44b5c3df4cb3df2,0xf111df4c3df4e73d,0xdf1e470e47447b3d,0x660e43daa4424fb3,0x249b3df0e48b3df4,0xf32179204b1214b0,0x2393df20e49ab3d,0x2c3df7449a5df202,0xb3d4b34bb3df4921,0x3dfeb3df22772dd4,0xc3df742211df4b6c,0x776b3df25b3df471,0x42e71df3d22cb2df,0x3df0e2db3df2477,0x333df422c3df744b,0x472df423c3df744,0x355a330122022b,0x5df622245df3b223,0x4b5e3df2ad3df2e2,0xe2c5fc5f2583df2,0x2df2524d3df2577f,0x2d3df21e3df0e2ab,0x14b0262550e2fba2,0xd3df321fb0204b12,0x327d4d3df2f55df6,0x3dffd3df42320202,0x8d3df9d3df92994e,0xb2fb4bfb4bca5df4,0xb6e3dfdd3df224b4,0x4b0e3df4b2311df4,0x2dffb5d3df23d3df,0xf277ffb22eb2dfdb,0xd3df2fbe2ffb7d3d,0xfcd3df2c03df0e2b,0x2533df433df22e3d,0xdf150772df23e3df,0xf55353002c051d76,0xdf1557d55113526d,0xf71e5315df2514e5,0xb0e0d95df655cd5d,0x5b22b5350104df52,0xf55b3530e5004df5,0x60e50e05b053bd2d,0x25626500f3df0265,0xec21d0b21e76df12,0x2112442323722443,0xb0eccd4420e9240e,0xc223ec326cd0e202,0x1e2626250050e2e,0x2500cc055f76df85,0x5544535395544325,0xdf52b0e044559954,0x5204df59b5350304,0x537bf59b353562b5,0xe0552252522509b0,0x3e01020055f3df60,0x722795df02022112,0x5e0f95df0a5df227,0xf3df0230020e02,0x15c0b0202020e050,0xdf110e5c0b0b5c0e,0x45c0e95c43b3b515,0x113115c35c31a5df,0xdf5cfc3a5df50f5c,0xb5c3b2b02b0fc404,0x626635c30e5c93f3,0x8060220505220e62,0x96406615df7763e0,0x4a5df062a5df460e,0x6300650f60e065e0,0xe05f3df606000e20,0xa6df31310e31e051,0x6df7d6df338cf337,0xdf1e3287df81e38d,0x30e03e3ff6df007,0x4df53e300ff3df3,0x23df0025fe1df000,0x4df533062404df28,0xd0df06972df05020,0x463366086df86308,0xe4115df77693390,0x14df4414df2e4946,0x14df664f73df4ebe,0xe424714df450f440,0x1df60e4ebaa2e460,0xf050e4644114df0f,0x5186df1d14dfe04d,0x50eb9530d04dfeb1,0x512393df59214df3,0xc14df62e4215df21,0x21eeb34314df4950,0xdf814df52eb614df,0xf50f45411dfebf14,0xfeb2c04df4eba14d,0x87febf04df52fb2d,0x14df5450feb45eaf,0xb14df50f45f7f225,0x5c14df644633df42,0x1001010e04a72df4,0x10e03e38d032e01e,0x10e015e033e010e0,0x85e02e12e012e010,0x3113301310e080e0,0x130634df104e3003,0x28f10030834df00,0x1324df100224df13,0xe1331e080424df18,0x8cf31e0335a6df31,0x387df81e3bc6df33,0xdf3cf6dfdf6df1e3,0xe0724df0e31e1524,0xe0924df824df1e31,0xf3380e3a24df3030,0x113cf00c24dfb24d,0x4df923df10f24df0,0x80e24df330181d2,0xf1130b6f8034df08,0x24df724df003624d,0x4df831d6df924df8,0x4df134df234df393,0x114f1df00434df33,0x4dfa23df10a34df0,0x80734df33018153,0xe14e0d4f8c34df08,0x27722475df021e01,0x200115e0695df72,0x1002020e010e013e,0x64826df664547701,0x5e5df162dc4df564,0x83665005405df261,0xf60e5b6363a44df6,0x2df63b3630e6844d,0x99477fb675b763cd,0x1127701106676674,0x3b00400742420022,0x6db44df76d675df2,0x761e76d3733b8373,0x31313e349947fb1e,0xb6df30300e32a6df,0xf334d6df30300e3d,0x87e3744df6e3be6d,0xcf08fb44df844df6,0x86b23df88944df64,0x62b06882e60e368,0x3003263b2a330966,0xdd54df6854df655,0xe6850df3b6683df6,0x62d3df6a54df63b0,0xa0e63ba2f6564456,0x404041414045522a,0x41410e4355df0e43,0xe4340400e4ec4df,0xd954df0d3b9c9c3b,0x54dfb54df6754df0,0x9c3b1e46511df0de,0x44f1e463b9c69c3b,0x1e46cf1dfc54df64,0xf1234dc0df2e498f,0x3a3310223321286d,0xdf225f4df71e2311,0xf2f64df2ad4dfbd4,0xf1e2b83df27ba74d,0xe2b64df50e20c2d,0x1e27b62674df29af,0xa64df05b72df0e2a,0xf7b15386df1974df,0x4df3507b1530964d,0x532150235e05dfc6,0x9874df6457db64df,0xb715df4d64df6959,0x4df527b174df21e7,0x65611df7bb74df37,0x520c2df7b267b38f,0x595f381df7be64df,0xf22074df5671f7b6,0xdf562774df25df1d,0x73113c72df656274,0xc6f3b23113a33197,0x84df3b884df3b0e2,0x84df3bc83df3bacc,0x4df67c3b77711dfb,0x3bd1f72744263ba8,0x41414041e2aa3b77,0xe4305df0e434140,0xc4df40400e434141,0x77ac3b7c7c3b0e4f,0xd84df984df6784df,0xc773b1e46811dfac,0x76402f1e463b7c67,0xe45b0df1e47ef1df,0x31596df114ec0df2,0x12121311ca4df310,0x2131131332e13b17,0x7df0e130e13b282e,0xe12b10103e1311c0,0x5e36e139e140e190,0x82825e1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1:=[[w317,w4,w15,w0,w1,w2,w3],[w317,w4,w0,w1,w2,w3],[w621,w4,w0,w1,w2,w3],[w148,w4,w0,w6,w1,w2,w3],[w148,w4,w0,w28,w1,w2,w3],[w148,w4,w0,w1,w14,w2,w3],[w148,w0,w1,w2,w5,w3],[w228,w4,w0,w6,w1,w2,w3],[w228,w4,w0,w1,w2,w3],[w622,w4,w0,w1,w2,w3],[w63,w140,w4,w0,w1,w2,w3],[w63,w4,w13,w0,w1,w2,w3],[w63,w4,w15,w0,w1,w2,w3],[w63,w4,w11,w0,w1,w2,w3],[w63,w4,w0,w6,w1,w2,w3],[w63,w4,w0,w6,w2,w3],[w63,w4,w0,w28,w1,w2,w3],[w63,w4,w0,w1,w14,w2,w3],[w63,w0,w1,w60,w2,w3],[w63,w0,w1,w2,w5,w3],[w626,w4,w0,w1,w2,w3],[w83,w4,w13,w0,w1,w2,w3],[w83,w4,w15,w0,w1,w2,w3],[w83,w4,w11,w0,w1,w2,w3],[w83,w4,w0,w6,w1,w2,w3],[w83,w4,w0,w6,w1,w3],[w83,w4,w0,w28,w1,w2,w3],[w83,w4,w0,w1,w14,w2,w3],[w83,w0,w1,w2,w5,w3],[w627,w4,w0,w1,w2,w3],[w57,w4,w13,w0,w1,w2,w3],[w57,w4,w15,w0,w1,w2,w3],[w57,w4,w11,w0,w1,w2],[w57,w4,w0,w6,w1,w2,w3],[w57,w4,w0,w28,w1,w2],[w57,w4,w0,w1,w14,w2],[w57,w0,w1,w2,w5,w3],[w423,w4,w0,w1,w2,w3],[w424,w4,w0,w1,w2,w3],[w260,w4,w0,w1,w2,w3],[w429,w4,w0,w1,w2,w3],[w140,w4,w0,w1,w2,w3],[w431,w4,w0,w1,w2,w3],[w149,w4,w0,w1,w2,w3],[w640,w4,w0,w1,w2,w3],[w4,w643,w0,w1,w2,w3],[w4,w644,w0,w1,w2,w3],[w4,w160,w0,w1,w2,w3],[w4,w646,w0,w1,w2,w3],[w4,w648,w0,w1,w2,w3],[w4,w435,w0,w1,w2,w3],[w4,w436,w0,w1,w2,w3],[w4,w438,w0,w1,w2,w3],[w4,w182,w0,w1,w2,w3],[w4,w74,w0,w1,w2,w3],[w4,w439,w0,w1,w2,w3],[w4,w440,w0,w1,w2,w3],[w4,w45,w13,w0,w1,w2,w3],[w4,w45,w15,w0,w1,w2,w3],[w4,w45,w0,w6,w1,w2,w3],[w4,w45,w0,w1,w2,w3],[w4,w117,w13,w0,w1,w2,w3],[w4,w117,w0,w1,w2,w3],[w4,w13,w15,w0,w1,w2,w3],[w4,w13,w11,w0,w1,w2,w3],[w4,w13,w0,w79,w1,w2,w3],[w4,w13,w0,w6,w1,w2,w3],[w4,w13,w0,w28,w1,w2,w3],[w4,w13,w0,w1,w60,w2,w3],[w4,w13,w0,w1,w14,w2,w3],[w4,w13,w0,w1,w2,w5,w3],[w4,w13,w0,w1,w2,w104,w3],[w4,w13,w0,w1,w2,w41,w3],[w4,w13,w0,w1,w2,w3],[w4,w13,w0,w1,w2,w3,w61],[w4,w13,w0,w1,w2,w3,w166],[w4,w13,w0,w1,w2,w3,w16],[w4,w13,w0,w1,w2,w3,w49],[w4,w13,w1,w88,w2,w3],[w4,w133,w0,w1,w2,w3],[w4,w161,w0,w1,w2,w3],[w4,w70,w0,w1,w2,w3],[w4,w106,w0,w1,w2,w3],[w4,w152,w0,w1,w60,w2,w3],[w4,w152,w0,w1,w2,w3],[w4,w101,w15,w0,w1,w2,w3],[w4,w101,w0,w1,w2,w3],[w4,w15,w11,w0,w1,w2,w3],[w4,w15,w0,w59,w1,w2,w3],[w4,w15,w0,w6,w1,w2,w3],[w4,w15,w0,w28,w1,w2,w3],[w4,w15,w0,w1,w60,w2,w3],[w4,w15,w0,w1,w164,w2,w3],[w4,w15,w0,w1,w14,w2,w3],[w4,w15,w0,w1,w2,w5,w3],[w4,w15,w0,w1,w2,w41,w3],[w4,w15,w0,w1,w2,w3],[w4,w15,w0,w1,w2,w3,w61],[w4,w15,w0,w1,w2,w3,w356],[w4,w15,w0,w1,w2,w3,w16],[w4,w15,w0,w1,w2,w3,w49],[w4,w15,w1,w2,w26,w3],[w4,w71,w0,w1,w2,w3],[w4,w264,w0,w1,w2,w3],[w4,w75,w0,w1,w2,w3],[w4,w7,w0,w1,w2,w5,w3],[w4,w7,w0,w1,w2,w3],[w4,w7,w1,w2,w5,w3],[w4,w7,w1,w2,w3],[w4,w184,w0,w1,w2,w41,w3],[w4,w184,w0,w1,w2,w3],[w4,w11,w0,w50,w1,w2,w3],[w4,w11,w0,w6,w1,w2,w3],[w4,w11,w0,w1,w60,w2,w3],[w4,w11,w0,w1,w103,w2,w3],[w4,w11,w0,w1,w2,w5,w3],[w4,w11,w0,w1,w2,w137,w3],[w4,w11,w0,w1,w2,w41,w3],[w4,w11,w0,w1,w2,w3],[w4,w11,w0,w1,w2,w61],[w4,w11,w0,w1,w2,w16],[w4,w11,w0,w1,w2,w49],[w4,w95,w0,w1,w2,w3],[w4,w54,w0,w1,w2,w3],[w4,w173,w0,w1,w2,w3],[w4,w118,w0,w1,w2,w3],[w4,w212,w0,w1,w2,w3],[w4,w0,w58,w1,w2],[w4,w0,w58,w1,w2,w3],[w4,w0,w162,w1,w2,w3],[w4,w0,w66,w1,w2],[w4,w0,w66,w1,w2,w3],[w4,w0,w744,w1,w2,w3],[w4,w0,w79,w1,w2,w3],[w4,w0,w470,w1,w2,w3],[w4,w0,w59,w1,w2,w3],[w4,w0,w747,w1,w2,w3],[w4,w0,w50,w1,w2,w3],[w4,w0,w119,w6,w1,w2,w3],[w4,w0,w119,w28,w1,w2,w3],[w4,w0,w119,w1,w14,w2,w3],[w4,w0,w51,w6,w1,w2,w3],[w4,w0,w51,w1,w2,w3],[w4,w0,w6,w28,w1,w2,w3],[w4,w0,w6,w1,w44,w2,w3],[w4,w0,w6,w1,w60,w2,w3],[w4,w0,w6,w1,w39,w2,w3],[w4,w0,w6,w1,w88,w2,w3],[w4,w0,w6,w1,w14,w2,w3],[w4,w0,w6,w1,w2,w5,w3],[w4,w0,w6,w1,w2,w26,w3],[w4,w0,w6,w1,w2,w41,w3],[w4,w0,w6,w1,w2,w3],[w4,w0,w6,w1,w2,w3,w61],[w4,w0,w6,w1,w2,w3,w112],[w4,w0,w6,w1,w2,w3,w293],[w4,w0,w6,w1,w2,w3,w16],[w4,w0,w6,w1,w2,w3,w49],[w4,w0,w6,w1,w5,w3],[w4,w0,w6,w1,w41,w3],[w4,w0,w6,w60,w2,w3],[w4,w0,w6,w2,w41,w3],[w4,w0,w6,w2,w3,w16],[w4,w0,w30,w1,w2,w3],[w4,w0,w30,w2,w3],[w4,w0,w76,w1,w2,w3],[w4,w0,w77,w1,w2,w3],[w4,w0,w154,w1,w2,w3],[w4,w0,w141,w1,w2,w3],[w4,w0,w28,w1,w2,w5,w3],[w4,w0,w28,w1,w2,w26,w3],[w4,w0,w28,w1,w2,w3],[w4,w0,w28,w1,w2,w61],[w4,w0,w28,w1,w2,w16],[w4,w0,w28,w1,w2,w49],[w4,w0,w142,w1,w2,w3],[w4,w0,w163,w1,w2,w3],[w4,w0,w771,w1,w2,w3],[w4,w0,w483,w1,w2,w3],[w4,w0,w339,w1,w2,w3],[w4,w0,w1,w143,w2,w3],[w4,w0,w1,w191,w2,w3],[w4,w0,w1,w174,w2,w3],[w4,w0,w1,w40,w2],[w4,w0,w1,w40,w2,w3],[w4,w0,w1,w21,w2,w3],[w4,w0,w1,w92,w2,w3],[w4,w0,w1,w486,w2,w3],[w4,w0,w1,w342,w2,w3],[w4,w0,w1,w489,w2,w3],[w4,w0,w1,w343,w2,w3],[w4,w0,w1,w192,w2,w3],[w4,w0,w1,w490,w2,w3],[w4,w0,w1,w44,w2,w3],[w4,w0,w1,w787,w2,w3],[w4,w0,w1,w788,w2,w3],[w4,w0,w1,w60,w14,w2,w3],[w4,w0,w1,w215,w2,w3],[w4,w0,w1,w164,w2,w3],[w4,w0,w1,w492,w2,w3],[w4,w0,w1,w103,w2,w3],[w4,w0,w1,w88,w14,w2,w3],[w4,w0,w1,w14,w2,w62,w3],[w4,w0,w1,w14,w2,w5,w3],[w4,w0,w1,w14,w2,w144,w3],[w4,w0,w1,w14,w2,w26,w3],[w4,w0,w1,w14,w2,w158,w3],[w4,w0,w1,w14,w2,w41,w3],[w4,w0,w1,w14,w2,w3],[w4,w0,w1,w14,w2,w61],[w4,w0,w1,w14,w2,w16],[w4,w0,w1,w14,w2,w49],[w4,w0,w1,w72,w2,w3],[w4,w0,w1,w86,w2,w3],[w4,w0,w1,w496,w2,w3],[w4,w0,w1,w235,w2,w3],[w4,w0,w1,w96,w2,w3],[w4,w0,w1,w2,w195,w3],[w4,w0,w1,w2,w285,w3],[w4,w0,w1,w2,w136,w3],[w4,w0,w1,w2,w23],[w4,w0,w1,w2,w23,w3],[w4,w0,w1,w2,w93,w3],[w4,w0,w1,w2,w287,w3],[w4,w0,w1,w2,w126,w3],[w4,w0,w1,w2,w810,w3],[w4,w0,w1,w2,w157,w3],[w4,w0,w1,w2,w175,w3],[w4,w0,w1,w2,w165,w3],[w4,w0,w1,w2,w62,w3],[w4,w0,w1,w2,w104,w3],[w4,w0,w1,w2,w289,w3],[w4,w0,w1,w2,w137,w3],[w4,w0,w1,w2,w26,w3,w16],[w4,w0,w1,w2,w355,w3],[w4,w0,w1,w2,w158,w3],[w4,w0,w1,w2,w825,w3],[w4,w0,w1,w2,w41,w3],[w4,w0,w1,w2,w80,w3],[w4,w0,w1,w2,w48],[w4,w0,w1,w2,w67],[w4,w0,w1,w2,w217],[w4,w0,w1,w2,w218],[w4,w0,w21,w2,w3],[w160,w0,w1,w2,w3],[w74,w0,w1,w2,w3],[w262,w0,w1,w2,w3],[w13,w0,w79,w1,w2,w3],[w13,w0,w1,w2,w5,w3],[w15,w0,w59,w1,w2,w3],[w15,w0,w1,w2,w5,w3],[w7,w0,w1,w2,w5,w3],[w7,w1,w2,w5,w3],[w11,w0,w50,w1,w2,w3],[w11,w0,w1,w2,w5,w3],[w0,w79,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 1824) (nx := s13_x_6) (decHints s13_P 14724 [0xe325253e04b6df35,0x3500330151065650,0x3003656533211500,0x137e10e0117df0e1,0x1010010040e190e,0x32e10100301001,0xe105052e10012e3,0xb10108e1311517df,0xe41e36e139e14112,0x5b1e100111e45e11,0x61715002e1351e13,0x3e135b00e105b010,0x194df11003a3a12b,0xe11b11001663df88,0x2e1441e1371e10b0,0x10ec0e1419121cd,0x94df183a3a111d11,0x3f8181e1123df001,0x39b314127720088e,0x8049945005443181,0x82b8139b018109b0,0x742df1194df3a3a8,0xe11e0880e0884c81,0xe010113110030107,0x1e130e130e130e10,0x11e3131010113003,0x81302e1000e1001,0x5b1027df11010108,0xeb4df513e04b4df1,0x52e12c500e106171,0x6511005dd2df5b51,0x457df0e121100165,0x10e05b4df0e130e1,0x101040e190e12b1,0x2e101002b0100101,0x52e100168865005,0xe13b4df0e133e105,0x12b9e14112b10103,0xe45e11e422b2b26e,0x2b12b3e132e13311,0x20e101101108181,0x38321134e1877820,0x3110300e1334e12b,0x12120e1ca4df3113,0xe13300e100c4df17,0x4df2722002131133,0x215132211230e178,0x8a4df52121cb5df2,0xf02500da4df322e3,0x23b2db4df520545d,0x23020e0133012106,0x54df272332112003,0x5df8141372230037,0x2e3448181db5dfa7,0x8885df633ea4df38,0x33018104480e9846,0x22112370e3833731,0x3df294df371e3200,0xdf15b0e18c86b8d0,0xdf0115e0321e1fa4,0x6171eb4df510fd5,0x1e102b11013200e1,0x21123fd2df3212,0xe10101863df27211,0x2b12b12b2b112120,0xe02b011e032c321,0x102b2b13c2b12b2,0x2b10012c002b1001,0xb21010102b0394df,0x294df20022ed2df5,0x3df21b20e15b1b1b,0xb4df1ec0e1020276,0x20e10400e1391e10,0x200e104411991121,0x2122137321123e13,0x270e2121e1211200,0xf22141001b4df29b,0x6df025442121f46d,0x20e924fb4df520a3,0x2213201210202044,0xe2121231b1df3288,0x1136e13110270e03,0xe1373732b32ce12b,0x172722e12b9e12b1,0x110e02b4df0e130e,0x112b1100a87df010,0xe1976df0e10e010,0x1130021e180e18,0x394df2b11383811,0x2021304e10102e10,0xe1477df0e101010,0xe00b7e17a4df0e13,0x2b010010101011,0x10011e450052e101,0xe1d96df1104042e,0x2e131310200e1020,0x300e10bb4df1713,0x62825005131131e1,0xe01308cf001130e1,0x50e030e030e0131,0x37e0150e05050e05,0x30e0656503211500,0x1060141be6df3605,0xab4df7761e304016,0x3016104460e96433,0x52112361e36310,0xe68ff1df6361e35,0x11e011001019cf00,0x1012e010e010e01,0xdf352c0016e0110e,0x65650100500531e2,0xacf11005052113e0,0x1001132c0010101,0x10100101000e10,0x1011011012c0011,0x1b61e150e2df5b51,0x11b1e165650e061b,0x6a4df1ec1147df0e,0x22e10400e10200e1,0x121e101044119911,0x15005123bc2df321,0x50505bcf0022123e,0x42e0151e0140050,0x500cc5e0152e050e,0x5220512155038bf3,0x10e010e010052e0,0x10010e01035e010e,0xe15e01038367e01e,0xe010e010e01ce01,0xae015e010e018e01,0x13e01087781e01e1,0x10b1e4df3e11e01e,0xe4df2e131310b21e,0x13113300e103121f,0x9444b6006131130e,0x4df110e30e14994b,0x610b661513672f49,0x23a4df362e30b561,0x610e0500526935df,0x6003060360013301,0x9969446333d3df11,0x4666b0df60e30034,0xe430e400e431e434,0xe4985df2e4485df3,0xb94df7e34400e401,0xe45b3df2e43440e3,0x168c6b65e3c04df2,0xb61e14a4df15b0e,0xe16e5df0e10b51e1,0xe10e050016b4df0,0xdf367010163e1360,0x9446110081f632e2,0x6666f61e10014996,0x16df7e100e1347e1,0x11d6e1400e105e16,0xfcd61e14cc2df1e4,0xe1223df2e41416e3,0x34e4b26df3e49441,0x8080440e04041e0,0x2b0044004400808,0xe49b4c4c494df02b,0x42df1e4600649bf1,0xe130e1944600648,0xb87df0107e15a4df,0xe10e010112b1100,0x1001130061e10e09,0x100113883b94df61,0x8602b61304e1000e,0xe133e1090e10110,0x10b10100e104e10b,0x10bbe10b100e190e,0xc94df91e2b2e192e,0x1e92b97e12b11e9,0x10e010e010e011e,0xe0100fe010e018e,0x1e9d94df91e01e1,0x1031e1033e03e11e,0xaf94df0b1e10ba0e,0x42a4df0b0a00b0b,0xdf133e13113441e3,0xf3311313141335a4,0x4df4433441e33a4d,0xe04884181412b14a,0xe0e94df0e010e017,0x311302fe040e098,0x1816a4df1e01e33e,0x1030e1031e1031e0,0xf0a02b8a4dfa331e,0xb9a984a1a4df0a4d,0x2b4df133e1311343,0x311ca4df31313133,0x3ea4df2e3da4df0e,0xb4df12b1fa4df1e,0xe1012b881b4df181,0x10b3e130e10b102,0x10bde190e100e101,0x4df1477422b2b26e,0x8e042741e142e16b,0x10e018e010010e01,0xab4df1e01e102fe0,0xb13e01e13e0fb88,0x530b0b5300b01191,0xe12b21e10b52b0b3,0x1010101044951e00,0x121010100b02b100,0x1410054884500521,0x3be131e140504412,0xb8e100e131132e1,0x33e130e100e10101,0x8e10b4e11e95e15e,0xe130e10b1192e10b,0x100e101010b0e104,0x2b11e91e2b3e190e,0xb0110b00e11e95e1,0x100b00e100e10110,0xb0e1901190100b0,0xe0111e00b8e130e1,0x11e92b002b3e1911,0x10016e09092e100,0x10e010e013e018e,0x1e02e10e018e010e,0x5e016e01e11e01e3,0xe010e010e01ae01,0xe81e02e10e018e01,0xe0311fe01e13e01,0x4df17e080e010e08,0xe0481e41e00d11bb,0xfe018e01841441,0xe010e010e010e01,0xf41e02e10e018e01,0xe03e11e040e8cb4d,0x31132e13be131e13,0x1012b4e100e100e1,0x15e33e190e140e10,0x76df2b110087785e,0x101010101132b009,0xf51010102b02b100,0x1e02b2b3532b8a4d,0x2469596450e13211,0x8652b00db4df5211,0x21212b00eb4df568,0xe12b050fb4df51,0xe100e10112d0112d,0x1180102b0102b00,0x1130e19a4df0e17,0xe140e11e02b2e11e,0x187782b002b3e190,0x4110407083e1001,0x41bd88162e181811,0x10480e430e411411,0xf0e1840400e4341e,0xe462b2b6ac110c4d,0xe418414412b16481,0x4112b8e1bd4e1481,0xe130e1ba4df2e1,0xe140e101012b4e1,0x771c4df41e2b3e10,0xf21348772b47e148,0x86df24b21323396d,0xfa202e2d83df24b5,0x270e25d3df225e2d,0xf5225c4df1e2a23b,0x2b00e2a623b2b64d,0x2c4df553501b6df5,0xa5783df54b686df5,0x6e2dfa511e5650df,0x5a56565e64df5525,0xe54d3df2556c4df2,0x607df5100e5a6560,0x4b886df54b512c50,0x6df54b24b54b2df5,0xf253559e2df0e578,0xb6575074df55bd3d,0x554e2df5a7c4df55,0xb05260e526560e52,0xf04b707df486df14,0x4b2a4b5ba153f83d,0x4b986df3c4df524b,0x4e2dfa64b3b6545f,0xed3df4d3df27f2df,0x59645474dfb64df5,0x3ba5a5b52a5b2469,0x36565623b252256a,0xf24b21323496df21,0xb0e2e83df24bd86d,0x6b3df227729224b4,0x4d4df74e2723b2e2,0x7df414044e2a4422,0x72a4beca14340480,0xf4be86df2d4df227,0x4472e43d4df442e9,0x74df40400e40c3df,0x1e42aec227720e4c,0x4df2e45d4df441e2,0xe302b6df2300e46d,0x323310e3696df211,0x51002475df227d52,0x520645df0250e321,0xf12232623b2e64df,0x72335d3df221af4d,0xdfa0e320e32333b2,0xe3796dfa12e3fd6,0x299a4420e3296df1,0xaa85dfa0e3714199,0xdf1a23744a0e9a46,0xf4df26b3df2a1bf4,0xdf3b370e371e32a1,0x331331f72df3b733,0x31313134e13130e1,0xdf4b2b4b130130e1,0x3113884df884bf64,0x714b14b121e130e1,0x1312c20907df2101,0xf2124b1323996df2,0x23237d520e12896d,0xe5df0252235300,0xa32326272074df52,0x110e2115b35e2df2,0xe4df1221963df272,0x11d20ba07df21222,0x23934421e1221313,0x4420e9243e244399,0xe14e211737273232,0x3113300e10221270,0xf004b313131134e1,0x1311330e11e7174d,0x171714b127114b1,0xf2132cc20b07df28,0xf7e4df221323c96d,0x6df22440e272494d,0xf025442461df2215,0xe924274df520b36d,0x12123a31e29b4420,0xe103022726cf2e2,0x33133e13130e1030,0x3c4df130e13130e1,0x11d4df12374df00,0xf084df1f74df0010,0x330e1984df882d4d,0x133e131311ed4df1,0x202b22b01710f4df,0x13230a6df2130e20,0x25c4df1e25c2df2,0x2256df2474df0e20,0x23132a1e26da84df,0x272282df0e213132,0x3e12110200e10c6f,0x272584df12200212,0x121e121311221e17,0x7df596df11031212,0x132e1313113303c0,0xe31e1313133d96df,0x42474df202027d20,0x27e30e13143b9297,0xe106cf2721212121,0x133e131313113300,0x93d4df44b38f003b,0x3b3e18d4df124997,0x13111e30e1e84df1,0xb92df11277e4df3e,0xf80b3b0b83b80b13,0xb771313b11dfe96d,0x674df3b256df3b73,0x7473b79924d4df72,0x131322313a7a3b0e,0xb2e1220a2df270e2,0x3b3e1c11df1e10b3,0x2774df3b356df3b1,0xdf13b499295d4df4,0xf311a73b3b0e1f84,0xf110e21e17112e4d,0x803b083b80123a2d,0x3b771313f9ff96df,0x99296d4df4260067,0x3b0020079d4df724,0x3a73b3b0e7094df7,0x76cf72721210e237,0x1133e13ae131e122,0x272e2564df1464df,0x7272ae1002df4e17,0x2e17c1a110ac110a,0x1e11dfac1a6df1ac,0xfa37c1e13a1e1714,0x64df0a0205dfac4d,0x1a44373744864df7,0x4477447ca7ca7c1e,0x17141102df1ff4df,0xf9e3130313034774,0x414e343340e32a6d,0x4df20202dc4df20e,0x3347e34492174466,0x4e03df0e2405df24,0x7b110a4270e4274,0x6df17b3e17b11a11,0xe1717b1f11df7b4a,0x7b7da37b00e13a1,0x974a474dfc64df0a,0x5dfa7b1e1a43b97,0x3b77aee3df7ba7ba,0x17171202df1b05df,0x1303682df77d05df,0x9e37a6df7e31303,0x4df202027d20e313,0x74df929415df4247,0xdf0e2315df2be34d,0x2833df2515df2f03,0xe10882df2615df,0x3101e135e131e133,0xb35e11e72b004b31,0x71714b14b14b1132,0x3c07df9a6df11031,0xf133e10e31131130,0x1331e1313133aa6d,0xa02bb15dfa3300e,0x97974a364df264df,0xe3e15df331e1343b,0xf15df171714b14b5,0x3503b6df52b02b77,0x59bba6df5225df55,0x3b55750dfa5883df,0x525255b1dfa59556,0xe52525a565f04df5,0x20e5a4455625df60,0x404d07df41404552,0xb325df2a9b9ba143,0xf9bca6df425df529,0xf2e4525df445021d,0x447e3df41410e4c3,0x9b52a9b20e4914df,0x725df4452251e45a,0xdfa330e4825df2e4,0x305b6dfa301e30e6,0x99599a4450e362e,0xa4337d3df77a3a04,0x2aa35df23a44a0e9,0xf04df5a0745df0a5,0x300e63b3a0e3a1e3,0x8d3038d301513303,0x2b3532b3232b3533,0xd3df112c4df2e063,0x3854df88225df33a,0xf2b230031e038d2b,0x63b2b630032203d,0xb0e012c50e07df51,0xdf22b53507b6df52,0xd5500556b6df5f25,0x5df1553531153537,0x6570e5bd3df2519e,0x5b36e2df5a3535,0x52650026560e5005,0xf11d20bf07df2126,0xe202b0f40dff40d,0x722445a5f26135df,0x3df2217122442725,0x3a324420e92422cd,0x1e2626250052e2ec,0x8d3030133012b10,0x4b114b0032b23203,0xf115112bb15df4b5,0x325df33de3df4b7c,0x3e15df2b3954df77,0x650052b2b003003e,0x83df26d121263b2b,0x2b0160df160df19,0x56c4df25891df1e2,0xf270e2ed3df0e211,0x50e26d3032a2a54d,0x580623b23003621e,0x52b0e05cc50017df,0xdf59b0e53508b6df,0x344525250062b121,0x5599545544395535,0x9b35b1df5a353544,0xe0550e255225500,0xe0151e012b2e056,0xe031e0202b030e03,0xdf113c4df00602b1,0xf88425df30303dd3,0x3008d0330e0b54d,0xc23df0020f25df3,0x1df7e0120e03b060,0x4df020221123e032,0x221e0c54df27255,0xe02020e050e0230,0xe300117df4b6df13,0xcf00303030030010,0x127d50e030300308,0x596450e3ed3df215,0x53e30e0301e3469,0x12b100505623b250,0x3032b8d30301330,0x330e3df113b00636,0xb54993b9525df43b,0xb3b115112ba25df2,0xdf2b1e3003f54df2,0x2b23b135df2e3d25,0x5df2b52b2bb43df2,0x8600c92df2b050c3,0x66b5f3b60b60b86,0x61e3df7763b6602b,0xb40e6995625df656,0x23b0e23030ea0e63,0xb13b10b550303556,0xab6dfb5f3b10b3b0,0xf110e3b2b02b055f,0x9725df425c3b2e3d,0x113bb25df3b54992,0xdf3b064df3b3b115,0x262663a3a1e3ba45,0x50d35df3b5220e6,0xbe08600224a2df3b,0x25df45063e3df776,0xe0164df06499598,0x606000e2300a3b66,0x2505fe02b0e051e0,0x54df0354df003025,0x1e0013df2e065654,0x12bae062a45df2,0x2b02b0a002b001a,0x2b00421df0bb6df0,0x255df9c4dfa0e040,0x3a1d3df0d3df1a1,0xca443a33b4439c1e,0x4a3b449c1e0a9ca9,0x3b4113df00e45df4,0xb6df130303b0443b,0xf7e310e303217dfc,0x504e343340e3db6d,0x4fc3df21512dc4df,0x543347e34495062e,0x44560e423b4522,0xb0a002b001a0012b,0x21df0eb6df002b02,0xfb7da0e02b02b005,0x3aed3df6d3df1a1,0xa43b9a93b4a3fb1e,0xa893dffbafbdd4df,0xa55df3ba3bafb1e0,0x3b3bb55df213df00,0x2e03b0c55df933df,0x11e0111e0111e011,0x1011e031e010101,0x1e11e83031e01e10,0x10010138383037e0,0xf6c6df110e080800,0x3110011300117d,0xbc6df001010118d3,0x1d4dfa0e01010030,0x33bc3df9c3df1e1,0xdf343b9a984a331e,0xe31e08d0e31e1ed4,0x65df3380e3765df0,0x65df181965df1008,0x10e010e011e080a,0x10e015e08d3e010e,0x2e0101e83032e02e,0x80e085e02e12e01,0x101018d0cc6df10e,0xf101008d01d6df00,0x3008dac3df110d4d,0x65dff44df88465df,0x65df181c65df100b,0xe01e1be0110e080d,0x125e01172723021,0xdf110e02020e010e,0x3483df00317df9d6,0xdf00101010010011,0x20e0101000af0ad6,0x742321e032321e13,0x21e0221e1243b929,0x202121210023b77a,0x3441e31413430e40,0x42e6df4346383838,0xb4cb3df11403432e,0xf0e42e344414df42,0x46fc1df86877b75d,0x7df61048481e4343,0x37e6df68312c6041,0x5df294dff75df636,0x6c75df665e6df6e7,0x6464136df6645477,0x61ae5df162393df5,0x601e5df065db3df2,0xdf6a363a66514df5,0x7602df66775b37e2,0x5df76674460e9647,0x18101e6085df6d7,0x7370e387372e3133,0xe3df114117474711,0xdf00325dfbe3df7a,0x7f75df0e375e3614,0x70e9747a52df760e,0x83df4fc14148c744,0x721df8e6df837313,0xc3df747111e47447,0xa44714df4336df40,0xe474762e4739397,0x471e494747d3f76,0x382e316103018103,0x3ce6df8336362e38,0x112d4df38b94df63,0x14df00425dfeb3df,0x8d34df0040084848,0xe3765df80e3e34df,0x5df902dfe75df384,0x9848b8336b878728,0x640402b42b04480e,0x48c63630f6df6836,0x4fb3df4336df46c4,0xaa44914df646001e,0x6a02df60e49d3939,0x61e4b85df7fd0df7,0x1e6df101e49461e4,0x7fae6df10083df01,0x22112776b783732,0x344df00400742420,0xe7373a76d444df2,0x8b77602df3e7676d,0x7df41400e470e974,0xbe6df7e314340451,0x1410e432e43440e3,0x4df40400e40c3df4,0xf762e4345e30e491,0x1e492e49447602d,0xdf9e3433032e6df3,0x4df43930e40e3ce6,0xf41c3df7b3df473d,0x14df014df48c525d,0x2e978c7c75dfee3a,0xf84d92df2e9c43df,0xb80b4183df0b3e6d,0xbde6df80b8770b80,0xe9c94df2e9865f0,0x3df8b3df475d4df4,0xdf4b85df725df42c,0xb9d44df9b14df114,0x3995c3b5c3b5c773,0xdf7085dfd75df399,0xf2e90e4313df7802,0x3df0b4e6df845a2d,0x868770b80b80b428,0x2e96a21df0bee6df,0x476d4df40e9d94df,0x825df43c3df9b3df,0xb9e44df9c14df646,0x9939963b8b69d773,0xe4e43df2e978b763,0xa0b88a1a00b180a0,0xb2f6df80b8770b8,0xe9594df2e98b21df,0x3b3df17177d4dfa0,0x14df0a0eb4a4b3df,0x7a4900e949914df2,0xfebaebc25dfaeb1e,0x2df7d85df3e9fe3d,0xdf2e9a33df2e97d0,0x80ba1a00b180aa82,0x6df80b8770ba0b0b,0x694df2e981af0b3f,0xdfab3df17174a0e9,0xa0f85df925dfa0c3,0xe949a04df904df0,0x3df3d77fd4dfa491,0x3dfafa095df3da99,0x97e02df7e85df3e9,0x3b82df2e9b33df2e,0x303517df4f6df110,0x6df133e10e311311,0xd4dfa1e13131335f,0xfa2b3df1b3df1e18,0xdf704df0a02ba25d,0x31e134300e343804,0x395df395e3d25df3,0xf110a1e9191912b1,0x73df00b617df6f6d,0xdf10b2e10b1a113d,0xe19191d21df0b7f6,0xfb25dfa35c1e13a1,0x4df504df0a0595d,0x5ca5c1e1a42e9496,0x2df1495df3e95ca,0x6df18001e919191f,0xa3c73df00717df8f,0x6df008070a008001,0xe090900e21df09f,0xffa3df17179d4dfa,0x2e949361e03a0b3d,0x63e961e0a9d77a4,0x343341e30902e970,0xe343340e3ff6df3e,0xdf4493df4e95df45,0xdfd95df314df42a5,0x1e3413df212dff95,0x7df3e314041404,0x43432e43430e40e3,0x1412e43430e45e30,0x4df40400e4593df4,0x312df0a5df60e491,0x48b0df41a5df0e46,0x3440d0df42a5df2e,0x3817df107df1302e,0xbe3207df4e310e30,0xdf215027d5be3130,0xf5469596450e3ed3,0x5df25412df22aa5d,0x343341e3656562ba,0xe343340e3407df3e,0xdf4bb3df45b5df45,0xdf2b5df693df43b5,0x1e3513df512df4b5,0x507df3e314041404,0x43432e43430e40e3,0x1412e43430e45e31,0x3df40400e40c3df4,0xe47612df760e479,0xb5df2e476f45b5df,0xdf0e102e144e8f46,0x2e133e13ce101c07,0x1eb5df1e16e32e10,0x827e190e140e1010,0xe13be130e1312b2,0x2e130e130e130e13,0x2b0e102e15e31e10,0x87e190e140e10101,0xdf2b11001001001e,0x1001010113300117,0x1e01e3101010302b,0xb5df53e303033113,0x9596450e12b21e1e,0x5df5121211010546,0xd300113002b050fb,0x10300e100e102e18,0xd130e13011301030,0x12e30031e12e0118,0xe190e140e11e036e,0x4131308082e1000,0x133e1404517df411,0x30e4110e41141338,0x2e43442e31130434,0xe1840400e4841e1,0xe484411411412b16,0x130e13be130e1310,0x102e130e130e140e,0x12b6e143341e31e,0x8847e100e140e101,0x35b00e100e105b04,0x5b112b2e12b0e1,0x1e1eb5df5135b35b,0x54e1603df503df,0x880c5df110017161,0x1ec11b11001a63df,0x11d1e131d00e101e,0x4413ec3ec10b180e,0x13d1df124e1771e1,0x3df000c5df181914,0x809b0e3f8181e132,0x2b8139b018109b1e,0x7239b39b00882b88,0xdf6d1df818144827,0x80fb5df581417d1,0xdf10c5df49945fbf,0x880e0884c81b42,0x54b512c50e17df51,0x4b55b2df54ba17df,0xb564b55917df54b2,0x2df2c5df55df2df5,0x755c42df2590e58e,0x4556c5df70e52565,0x55221c5df620e524,0x4194df4b0c5df4b,0x72143404157df414,0xf4bb17df3c5df527,0xf433e45c5df44537,0x4c5df5277244ef2d,0x4744352df3e4597f,0x4e47c5df4452250e,0xf37df2120e48c5df,0xdf2127101011d20b,0x20f2dfec20e12d17,0x409959924452772,0x3c224420e9241122,0x711220e175207025,0x14b14b2212fc5df,0xe12b3e12c4b02c5,0xb160e14b0e15112b,0x14b4b2f2df5b4b14,0x63df884b112e04b1,0x4b110011e02b0e1d,0x4b117160e101015,0x12b11010134b00e1,0x4b33f2df34b14b2e,0x7112e04b114b4b11,0x517170e10101001e,0xdf5b317170e10101,0xe5b35b3257dff17,0x327df227df5b1010,0x23535b7c4df50e5b,0x2dffb712df661e52,0x7b613df7f2df5b9e,0x3df03f236df2c5df,0x7e5df3d5df1012e6,0xf8e5df613df712df,0x35b2e167761005a8,0xb35b15b1e10100e1,0xf1812df120e15b35,0x11e711003df1ff2d,0x171005711812df2e,0xb5cc50357df58017,0xf12c50527df51022,0x562b55427df54d5d,0x6b1df5b554f2df9b,0x955955445000bf55,0x5154455995455141,0x21c42df52de5df,0x70e05522be5df625,0x111e0111e0101005,0x2c002b1002b100,0x3c4df1010e01002c,0xdf5b00f25df318f3,0xdf05b00b65df0865,0xf2d0353df0100224,0x113e0f63df883c5d,0xb04d5df001b113e0,0xf5e02b2b0e070601,0x5b35b35b3e0927d,0x53df0713df0e050e,0x6c6c4c5dfd53df0c,0x2713df1e0073df,0x6a6f0e086fce5df1,0x1df0018e0110e070,0x1226f2df6d22e013,0x201002002200221,0x11010e07272263df,0x20202020012120,0x57df027df1100101,0x2b102b101132c004,0x10102c0acf9cf100,0x2df9e2df35b7d510,0x677650052112357f,0x10469597450e10e0,0x50513c23c12110e0,0xb3e132c00e102c10,0xdf33b33b0e107012,0x1005b11395df7c75,0x15499795c5df44b1,0xdf1773df3e1ac5df,0xb0e13c71e1001873,0x30e010572b12b112,0xb1b7835b38127df8,0x1b5bb27df727df1,0x760e75b33b33b101,0xdf7549940e7912df,0xf7973df335337bc5,0x120e7912df77a73d,0x2df70506d5df7512,0xb760b60b8686771a,0x6101066c27df61b1,0x7667767663b236df,0x47679956c5df750e,0x3c7123c72727677,0xdf2e1550100e5107,0x101031df5e10b6b2,0x12e4df5c3b5c3b10,0x95df7d75dfa93df1,0xf420e1a12df5b114,0xf1473df499297c5d,0xf71e1a12df11673d,0x105220e13c71fc5d,0xd27df5e08600120,0x6006766063b9d63e,0x499598c5df450700,0xc727270e0b73df06,0x2c0051e07013e023,0xc00112c00112c011,0xe10f27df1e101132,0xc0112c0110394df1,0xe14bae2df5b4b112,0x5b1b1be75df11003,0x4b1b4b1453df10e0,0x1b3e10e0101b63df,0x2df0110101001011,0x10010011011017b,0x12be2df3d5df2101,0xe01e71001b93df2e,0x272363df1063df10,0x12c02b100105e17,0x2b2b1132c002b10,0x10102b0f27df2b10,0x14b4bce2df5b4b10,0x77f75df2b002b4b1,0x63df774b0e10e05b,0xc72b17110e0104bc,0xdf4e02b4e0702b13,0xe2df7e5df5be0137,0x7761e00f3df2e05d,0x463df0163df00106,0xf100f03c8e06575,0xb2df00fe27df1610,0xf337df037df11618,0xb0e171611231df00,0xee2df8e5df62b112,0xdf66881dfce5df66,0xe13c113c63c77085,0x3c463c7741c5df60,0xc77be5df63c573df,0xb03c3c703c101663,0x700120014b002b02,0xf0437df002b2002b,0xf9c4df240700331d,0x24d2df2d2df33f5d,0xdf77f5df73e4df23,0x7742002c93df21c2,0x1744121e02c20e04,0xdf21e0cc5df24492,0x200e43c23c744813,0xf002b02b02b02b00,0x402b00431df0537d,0xf3d2df6f5df8c4df,0x1f3df00035df293d,0x3df00cc5df43c3c4,0xdf03c0443c3c481,0x7df11051d40df1d4,0x2df0d40df557df63,0xdf737df1153e13ea,0x411531dfd40df837,0xf3df5dfac4df5171,0x52112351d2df0d2d,0xdf51bf006dfef5df,0x1021e12c547742f3,0x112115449507440e,0xb044574413c23c14,0x4b0120014b002b02,0xdf0937df002b202b,0x15b7d22b02b00631,0x4df2327f2dffe2df,0x223c2df2c2df5b4e,0x5b12f5b185df200,0x6df42121e02c20e,0x221e024e53df9298,0xdfecf2a06df906df,0xe10010100202d33,0x100e100e100457df,0xdf1101002c01000e,0xdf20021e132e11d4,0x1e02c10e05b88285,0xe11e00e190e140e1,0xf130030300202182,0x10e300657dfd37d,0x30e37df0033033,0xe02e3006e313e303,0x16df42121e02c20,0xf221e024253df929,0xfdb0df2216df116d,0x2011d11d0202e33d,0xd1d125e101c00e10,0xd4df0e180e160e11,0xdf1965df3dc2df32,0xf18324df1ec11c65,0x1414423df003c5d,0x810b187e17170010,0x2b02b00e190e14bb,0xdcd10b10bcd047df,0xc0e2ec2ec3ec3ecc,0x4523df004c5df6c6,0x3df7ec70040074ec,0xc6c716df12127c04,0x4bbbbeca5f043df6,0x104110410b10b499,0x1411d0b147df123e,0x2112447430e41141,0x400e493e42a5fec2,0x10e40e12120e1740,0x10111d1e10e49441,0x3d4df41e11d6e101,0x3fcd135df1e140e7,0x475c5df4192e1cde,0xfe1e92dfde17177,0x75d4df44e1731df0,0x16df2d93df2e140e,0x7c5df4192e12a3f7,0x5df1053df1717242,0x80b80b6a2df9e1fc,0xb247df8227724774,0xd4df4199199247f0,0x92bbbb2277240e76,0xf97972428c5df44e,0xe41991991e2153d,0x721207170280b80b,0x922af0b447df8227,0x7377d4df2794df2e,0xdf2e93df20e72327,0x2424e92e81df916,0xdf217902e9497202,0xdf2e974e970e20d5,0x207170280b80be82,0xb547df82820e721,0x77174248f2e923af,0xfec220e75e4df232,0x29c5df24e92f81d,0x2179393399497202,0x2e975e92b12df272,0x9e100e102e1f82df,0xe132e18d4df3e11d,0x5df1e11e922b2b21,0xe100e140e10101ac,0x13031302e31e9197,0xe34319e3647df3e3,0x949720202bc5df2e,0x70080807e91e212e,0x7df0082077012001,0xdf290900b31df074,0x227723277379d4,0x9121e02c20e01e92,0x904e921e0212e94,0xc31df3e100e108e1,0x305df2e17f4df3e1,0x91df7c335df32e1,0x2e1922df4e11e97c,0x40e10101bf5df119,0xe106e11e91130e1,0x15a3df7e14af3e10,0xfa16df232e1ef4df,0x2e5df1e11e92191d,0x10101ff5df1195e1,0x10101e911910140e,0x11001100110110,0x4df110100e31df01,0xdf32e1e05df2e18f,0xe010e01e77b00435,0x40e11e02c1172e11,0xf110f07071190e1,0x47df110f17142e11,0x16e4df1f31df10fa,0xf535df4774f93df1,0x143f3df491dfe16d,0xd5df10c0df7e56df,0x110f74741c12df11,0x16110411042e110f,0x441041df10fb47df,0x7430e47117117411,0xe46591dff16df644,0x4066df4111e47470,0x4744114417170149,0x1740400e4110c0df,0x1010447470e40e,0x11001100110011,0x4df110100141df01,0x805df16a3df2e19f,0x4f3df00635df32e1,0xdf10e040e7385df4,0x1816df41e11e03e5,0xe11e02c0e1b8f71e,0xdf41191e1d16df41,0x52e15b15b0770026,0x5b757dfc47df110,0xd47df115113da2df,0x1716115af5be47df,0xf1f2df05b7d52112,0xdf5b735df5357f2d,0x2c567765791df691,0x1212112115110211,0x675775469597451e,0x37e133e100e106e1,0x5df1e16e30e10131,0xe10101526df6e14e,0xc13b72721190e140,0xdf16110411042e1e,0x141141341dfcdf47,0xec6447430e471171,0x1194110e471e463b,0x400e41141141717,0x108e10e47440e174,0x2e13137e133e100e,0x5e5df1e141e342e3,0x101326df2e142e1,0xe047741190e140e1,0x32e0915df01e10af,0xe13e0100101e71e0,0x3e090e045e030e01,0x7e10b3e100e108e1,0x2b935df32e1a15df,0xe140e7485df4fc2b,0x6df3e143e16e5df1,0x191e1341e10101a2,0x101040e7b26df40,0x457df2b1100101,0x57df2b1001132b,0x5df521121010102b,0x65005352b2b32bb1,0x101051e0112c5677,0x5469597451e12121,0xe10112c0112c0050,0x102b0102b03e100,0x2e1c15df4e180118,0x1e01e11e82b002b3,0x140e11e02b3e1001,0x42e181808081190e,0x1411d88161104110,0x447430e471171141,0x70194113e462b2b6,0x40400e4114114171,0x11d1e10e47440e17,0x1d15df6e14112bbe,0x104e147741e2b32e,0xe140e101012b6e,0xe2020cc8477411,0x5df872b813cc0181,0xb1df3325df9b77f1,0x1441e72b17170039,0x141d52dfc52df717,0xe0774470e9745005,0xdf11032e13130770,0x13113303e57df857,0x31133a57df957df1,0x2c59e303e3113131,0x1212112115110211,0xe26df5469597451e,0xe106e1092df657,0xaf4df3e1441df3e1,0xd23100e1475df2e1,0x5df1e11e72891df6,0xe1010132e172e19e,0x131372721190e140,0x57df13110411042e,0xe43113114114133b,0x12e43441e3443430,0x4114114171711941,0xe47440e1740400e,0x541df3e100e106e1,0x32e192e1bf4df3e1,0x745c991df5ca35df,0xe142e1ae5df1e147,0xe140e10101d26df2,0xdf13807047741190,0x9bd57df139b31c57,0x39b39b0e2729b4c7,0xf7171440e71710e7,0xdf57141262df162d,0x49945f52df070e26,0xc292df1e7292df77,0xc404402cc828cc8c,0x2b480e452b85141c,0x565df4eb1df9b2e4,0x72721f42df149b88,0x4044005052e08448,0x1e020808082e0948,0x82e0cc1e0151e018,0xb3f3425df2b6002b,0xd65df0a65df9b03,0xf13c5df424df09b0,0x8700204d5df1052d,0x4083e00b00b084c,0x3377df49b40e090e,0x9b80809b167df434,0x6df2e4550e49b1e4,0x36df72724152df75,0x50544c3f9b4eb447,0x2b2b0e03e4836df0,0x9b39b5e0467df3e0,0x6df4c5df050e09b3,0x3df0703df252df95,0x143df936df7002b1,0xe0bc1df0ac1df06c,0x60df1414090406c4,0x472070221c51df42,0x277240c1df756df4,0x1e420e45514120e4,0x42050544352df242,0xf5e0121e0449421e,0x21c1df6d23e0741d,0x50e021212200220,0x23e0952df0200e2,0x20708081e090e04,0x143400477df4140,0x724409400cc0bcf0,0x500544c3f430e427,0x500514352df414e4,0xe00e42e092e4944,0x2b80080708cc02b8,0xe402b02b0043cc00,0x525df49b777e4df0,0xb002b43c1dfc7f9b,0xd42df75c5df41e92,0xdf2e97002b4452df,0xb0090090e00e9d43,0x67df84277280b80,0xf0b367df8248af0b,0xf427722b2e92641d,0xdfbb1df736df725d,0x2a91df936df244c1,0x52df2247c5df41e9,0x13df0e2be5df2445,0x2df98a2df1e90e4e,0x2ce02b8e0990999a,0xdf836df825df4277,0xf3df2e045c1dfcb1,0x52df228c5df41e05,0xdf0090f43df6e046,0xb80b0e0ba2df0aa2,0xf567df1805277280,0x5153751df00b577d,0x41df0b0b667df80b,0x2994df2e95941df8,0xf3c36df925df5277,0x36df535aa1df9a1d,0xf3df5b91dfe36dfd,0x15352df202451e96,0xe95f12df225d5df5,0x151e945995243df2,0xdf9950e950392df9,0x805277280b80b392,0xdf00b677df767df1,0xdf867df885153651,0xf2e985a41df0b967,0x1df09b452772a94d,0xf9bb35df535c3fdb,0xc5df51e95d91df4b,0x5272515242df2129,0x9945995343df2e97,0x51e950492df93533,0x10101010492df99,0x132b00477df2b110,0x21010102b02b1001,0x2b2b32ba25df5211,0x1e952b00c35df535,0x105112b211ac5df5,0x1e039451e1919110,0x67df1306e3095905,0xf0e310e303777dfa,0x57e343000fe3b67d,0x515142df212bc5df,0x1e95022df226d5df,0x95995099599450e3,0x7df11052e10b10b9,0x3551df00b877dfc6,0xbe67dfd67df11511,0x2112191911b41df0,0xa1df3f36dfb25df5,0xdfd35df5358a1df7,0xe95f91dfe91df046,0x1121151102112c51,0x95099599451e1919,0xfde0787df9e09959,0xe0345df09c779e4d,0x2e01e932e0355df2,0xe01e912e02f5df07,0x51dfee030e040094,0xaf3df2e02772ae03,0xdf01e932e0d45df0,0xf5df04f5df4e0dd5,0x40094e01e9012e08,0xfde0887dfbe090e0,0xe0445df0fb11ae4d,0x7585df32e0f55df2,0x1712e02c012e0fb7,0xe090e040074e017,0x7df002b02b02b02b,0xe4df402b006af0f6,0xa3df4c2df436dfb,0x6df47f3df00e35df,0xf007d5df4761df44,0x4e42df746df4c13d,0xb0702b02b0073f04,0xe0d41df0077df002,0x44002b4001400140,0x60061a3df77ce4df,0x6df2e4861df430e4,0x10e4700644c0f464,0x746df0e414352df4,0x40094001e4eb0df4,0x987dfee073f4004,0xe02a3df11de4dfde,0x32e0955df0bf3df2,0x12e0454f77685df4,0xf71516df412e02c0,0x346df44e042e01fc,0xe01e3ae03ee091e0,0xed5df02e32e03032,0x6df212e0606df2e0,0x90e045e0443df2b4,0x2b02b02b02b0e0,0x140e0e41df0177df,0xb9b3b4402b401400,0x4c3f430e460069b3,0xf410e46006464f3e,0x2e4c46df4414961d,0x30dfe04004009400,0x1e3432e03032e01e,0x3b412e0306df2e04,0x90e042e041e043b,0x39e0a87df4e02b5e,0x2e0545df021123e0,0x88885df32e0265df,0xe03034e0fd5df06d,0xa36df1e01212012,0xb87dfbe090e042e,0xfe4df0e00b1e039e,0x32e0365df2e09d11,0xdf2e040b88985df4,0xb81616df412e0d06,0x91e0344e042e010,0xcc080010101010e,0x11400477df4110e,0x9b110f4df1140411,0x63e48430e46006,0x4114114118411441,0xcc3e040040094004,0xe100e1011cc011,0x11401e102b0102b,0x665df12b002b3e18,0x9be1001488432e1,0xfe01141080400110,0xd23e030e0487df05,0x2e0645df025c2df6,0x6da85df32e0475df,0x32e00e5df06d74f,0x543df2356df212e,0x90e042e0b36df1e,0xa77df0030303030e,0x400587df4140e030,0x43002e3440340143,0x60060e431e43430e,0xdf44140e0df410e4,0x40040094002e4456,0xe030e0687df06fe0,0x9d6c2df9d1f4df3,0x6c432e092e0745df,0x6df2e01e5df046c,0x41e046c6c412e0f,0xfcb77df0090e042e,0xdf3b2b02b010b10b,0x5df35c33e5c3ba45,0xdf5c116dff13dfce,0xc716df15c15c1216,0x936df3b3b6c7c0e6,0xdf45c06c0046df6c,0x6df6c5c4995c9456,0xc6c05c0115c01085,0xc77df00101010106,0x1100110e0f41df0,0xe42002211211011,0x94114410023e4743,0x94004411411411,0x1051df9e12e04004,0xf956df27e100e101,0x432e1275df120a1d,0x2e145e1de5df1477,0xe141427400e1019,0xdf2e0277209fe019,0x2e070477432e0375,0x2e041e0427412e09,0x2e01e10afe090e04,0xe0101e732e0475df,0xe090e045e01e1013,0xf2e01e1ae015e011,0x3032e0875df0775d,0x5e01e1014e0101e7,0x80708080e090e04,0x900151df0e77df0,0x5df3a3df773f4df9,0xd5df1e98f3df00f3,0xe9023df700ee5df8,0xf10b2e10b10b0902,0xdf1919175f0bf77d,0xf145df4a3df114f4,0xe99f3df1a1dfa56d,0x9191622df19d5df1,0x1fe3187df7e31e91,0x5e97722df7bd5df0,0x5df01fe3287df7e3,0x10105e97822df7cd,0x51df0d87df001010,0x3df11905df101004,0xf4cf3df00945df8c,0x3e5df484f77c85d,0xf41b8f71e56df410,0x10b10b0f8f70f56d,0xf1919130bbc10b2e,0x766df7a3df11666d,0x66df1e9df3df2b2b,0xa4df1e9191912b18,0xbbc12b2e1a83df1a,0xdf11076df1718132,0xf3df2b2b276df8a3,0x6df644df77376dfe,0x1a22df2b1676df57,0x1332b77876df1717,0x1313133bc132e133,0xf12b1d76df6e3113,0x2b88f76df181e76d,0x22b2586df24e30e1,0x3bd86df2a74df22b,0x31311ac84df3b828,0x1e13a3a3a32330e1,0xb1dc1df4b0a6df12,0x3b21212121214b14,0x6df20e30e1592df2,0x6df2b74df2020298,0x1487df00a6df1c8,0xf384df284df184df,0x8e96dfe86df2484d,0xe131d84dfb84df82,0xdf096df35bf32330,0x296df524df311196,0x2df21896df2394f3,0x6df20e312122e1b2,0x9f1b96df692df2f9,0x686df51e32b2ba11,0xdf50e35e3df21512,0xdfad54df68586ba6,0x2b0e3a328d3a3ea6,0x3df2b23a3a332ba,0x3b2b60e38cf2b523,0xe06565623b252256,0xe3df21512986df50,0xf68586ca6df54e36,0xe03037c2df32e54d,0x300fa6dfda6df330,0xb6df53a4f36724df,0x23df0025c22df006,0x50533062ab6df2d,0xfa86df1e0cd0df06,0xc3dfcc3df1e1c86d,0xf2e31e08cfda6dfe,0x54df1e81c6dffb6d,0x196df096df254df0,0xdfda6df9a3df31e1,0xe030ff3df31e0fa6,0x6df924df824df330,0x44df30e835c6df4c,0x2df008c6df7c6df7,0x1819c6df10011e2,0xdf0808080ac6df33,0xfa6dfdc3df11b86,0x924df824dfff3df0,0x54df880c6df834df,0x2df00ec6dfdc6df1,0x181fc6df10011f2,0x8080800d6df8d8d,0xdf41410e43344844,0xe14df0e42b0e45c3,0x43a3a3a3a3a3a0e4,0x8403df8ed6df2e43,0x6ebf0d1df0f6df86,0x1e6df60e42e6df44,0x2e43e6df446032df,0x86df60e80e44e6df,0xdf4c3df1618e6dfe,0xdf60606ca6df66c3,0xf6df81c6df6f14,0x44dff34df06687df,0xdf0e3244df144df0,0xa1df3638c2df3296,0xf3835c6df4c6df33,0xe6df6330e833a24d,0x232df132dfae6df5,0xf86e23df886e6df6,0x660e3843df68de6d,0xdf86792df66ee6df,0x3119a6df29f68fe6,0x2b32b6df311596df,0xf12b1e1383fd6df3,0xdf18181dbf2b487d,0xf181a07df12b1907,0x2b88b07d]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2:=[[w0,w59,w1,w2,w3],[w0,w50,w1,w2,w3],[w0,w119,w1,w60,w2,w3],[w0,w119,w1,w2,w5,w3],[w0,w119,w1,w2,w3,w61],[w0,w6,w1,w44,w2,w3],[w0,w6,w1,w2,w5,w3],[w0,w6,w1,w5,w3],[w0,w154,w1,w2,w5,w3],[w0,w28,w1,w2,w5,w3],[w0,w1,w44,w2,w3],[w0,w1,w60,w2,w5,w3],[w0,w1,w88,w2,w5,w3],[w0,w1,w14,w2,w62,w3],[w0,w1,w14,w2,w5,w3],[w0,w1,w2,w165,w5,w3],[w0,w1,w2,w62,w3],[w0,w1,w2,w5,w26,w3],[w0,w1,w2,w5,w824,w3],[w0,w1,w2,w5,w41,w3],[w0,w1,w2,w5,w80,w3],[w0,w1,w2,w5,w3],[w0,w1,w2,w5,w3,w61],[w0,w1,w2,w5,w3,w112],[w0,w1,w2,w5,w3,w16],[w0,w1,w2,w5,w3,w49],[w0,w1,w2,w5,w3,w167]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 1824) (nx := s13_x_6) (decHints s13_P 1377 [0xf8d311cc6df6c6df,0x32b34b6df311696d,0xbc12b1e13830e6df,0x12b1e07df1818133,0xb88017df181f07df,0x11796df3114f6df2,0xe1483432b35b6df3,0x2d1df2b687df12b1,0x1412b1417df13141,0x33e133e131488418,0x12b6e1c07df8e15e,0xe8182e12b9e12b6e,0x13130031e10e01,0x10e02b7e11e30e1,0xe0117df2e15d1df,0x1001e180e180e101,0x108081303e10100e,0x1317e32e13108110,0x517df5e140e12bbe,0x2b2e11e82b803fe1,0xdff17df886df5131,0xdf5bf2df8f2df257,0x2b54b114b2112193,0x2b2606f127df652b,0x7df50e132c2c4b2b,0x2b11273df68586a1,0xf12112b22b0e12b1,0xcf11513c0df2e27d,0x514b16112c4bacf9,0xf3227df986df5656,0x5211235cf2df9f2d,0xa1df0927df06b6df,0xc6df7c6df004df54,0xdf6334dfb24df00d,0x3df0e10e06f2f727,0x53df953df653df55,0x73df68586b17df5a,0x432df0137df0103,0xdf1211e00e1532df,0xdf52c2c0162f2037,0xdf009f5d27df0427,0x786df0dd0df06892,0xf093dfaf2df327df,0x8c6dfaa3df11896d,0x34dfc24df11ec6df,0xdf22fb27df5e6df4,0x5cf532df432df844,0xfb53df853df753df,0x73df13fc27df917d,0xf12e0df1237df111,0xdf63f337df1d17d,0x11ed0df1827df15c,0x20021e132e1c86df,0x4df886e6df110011,0xe0acf9cf110e094,0x180e1a37df3e1301,0x101632df010e01e,0x1020212c0183e10e,0xdf1c31ce86df2010,0xf047df2211232ec2,0x1fc6df9c6df25a1d,0x26886534dfd24df1,0x3df20202b17df288,0xdf1c0101a37df262,0xdf21d17df20e1033,0x20e1d118284e1732,0x116992df62247df6,0xfba3df11996df118,0x7b6df9e3df118a6d,0x887e6df104df2b2b,0x2b1027df1e1a44df,0x2bbc12b181f37df1,0x12b88357df181813,0x3002b32e1aa6df2e,0x838634df13101011,0x100f27df2b110e03,0xe0057df2b6e1003e,0x457df2e1b52df010,0x1180e180e1010e0,0x33e1310101080813,0xf01fe11e33e11e31,0xdf01101a57df957d,0x57df0e10102e1062,0xcd57df130e180e1b,0x57df21e1a92df1c1,0x4377df0e429c2dfc,0x2c6df52b2b544abf,0x52df414e4024df88,0x4723df2825225147,0x43cc4482e4067df4,0x42b4cc2b5bcf850e,0x2dfd57df20e42b4e,0xf3167dfca6df52ac,0x467df0535bbf6c1d,0xd6dfac6df204df50,0x886734dfe24df000,0x5852df212b17df56,0x25832df00427df51,0x62367df82f23df00,0x1dfd51df885943df,0xc1e0061dff51dfe5,0x80060085800ccc,0x6006ca3df11b96df,0x883688381c6df6,0xdf00827df6688688,0xe18811a37df61c32,0xbcf61181161000,0xe80060068cc0e086,0x11c96df000e82e00,0xdf2b2b8b6dfda3df,0x4124df113c6df304,0x142e12b1527df488,0x4488432b1bc12b18,0x1e3039e0301e3181,0xe0e37df6e0927df0,0xc0dfb77df047df12,0xe0467df4e0a43df6,0x1e10080e0a77dfe,0x1e3834df033e032e,0xe02e12e01016e010,0xe080088e05d1df3,0xe0ad6df8e01e1008,0xb44df1c1cae6df32,0x1e1018e0137df010,0xe0c77dfee05cf3e0,0xf24df7e01e10080,0xd6df0bd6df0a34df,0x101e8544df032e0c,0x1013e013e0237df0,0xe089e0b52df3e01e,0x8cf311d96df0080,0xf3001d6dfbc6df30,0xf9cf383be6df834d,0x47df100115cf00ac,0x808080bcf3301811,0x31010113002b1e10,0xf13883ce6df828f1,0xe1001132e15f6d,0xb108802b8130ce10,0x11f92df100110012,0x100477df1e101104,0x383e386e30e01001,0xdf1cb27df727df4e,0xdf35e81cf32df932,0x31e80e310e313647,0x831e800e303b67df,0xb6df1e138300e303,0x404df6a1dfb77dfa,0x6df11e8de6df83e1,0x7df037df1132e17f,0x7df810b5e18ae133,0x67df1d67df11e836,0x6e17a2df100e101e,0xc1cf96df18100e10,0x8ee6df67e0ea3df1,0xdf032e09f6df060e,0x60e8247df65e0d27,0xe082e012e0747df0,0x34df7e01e10804f,0x1e8fe6df8c34df0,0x32e0bf6df0af6df,0x103e15e010c44df,0xe0800f92df9e012e,133]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := (s13_d_7_0 ++ (s13_d_7_1 ++ s13_d_7_2))
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append s13_l_7_0 (LevelN_append s13_l_7_1 s13_l_7_2))
def s13_x_7 := toC16 s13_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_7 : 539 = s13_d_7.length := by decide +kernel
def s13_d_8:=[[w27,w4,w0,w1,w2,w3],[w24,w4,w0,w1,w2,w3],[w65,w4,w0,w1,w2,w3],[w9,w0,w1,w2,w3],[w17,w4,w0,w1,w2,w3],[w8,w4,w0,w1,w2,w3],[w18,w4,w0,w1,w2,w3],[w33,w4,w0,w1,w2,w3],[w22,w4,w0,w1,w2,w3],[w20,w4,w0,w1,w2,w3],[w42,w4,w0,w1,w2,w3],[w43,w4,w0,w1,w2,w3],[w82,w4,w0,w1,w2,w3],[w148,w4,w0,w1,w2,w3],[w63,w4,w0,w1,w2,w3],[w83,w4,w0,w1,w2,w3],[w57,w4,w0,w1,w2,w3],[w4,w13,w0,w1,w2,w3],[w4,w15,w0,w1,w2,w3],[w4,w11,w0,w1,w2,w3],[w4,w0,w119,w1,w2,w3],[w4,w0,w6,w1,w2,w3],[w4,w0,w28,w1,w2,w3],[w4,w0,w1,w60,w2,w3],[w4,w0,w1,w88,w2,w3],[w4,w0,w1,w14,w2,w3],[w4,w0,w1,w2,w5,w3],[w4,w0,w1,w2,w26,w3],[w4,w0,w1,w2,w41,w3],[w4,w0,w1,w2,w3,w61],[w4,w0,w1,w2,w3,w112],[w4,w0,w1,w2,w3,w16],[w4,w0,w1,w2,w3,w49],[w0,w1,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := levelStep_fast (nl := 539) (nx := s13_x_7) (decHints s13_P 2321 [0xdf993399d91df933,0xdf0e9422df0e96e1,0xdf0e9942df0e9022,0xf341f838375e3542,0x73f0f70f93993890,0xf91e399340f3b0f3,0x2e960f2e97a0f731,0x930e9e91df93921f,0x2df99be1df93930e,0x2df0e9a42df0e9b1,0x8770b80b80b0e944,0xf2e98b2f0b71f80b,0x44fd2fe1f77f5f01,0x7e2ff1f1e9c2f51f,0x3e934f2e924f761f,0x62dff91df9939e5f,0xdf93930e9bc31e94,0xdf0e9522df0e9ae1,0x80b0e9042df99f12,0xb22f80b8770b80b,0xf7794f84f2e9802f,0xe974f81ff2fa4f64,0x954f2e9712f706f1,0xbc3bcbc2e39c0f2e,0xcbc3bcbc3582df1e,0xb4f333f368f388fb,0xf53f52f390f342f3,0x8fb2f56f43fc4f36,0x20f02f0b0df46f7,0xa8f3091f00a1df03,0xdf3b0df00d1df86f,0xb0df03f0622df0c0,0x62f98f0330612dfe,0x3030052df63f909,0xb4f06c0df002b02b,0x5b0df376f2b02b00,0x8b0df0e3086fa8f3,0xf00db0df340f3ecf,0xf51f5c0dffcf6b0d,0x1df030081f0b8f66,0xdf3b0df03023f01a,0x8d1df6d0df3038d0,0xfd6f0802dfd4fb6f,0x4e0dfc6f96f0d52d,0xdffd0df90f52df9,0x2b0c42dfd42dfed,0xdf39f002b02b02b,0x2b073f036f0e4f7e,0xdfc8fcd0dff8f2b0,0x7d0dfe8f0009f0d0,0x4fb6fa6fa0f2e0df,0xdfdc0dfd8fd6f0d,0xdf72f61f29f19fec,0x3a1df030012f0dd0,0x35f0df98f03032f0,0xdf96f06d1df89f30,0x2df922dfef0dfaf0,0x8f0df7f0df13f036,0x4f4990412df312df,0x2b02b02b0042dff,0x90020f0ff0df002b,0xe0dfbf0df1f0df40,0xf40f0df0079f69fd,0xdf00e6f421f9999,0xf4f44e5f99f6f4ee,0x14a1df1319c0f990,0x9b1df83fc9f3115f,0x42df211df07f1331,0x1a22df011df03f1b,0x3c22df79197901df,0x68f3411df132e131,0xf0e3183fc9f13131,0x3d9f35b0df317fb9,0x17171c8f1f01df37,0xf131de0df77111df,0xf1562df6a1dfe21d,0xf07f1bc3e11df125,0xc1df021df313321d,0xf421dfd52df1af11,0xdf745f1802df521d,0xf0af791062df9a21,0xe12d12d722df822d,0x7f12df9f11b21df0,0x11df1712d1c4f2d3,0xdf27f121dfe9f11f,0x1df7755fb11df6b0,0x1af1521df421dfc1,0xf17ec0dfdc0dfd8f,0x77721df124f7d21d,0x9f18a1df131ee0df,0xf3133af901df131a,0xdf45f1991b3f731d,0x31df13f1e42dff31,0xdb12df4af4512dfc,0xfbd5af1bd2e1bd1b,0xdf11631df1914178,0xdf66f041df47f431,0x1df460f992af4531,0x4f9914af4172f1b3,0xe3454f99e31df493,0xe3f42df0e39b1dfa,0x1e3162df91e3f7f0,0xe375f7e32f1df3cf,0xff41df6af5e3b9fa,0x51dfd41dfe9f0d0d,0xdfe41df431dfe1f0,0x62df2e369f64f151,0xe3b22df3e3bc2e36,0xf91e30d1df33c3f0,0xe1df0f1df1e3262d,0xb0dfee3d51df9e3f,0x8fa51df751df1e38,0xfc2f8af85fb11dfe,0xf74fc51df7af531d,0xf3343e340e340f0d,0xf3340c1df334d22d,0xdf347d1df334152d,0x340e3761df7e36e1,0xf561df92e345e343,0x944994c11dfa6fb1,0x15f131aaf12e3149,0x3391f133171df131,0x11e311e39133baf1,0x1313133671df131e,0x57f12b1caf6e3113,0xbceaf12b88daf181,0x1dfa71df3133aaf1,0x2df2b871df133199,0xdf15a1df2b23f125,0x3137a1df89198971,0x1df13bc31eaf1311,0x1b71df13131bc338,0xd71df32b3c71df31,0xf12b177fe71df383,0x2b8887f18193ff9,0x171df1582dfbca3f,0x871df1891df03130,0xb91df025f1e22df0,0x5bf0919095f1330,0xc30a3f0301010101,0x97f311faf1010b,0x1bf881df3830bf3,0x80a5f1812bf173f0,0xdf0b3133baf19910,0x1f22df1971df1791,0xf0b95f1a91df1a9f,0xe344bf0b32f1352d,0xbc3491df132e1310,0x311e81df93391341,0x3091df432b3f81df,0xf412b1191df470f9,0x993bf4101f91291d,0x5f1df1b1df33484f,0x41df33f62df762df,0xdf2e3aafe61dfbca,0xf6b1df3b71df34b1,0x3c7f3faf88f3862d,0x311df83fc9fe81df,0x7b1df6bf9a1df0e3,0xf3b0df2b0df652df,0xfb7fc1fb61dfa61d,0xdfc61df9d1f9bb1d,0x83fc9feb1df33d61,0x37bf376f3fa1df33,0xff8f8b1df8bf3f0f,0xff5fcb1df9bff11d,0x4fdb1df5b1df631d,0x2f08fbbf331f0df9,0xfbc941df33072df8,0x8d338d3171df071d,0xbf3c71df3bc1df33,0xbf397f33f3a62dfd,0xdf86fa8ff81df3e,0xfcc1df6bfaa1df3c,0xf551df07f35f632d,0xc1df5c1df0e3651d,0x861df9a2f92d1df6,0xe317f3fa1df961df,0xbf3386fa8f5d1df0,0x9ffc1dfcbf3b0f3a,0x3d1dfac1df121df0,0x4ffbfdc1df47fd2f,0x9f1dffd1df3479fa,0x41df33172dfd62df,0x31e1df2e3baf4bc8,0xe62df3e1df3d71df,0xdf43e7f940bf42f3,0x2dfd7fb7f40e9091,0x1df351df901df483,0x2df4e1df6c1df445,0xf51dfe51df98f485,0xf3abf3d9f37bf334,0x1df0cf340e90e3ec,0x91cf9455f7d0df5e,0xe399f492cf942af4,0x131272df11331312,0x72df13133372df13,0x1df16e3111e31334,0x1df331811df1314f,0x4cf3319c0df3316f,0xf12b1af1df319331,0x2b88cf1df181bf1d,0xf32ccaf2caf1df2c,0xdf572df132df002d,0x67fbc601df32ca72,0x12df102df2c871df,0x2df2c77fe71df2c0,0x72df672dfe02df50,0x2c1bf881df52f2c7,0xfa7f191df2c902df,0x1df611df3202df6b,0x302df8bf3b41df71,0x602dfcbf6aff01df,0x2df0cf751dfdb0df,0xd4fb6f561df31fa0,0xf521df421df0e0df,0x2dfef1dfdf1df65,0x741df641df914f9b,0xf112dff02df702df,0xf521df421dfd4fb6,0x1f212dfc02dfff1d,0xdf402dfb31dfe2ff,0xbf1df1de6f06fd02,0x437332df73457f1d,0xdf1d93f771d971df,0x2bf43f1d972df912,0xf4291df49c12df94,0x79bf34511df737b7,0xa12dfac1dfd41df7,0xdf40e9499485ffcf,0xdf796f4c52df7ef1,0xf1df141df4af4031,0x40e9d12df9719f7f,0x3f6f49e12df944af,0x31bc311bc3272df1,0x72df13eafbc1eaf1,0x114b1df13131bc3b,0x5f1314c1df3c1df3,0xe1df32b3bc1df331,0x12df102df3313731,0x2b1717b21df12b10,0xf159f2bd3f1032df,0xa9f19791232df725,0x33e13132b77432df,0x133c72df13313131,0x1be31eb1df331313,0xd0df1302df3311df,0xf331532df317171c,0x9331732df331ce0d,0xccbf0df77932df31,0x32dfccdafcccf1df,0x2dfa32df3487fcc4,0xf3cc082dfd72df55,0x32dfcc95f4bc1b0d,0x94a5f46fcce72dfb,0xf5b1df3bf49142df,0xf4e41df111df932d,0xf7c0df3c32df6c1d,0x8f5cfdc1df348c0d,0xdfef1df449947afb,0xae0df49fb52dfe32,0xdff32df402df45f4,0x9242df94721dfdd0,0xdff4f40e9e31df4,0xf4f40e9342df9df,0x71df1bc0372df1bc,0xdf1bc0b72df1bc06,0x3f0bcbc30bc30381,0x682df1bc0a3fbc0a,0x116b1df491df1bc0,0xd1df9d1df300dbf3,0x1f030cd1dfbd1dfa,0x1df161df061df339,0xe02df502df3833e,0xd3f0712df1139f0,0x81912df131df123f,0x2df8080b32df3301,0x30303032f0989045,0x3030300306cf0030,0xe305d1df4e303030,0x12df327f00602df7,0xa12df331df330308,0xdf0041df44f952df,0x2df30f2f05cf33c0,0x1010101030933075,0xf030053f0382df00,0xdf1010d81df030d3,0xfc1dff41df118b1,0xed1dfdd1dfa51df0,0xe1df3461df03f030,0xf02df702dfb1f775,0x5f11af1d6f0112df,0x6f0e0df017171af6,0xa52df7070f32dfd,0xc3472df1313f0979,0x31bc3682df132e1b,0x311c7f9bc1913393,0x93993e7f932b3ebf,0x902df339131ce1df,0xf11991c12df912b1,0xf9341df19191122d,0x9191642df2e9142d,0xe3782dfae3001df9,0xdf7a02df4e3907f,0xf2e3222df31e972e,0x2e3742df31e9441d,0xb2e10b10b39305f,0x1919156f0b882df1,0xb1df591df1319131,0x2df3d1df051df11c,0xe91cf98af5c0df95,0x2df399131de1df2,0xd21df129f1212dfc,0x41df1910e9d12df9,0x842df2e9242df991,0x800e9201df99191,0xdf0982df0080708,0xdf0309030909000b,0xf151df77db1df691,0x2e92cf9c51df00fb,0xd02df399030ee1df,0x22df2e9e12df9700,0x42df9541df990903,0xf1e9df0df0900e93,0x5f411dfc72df862d,0xdf6c0df6cfa62df7,0x2dfc62dfb62dfd51,0x2df361df9afa1f28,0xf761df41f782dfe6,0xdf382df772df672d,0xdf872df37fe4f7e0,0x972df231df16f482,0xf0ebc5af71f882df,0xf0df22f982dfe72d,0x6fdcfa82dff72dff,2]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 34 = s13_d_8.length := rfl
def s13_d_9:=[[w4,w0,w1,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 34) (nx := s13_x_8) (decHints s13_P 42 [0xcd2fbcb2fbcc2fbc,0xfbc64f44fbc51fb,0x4fe5fbc81fbc61f4,0x71f34f31f70ff1f2,0xfd1f12fe1f41fa0f,0x5ff0f21f02f01f14,0x54fe2fb0fa2fc0ff,0x60f90f]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def stop_T : Nat := 8624243406948772524
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,0,16),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (281470681808895,10,[2,0,5,3,1],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
def stop_Z : List SliceD := [(281470681808895,10,[2,0,5,3,1],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[62],[63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4611686018427387904]
def stop_QM : List Nat := [9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 1 1 1 2 1 1 stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0]]
def stop_d_10:=[[w4,w0,w1,w2,w3,w837]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [0xcafe0]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 8624243406948772524
def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [0, 10]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [8, 11]⟩, ⟨.or, [14, 15]⟩, ⟨.not, [12]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 6) (p2 := 7) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127564__k13

theorem PEqualNP.Outside.V_meta_127564__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8624243406948772524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8624243406948772524 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127564__k13.upper, PEqualNP.Outside.V_meta_127564__k13.lower⟩
