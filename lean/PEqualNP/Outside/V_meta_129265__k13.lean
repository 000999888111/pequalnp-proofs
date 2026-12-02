import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129265__k13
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
def nm1OK (T p0 p1 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 &&
  Nat.beq (Nat.land p0 p1) p0 &&
  T.testBit p0 && !(T.testBit p1)
theorem tooSmall_one_not {T Tp V p0 p1 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm1OK T p0 p1 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm1OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨hp0, hp1⟩, h01'⟩, ht0⟩, ht1⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have oneNot : 1 ≤ C.gates.countP isNot := by
    by_contra hlt1
    have h0 : C.gates.countP isNot = 0 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
    have hw : (C.wires (x p1)).getD C.output false = true :=
      wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
        ((eval_bit p0 hp0).trans ht0 ▸ rfl)
    have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
    simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 1 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_direct {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp V)
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
theorem tooSmall_split_mono {T Tp V : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (h0 : T.testBit 0 = false)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hm : LowN false [0, 1, 2, 3, 4, 5] Tp V)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 1))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have hsum := countP_split C.gates
  rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with hz | hpos
  · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp hz g hg)
    obtain ⟨k, hk, run⟩ := physical hB' false C legal (fun _ => hno) (Or.inl h0) correct
    exact excludes hB hm k (by omega) (hTpEq ▸ run)
  · obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
    exact excludes hB hf k (by omega) (hTpEq ▸ run)
def w0 : Nat := 17361641481138401520
def w1 : Nat := 18446462603027742720
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446744069414584320
def w5 : Nat := 14757395258967641292
def w6 : Nat := 18432388630850633676
def w7 : Nat := 18422818335611355050
def w8 : Nat := 18432107379212156928
def w9 : Nat := 18085043209519168250
def w10 : Nat := 18442521884633399280
def w11 : Nat := 18084767257870336000
def w12 : Nat := 18229723555195321596
def w13 : Nat := 1085086035472220160
def w14 : Nat := 17361641477096079360
def w15 : Nat := 18446687779573189836
def w16 : Nat := 70369817935872250
def w17 : Nat := 18446742978492890880
def w18 : Nat := 1084258154755919628
def w19 : Nat := 3689292520605548544
def w20 : Nat := 6148820867675914240
def w21 : Nat := 18445883091680293104
def w22 : Nat := 18422537230001766400
def w23 : Nat := 281470681743360
def w24 : Nat := 17294086455919964160
def w25 : Nat := 18374686483949813760
def w26 : Nat := 361695345157406720
def w27 : Nat := 67555025218437360
def w28 : Nat := 14355223815585792
def w29 : Nat := 5787213827046133840
def w30 : Nat := 6144035793070718976
def w31 : Nat := 12288259087233755784
def w32 : Nat := 17361376567555522560
def w33 : Nat := 47851476196393130
def w34 : Nat := 71776995251257548
def w35 : Nat := 723401728380766730
def w36 : Nat := 1083695196212432650
def w37 : Nat := 18085032171453214960
def w38 : Nat := 18422537230001831850
def w39 : Nat := 12297641735351828480
def w40 : Nat := 57421771435671756
def w41 : Nat := 18446727516610621680
def w42 : Nat := 6144129543616877892
def w43 : Nat := 17362220992485851136
def w44 : Nat := 18441677528422547456
def w45 : Nat := 12659248767391674286
def w46 : Nat := 18441865175543753386
def w47 : Nat := 18070969245931993800
def w48 : Nat := 361419384918639876
def w49 : Nat := 1084241610541891584
def w50 : Nat := 17339123139398922400
def w51 : Nat := 6158391016886304768
def w52 : Nat := 71776119077928960
def w53 : Nat := 18446727516610560000
def w54 : Nat := 18158790778715962368
def w55 : Nat := 18062524867779689130
def w56 : Nat := 9570295239278626
def w57 : Nat := 1080880403494997760
def w58 : Nat := 868082074056920076
def w59 : Nat := 18084954904991541930
def w60 : Nat := 12295014589755599520
def w61 : Nat := 4919131752989213764
def w62 : Nat := 13775712468136176
def w63 : Nat := 2459565876494606882
def w64 : Nat := 3674993371882992384
def w65 : Nat := 18084480250975681272
def w66 : Nat := 3688504376926679856
def w67 : Nat := 18445320141726740720
def w68 : Nat := 11574427654092267680
def w69 : Nat := 280375465148160
def w70 : Nat := 14699973487531969536
def w71 : Nat := 70932776479359228
def w72 : Nat := 225176545447116
def w73 : Nat := 18389322083230547712
def w74 : Nat := 18085043205308416000
def w75 : Nat := 12659337080509235200
def w76 : Nat := 12649678472152395660
def w77 : Nat := 17348130476094714048
def w78 : Nat := 12320347724212513530
def w79 : Nat := 18377781652132396810
def w80 : Nat := 2814792717434890
def w81 : Nat := 14757170082422194176
def w82 : Nat := 17365863605790044400
def w83 : Nat := 17339686097942409378
def w84 : Nat := 17362485914911113216
def w85 : Nat := 17216961135462248174
def w86 : Nat := 18229710309516177648
def w87 : Nat := 18229445395933298688
def w88 : Nat := 4289396650
def w89 : Nat := 17723071912712929280
def w90 : Nat := 12288071586141437952
def w91 : Nat := 37529424241186
def w92 : Nat := 3689348595698578176
def w93 : Nat := 18446743854666219468
def w94 : Nat := 4042322160
def w95 : Nat := 18446744073709486080
def w96 : Nat := 17347865768670265344
def w97 : Nat := 18445899635894321148
def w98 : Nat := 12297791853048793224
def w99 : Nat := 18442240478376099840
def w100 : Nat := 14700029562624999168
def w101 : Nat := 14738254668489084040
def w102 : Nat := 18226345803934399728
def w103 : Nat := 17578658688232845552
def w104 : Nat := 375769093996216320
def w105 : Nat := 18070693509031526400
def w106 : Nat := 18084767257870400250
def w107 : Nat := 18084469221499662576
def w108 : Nat := 9757796331596458
def w109 : Nat := 17723055351319032048
def w110 : Nat := 12649485456322068480
def w111 : Nat := 17723336826295808240
def w112 : Nat := 6148627697226764368
def w113 : Nat := 15914838024376868060
def w114 : Nat := 14973571339666640844
def w115 : Nat := 4222124651642880
def w116 : Nat := 18445843354642861260
def w117 : Nat := 18394107449893519172
def w118 : Nat := 18432332555757604044
def w119 : Nat := 14771525306237779968
def w120 : Nat := 18374950366740541440
def w121 : Nat := 17361641477101322320
def w122 : Nat := 14636694493986816
def w123 : Nat := 17361376567555584240
def w124 : Nat := 18446446041633845488
def w125 : Nat := 18376093858833694720
def w126 : Nat := 18376374234298842880
def w127 : Nat := 5796977146705674240
def w128 : Nat := 1098596834357477376
def w129 : Nat := 1083678660588339200
def w130 : Nat := 17362204439681888498
def w131 : Nat := 13889313184910721216
def w132 : Nat := 1152640029898506240
def w133 : Nat := 17294087486712115440
def w134 : Nat := 264913582878960
def w135 : Nat := 12249977906276641280
def w136 : Nat := 17364456273855836410
def w137 : Nat := 6147507294877799760
def w138 : Nat := 17365598692207165440
def w139 : Nat := 6076574518398440532
def w140 : Nat := 1083695200249511850
def w141 : Nat := 4210752250
def w142 : Nat := 18422818331321958400
def w143 : Nat := 1084523081223638796
def w144 : Nat := 18436699283368202320
def w145 : Nat := 12659243252653664938
def w146 : Nat := 1151813179974356988
def w147 : Nat := 18420003542893920160
def w148 : Nat := 17362783942439403520
def w149 : Nat := 1084821113299406606
def w150 : Nat := 18378908608601456640
def w151 : Nat := 17361640450346250240
def w152 : Nat := 6124988953138320640
def w153 : Nat := 18445336677350834170
def w154 : Nat := 18446463479201071308
def w155 : Nat := 18446518884279202608
def w156 : Nat := 14758239683897969868
def w157 : Nat := 70932724939751664
def w158 : Nat := 13527593556008217258
def w159 : Nat := 18432372086636605632
def w160 : Nat := 18085048732847112192
def w161 : Nat := 18446744073706143744
def w162 : Nat := 17361641481138339840
def w163 : Nat := 18085043209519104000
def w164 : Nat := 18080263658241916928
def w165 : Nat := 275951648832250
def w166 : Nat := 18014674465325120250
def w167 : Nat := 18017488184300730890
def w168 : Nat := 18080539541171272426
def w169 : Nat := 12288352837779914700
def w170 : Nat := 1084522862180368332
def w171 : Nat := 723390690314813440
def w172 : Nat := 22782911724974320
def w173 : Nat := 5787390436101386480
def w174 : Nat := 18441958926089912302
def w175 : Nat := 17506321826814554866
def w176 : Nat := 9838263505978427528
def w177 : Nat := 11574515958619894000
def w178 : Nat := 723578337436019370
def w179 : Nat := 18446650250148948650
def w180 : Nat := 17577817561837401072
def w181 : Nat := 216176080698999552
def w182 : Nat := 2852313551741482
def w183 : Nat := 3002396888967850
def w184 : Nat := 18442465603381939392
def w185 : Nat := 56281251459888
def w186 : Nat := 281406257299440
def w187 : Nat := 12297679264776069666
def w188 : Nat := 17361654726817545468
def w189 : Nat := 14771750482783227084
def w190 : Nat := 18158777584576425984
def w191 : Nat := 17510262536618963712
def w192 : Nat := 281251638476748
def w193 : Nat := 17339702624976568234
def w194 : Nat := 4768513211298032
def w195 : Nat := 17363048873454469120
def w196 : Nat := 18422801799987261600
def w197 : Nat := 18070974760670003148
def w198 : Nat := 281105609588650
def w199 : Nat := 361413870180630528
def w200 : Nat := 18070881010123844232
def w201 : Nat := 17361658034195005440
def w202 : Nat := 17339139675023015850
def w203 : Nat := 18080451305363122858
def w204 : Nat := 12659055605532459008
def w205 : Nat := 18436892453817352192
def w206 : Nat := 1107604033614315520
def w207 : Nat := 1083959766197927850
def w208 : Nat := 17338858569413427200
def w209 : Nat := 13889366167627297008
def w210 : Nat := 5787125522518507520
def w211 : Nat := 17362485906068730096
def w212 : Nat := 3472328296227680304
def w213 : Nat := 17361553176610775200
def w214 : Nat := 768438411859724970
def w215 : Nat := 18446726485818470400
def w216 : Nat := 17307597460963651632
def w217 : Nat := 191968863329059498
def w218 : Nat := 18082228416801733360
def w219 : Nat := 12297266423929547432
def w220 : Nat := 144680345676153346
def w221 : Nat := 18384537154654240546
def w222 : Nat := 14766965554206919918
def w223 : Nat := 12153149036796881064
def w224 : Nat := 66992066674950382
def w225 : Nat := 18374403900871474942
def w226 : Nat := 3684563667122271010
def w227 : Nat := 12297679256186135072
def w228 : Nat := 12297828652328593920
def w229 : Nat := 12249978052305529378
def w230 : Nat := 18389266008137518080
def w231 : Nat := 12297829339523361440
def w232 : Nat := 3689348801857008432
def w233 : Nat := 18446744009285042160
def w234 : Nat := 18398611118241414996
def w235 : Nat := 216453157629263616
def w236 : Nat := 18230554734446506224
def w237 : Nat := 17510259238084079616
def w238 : Nat := 18393901841219077188
def w239 : Nat := 3674937296789962752
def w240 : Nat := 14738310889611001770
def w241 : Nat := 71777149870080240
def w242 : Nat := 3746713415867891712
def w243 : Nat := 14757451334060670924
def w244 : Nat := 18389041707765399552
def w245 : Nat := 13522827173100698538
def w246 : Nat := 12658122850304700330
def w247 : Nat := 18422724877122972330
def w248 : Nat := 217017207094444032
def w249 : Nat := 18442505391958978800
def w250 : Nat := 18422801799987200000
def w251 : Nat := 14620137398403072
def w252 : Nat := 18445320141721436160
def w253 : Nat := 18062249259812192170
def w254 : Nat := 18412967080793669546
def w255 : Nat := 18445883091677085696
def w256 : Nat := 18446462603027804400
def w257 : Nat := 18084767257870397680
def w258 : Nat := 361695340862375172
def w259 : Nat := 18446744073625272320
def w260 : Nat := 361976815754936320
def w261 : Nat := 18084767601467719760
def w262 : Nat := 14636694497329152
def w263 : Nat := 17723055348623081472
def w264 : Nat := 18084204307916847864
def w265 : Nat := 18052942993308577792
def w266 : Nat := 18085043205476846090
def w267 : Nat := 361695121819107276
def w268 : Nat := 18432112893950166276
def w269 : Nat := 18446738554676510720
def w270 : Nat := 17709279638850895872
def w271 : Nat := 18085032167242465280
def w272 : Nat := 18062513829713735840
def w273 : Nat := 17709544346275344576
def w274 : Nat := 18084485765713690620
def w275 : Nat := 18084204307916783616
def w276 : Nat := 362258295110959104
def w277 : Nat := 18084480246765060096
def w278 : Nat := 18084391809009101448
def w279 : Nat := 12302421286629079802
def w280 : Nat := 17361939517509074944
def w281 : Nat := 1098017323010027760
def w282 : Nat := 6153793589402315434
def w283 : Nat := 2459847351471383074
def w284 : Nat := 70368744194048000
def w285 : Nat := 409546821353799850
def w286 : Nat := 18446457079699798778
def w287 : Nat := 14349700487641850
def w288 : Nat := 18413248186400964522
def w289 : Nat := 5859552896077615184
def w290 : Nat := 17348147020308742092
def w291 : Nat := 1084804560495443968
def w292 : Nat := 18445618178097414144
def w293 : Nat := 18377781609182723840
def w294 : Nat := 12649672957414386312
def w295 : Nat := 1084815598561397258
def w296 : Nat := 6872211557990727680
def w297 : Nat := 6510615555426900570
def w298 : Nat := 9838301035402668714
def w299 : Nat := 18445055228143861760
def w300 : Nat := 18397485201154441040
def w301 : Nat := 22518341739479120
def w302 : Nat := 15914820363471342796
def w303 : Nat := 17363048856022282480
def w304 : Nat := 17364191317323284480
def w305 : Nat := 15914873346187918588
def w306 : Nat := 18422817605466914560
def w307 : Nat := 13511005043687472
def w308 : Nat := 12659524727630441130
def w309 : Nat := 18379188984066604800
def w310 : Nat := 17506319619201364208
def w311 : Nat := 2459528347070365696
def w312 : Nat := 1081724828425326336
def w313 : Nat := 5788621201930014800
def w314 : Nat := 3473172721158008880
def w315 : Nat := 23925373025976320
def w316 : Nat := 11719107999768421026
def w317 : Nat := 16204198715729174752
def w318 : Nat := 12731870419501494448
def w319 : Nat := 16927600444109941482
def w320 : Nat := 18017488871495498410
def w321 : Nat := 723402415575534250
def w322 : Nat := 11596945995831746800
def w323 : Nat := 18446463633819894000
def w324 : Nat := 67818908009165040
def w325 : Nat := 17361377598347673840
def w326 : Nat := 11718545041224934048
def w327 : Nat := 14902075604643794638
def w328 : Nat := 17207390840222969548
def w329 : Nat := 9847833801217706154
def w330 : Nat := 11577242446809702570
def w331 : Nat := 14771469222554815742
def w332 : Nat := 913681716079365294
def w333 : Nat := 3617008641903833650
def w334 : Nat := 18445619054270742732
def w335 : Nat := 730144440490
def w336 : Nat := 47851330167505032
def w337 : Nat := 14758238807724641280
def w338 : Nat := 70932570320928972
def w339 : Nat := 58266196366000332
def w340 : Nat := 14699974363705298124
def w341 : Nat := 18413248040372076424
def w342 : Nat := 8608472841084956784
def w343 : Nat := 5711777382218878788
def w344 : Nat := 18206079296368868520
def w345 : Nat := 48131851661541290
def w346 : Nat := 18350759642045021866
def w347 : Nat := 18158794077250846464
def w348 : Nat := 71209853409623292
def w349 : Nat := 18158791861047721212
def w350 : Nat := 864971504121609984
def w351 : Nat := 18378077429350272012
def w352 : Nat := 936480493413534732
def w353 : Nat := 18226067696211984384
def w354 : Nat := 278107722415344
def w355 : Nat := 3746767223218188528
def w356 : Nat := 18446479147241770764
def w357 : Nat := 18389305796714557488
def w358 : Nat := 3688729501932519408
def w359 : Nat := 14973359357260730112
def w360 : Nat := 18374911660495260876
def w361 : Nat := 17197839236681367466
def w362 : Nat := 14699976786066853632
def w363 : Nat := 72041032660807920
def w364 : Nat := 14699960293392433152
def w365 : Nat := 57434965575208140
def w366 : Nat := 17578393774649966592
def w367 : Nat := 17365019232399323388
def w368 : Nat := 18446518678120772352
def w369 : Nat := 3675217672255110912
def w370 : Nat := 18374910784321932288
def w371 : Nat := 18374742559042843392
def w372 : Nat := 1080863910820577280
def w373 : Nat := 3689345503322124336
def w374 : Nat := 57646071807790284
def w375 : Nat := 12302691723539841024
def w376 : Nat := 18422537230001828000
def w377 : Nat := 361976815839150080
def w378 : Nat := 18085048728552079360
def w379 : Nat := 17361641481135194112
def w380 : Nat := 18085043209515827200
def w381 : Nat := 18070693509034867450
def w382 : Nat := 17339421519367041186
def w383 : Nat := 6144035795766669552
def w384 : Nat := 12302708280638767104
def w385 : Nat := 18052954572540410504
def w386 : Nat := 18084778295936289290
def w387 : Nat := 18422553765625859850
def w388 : Nat := 18446462603027806970
def w389 : Nat := 18432107671269933124
def w390 : Nat := 18446462603027808170
def w391 : Nat := 18084767472618700850
def w392 : Nat := 6148909172203540560
def w393 : Nat := 18432383116112624328
def w394 : Nat := 18014673391583296000
def w395 : Nat := 18085048724341391360
def w396 : Nat := 723672160996559370
def w397 : Nat := 5774265780545933346
def w398 : Nat := 18432123923426184972
def w399 : Nat := 1083960131270086410
def w400 : Nat := 17339686093905199104
def w401 : Nat := 18446744069667225600
def w402 : Nat := 18446744070845104128
def w403 : Nat := 12302708277774385152
def w404 : Nat := 18412967080791375872
def w405 : Nat := 1106461572313313520
def w406 : Nat := 14761938595633492208
def w407 : Nat := 6144223440191924906
def w408 : Nat := 370989680157918502
def w409 : Nat := 6153606088309997602
def w410 : Nat := 1085086031177191182
def w411 : Nat := 18446446041632735232
def w412 : Nat := 17356872967928213744
def w413 : Nat := 17361939517509136626
def w414 : Nat := 1151796635760328944
def w415 : Nat := 18378344610675883788
def w416 : Nat := 18014662396467015680
def w417 : Nat := 18384537738769792938
def w418 : Nat := 18378344559136276224
def w419 : Nat := 18441291187524247712
def w420 : Nat := 6866863533431980032
def w421 : Nat := 18446738554676574970
def w422 : Nat := 18085324684580093952
def w423 : Nat := 8246742174116499536
def w424 : Nat := 18432681367231662602
def w425 : Nat := 18436610978840576000
def w426 : Nat := 18384538108136980480
def w427 : Nat := 5797065451233300560
def w428 : Nat := 32369965926645840
def w429 : Nat := 12620122998295473920
def w430 : Nat := 12649766707960545228
def w431 : Nat := 366198944785825792
def w432 : Nat := 5787406997495283712
def w433 : Nat := 17361658042532298752
def w434 : Nat := 17361922956367757312
def w435 : Nat := 1085085958162808814
def w436 : Nat := 17356872967927103488
def w437 : Nat := 5066545285824512
def w438 : Nat := 1084523085518667776
def w439 : Nat := 17362204435639435264
def w440 : Nat := 1093828449995198254
def w441 : Nat := 17361939663537963042
def w442 : Nat := 361507620726789444
def w443 : Nat := 18085236379968318122
def w444 : Nat := 12659337003199823854
def w445 : Nat := 18080545055909281774
def w446 : Nat := 5796397635358224624
def w447 : Nat := 17362215469157907194
def w448 : Nat := 18067028467408108202
def w449 : Nat := 15986652780980600832
def w450 : Nat := 17351508381974458608
def w451 : Nat := 18157382278550649594
def w452 : Nat := 14468089757945101050
def w453 : Nat := 18445335603609009920
def w454 : Nat := 18086450584403049210
def w455 : Nat := 18377501233717575680
def w456 : Nat := 18436892299198529500
def w457 : Nat := 61925439783567580
def w458 : Nat := 15914595186925895680
def w459 : Nat := 2531867416101847040
def w460 : Nat := 14761898927315537116
def w461 : Nat := 18423944604885647360
def w462 : Nat := 8319081243147980880
def w463 : Nat := 5836471947981967440
def w464 : Nat := 1082271285704458240
def w465 : Nat := 18220716218499529948
def w466 : Nat := 17364192047467724970
def w467 : Nat := 1083695153262759680
def w468 : Nat := 1082287778378878720
def w469 : Nat := 6126302869533818880
def w470 : Nat := 18432951804142485504
def w471 : Nat := 844424930328576
def w472 : Nat := 17348130682253144304
def w473 : Nat := 15046791272130998512
def w474 : Nat := 17433980550169882864
def w475 : Nat := 17940365071456205562
def w476 : Nat := 13455254486976735914
def w477 : Nat := 9982979173465631402
def w478 : Nat := 68399450148765936
def w479 : Nat := 16927618105015466746
def w480 : Nat := 17307597254805221376
def w481 : Nat := 15986896717943201244
def w482 : Nat := 18445242875265067690
def w483 : Nat := 70369474338488490
def w484 : Nat := 2531904945526088226
def w485 : Nat := 12299236757356915370
def w486 : Nat := 2464350951099802146
def w487 : Nat := 18062525211377072890
def w488 : Nat := 18216212756310064380
def w489 : Nat := 17316604797659443280
def w490 : Nat := 18398611856975790080
def w491 : Nat := 18398892232440938240
def w492 : Nat := 1229764173535182848
def w493 : Nat := 3472275313511104512
def w494 : Nat := 67553994426286080
def w495 : Nat := 18442520853841248000
def w496 : Nat := 12321754755499010730

def s0_T : Nat := 4485090715960753726
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[1],[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,16,32]
def s0_QM : List Nat := [1,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 5 3 8 4681 32767 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,2,1,3]]
def s0_d_1 : List (List Nat) := [[w5,w175]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w5,w85,w0],[w35,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 2 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 2) (nx := s0_x_2) (decHints s0_P 4 [12321]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2170205185142300190
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16]
def s1_QM : List Nat := [1,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 15 4 4 16 4369 65535 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,3,1,2,5]]
def s1_d_1 : List (List Nat) := [[w85,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 1 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w2,w85,w0],[w85,w0],[w63,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 1) (nx := s1_x_1) (decHints s1_P 1 [0]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 3 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 3) (nx := s1_x_2) (decHints s1_P 5 [274960]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 7957419012188434030
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,32,64]
def s2_QM : List Nat := [1,16,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,2,3,1]]
def s2_d_1 : List (List Nat) := [[w316,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 1 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w68,w2,w5],[w35,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 1) (nx := s2_x_1) (decHints s2_P 1 [0]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 2 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 2) (nx := s2_x_2) (decHints s2_P 4 [12321]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3182967604875373612
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32]
def s3_QM : List Nat := [1,2,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1 : List (List Nat) := [[w5,w317],[w113,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2 : List (List Nat) := [[w5,w85,w0],[w63,w5,w0],[w68,w5,w0],[w29,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [12816]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 2893606913523066920
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide +kernel)
def s4_PM : List Nat := [8,32]
def s4_QM : List Nat := [1,2,4,16,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 63 2 6 64 65 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,3,2]]
def s4_d_1 : List (List Nat) := [[w176,w68],[w35,w63]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2 : List (List Nat) := [[w176,w2,w0],[w35,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [16]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 2 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 2) (nx := s4_x_2) (decHints s4_P 4 [4896]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 12442509728149187756
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [4,8,32,128]
def s5_QM : List Nat := [1,2,16,64]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := []
def s5_d_2 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 787016043794795244
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s6_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s6_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
def s6_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := by
  intro s hs
  unfold s6_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s6_s_2
  exact absurd hs (by simp)
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(0,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,9,11],[0,1,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,64,128,512,2048]
def s6_QM : List Nat := [1,2,16,256,1024,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 4 4 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[2,1,0,4,5,3,6]]
def s6_d_3 : List (List Nat) := [[w60,w5,w0,w3],[w2,w114,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
theorem s6_n_3 : 2 = s6_d_3.length := rfl
def s6_d_4 : List (List Nat) := [[w2,w0,w3,w6],[w2,w5,w0,w3,w10],[w57,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 2) (nx := s6_x_3) (decHints s6_P 8 [335745314]) s6_cfg s6_l_3 s6_n_3 rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 3 = s6_d_4.length := rfl
def s6_d_5 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 3) (nx := s6_x_4) (decHints s6_P 12 [28504912287374304]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 7668058320836127338
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [2,8,32,64]
def s7_QM : List Nat := [1,4,16,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0,3,1,2,5]]
def s7_d_1 : List (List Nat) := [[w2,w131]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_1 : LevelN true s7_T 1 s7_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 0) rfl rfl (by decide +kernel)
def s7_x_1 := toC16 s7_d_1
theorem s7_n_1 : 1 = s7_d_1.length := rfl
def s7_d_2 : List (List Nat) := [[w2,w131,w5],[w2,w131],[w58,w2,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_2 : LevelN true s7_T 2 s7_d_2 := levelStep_fast (nl := 1) (nx := s7_x_1) (decHints s7_P 1 [0]) s7_cfg s7_l_1 s7_n_1 rfl (by decide +kernel)
def s7_x_2 := toC16 s7_d_2
theorem s7_n_2 : 3 = s7_d_2.length := rfl
def s7_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 3) (nx := s7_x_2) (decHints s7_P 5 [274960]) s7_cfg s7_l_2 s7_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3327647950551526958
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32]
def s8_QM : List Nat := [1,16,64,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 15 4 4 16 4369 65535 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_2 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_2 : LevelN true s8_T 2 s8_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 3 := lowSearch s8_B s8_l_2 (by decide +kernel)

def s9_T : Nat := 264027556895392682
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,3,[0,3,2],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,3,[0,3,2],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,8,32,128,256,512]
def s9_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 4372242348607624
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,16,20),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s10_B s9_B s9_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[3,17,18],[1,2,21,22,23,25,26,27])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,131072,262144]
def s10_QM : List Nat := [2,4,2097152,4194304,8388608,33554432,67108864,134217728]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 3 8 256 65793 16777215 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 1880844493789993498
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := fun _ h => by cases h
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16]
def s11_QM : List Nat := [1,4,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 31 3 5 32 1057 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0,1,2,3]]
def s11_d_1 : List (List Nat) := [[w2,w318],[w319,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_1 : LevelN true s11_T 1 s11_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 0) rfl rfl (by decide +kernel)
def s11_x_1 := toC16 s11_d_1
theorem s11_n_1 : 2 = s11_d_1.length := rfl
def s11_d_2 : List (List Nat) := [[w2,w85,w0],[w61,w2,w0],[w2,w131,w0],[w212,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_2 : LevelN true s11_T 2 s11_d_2 := levelStep_fast (nl := 2) (nx := s11_x_1) (decHints s11_P 2 [16]) s11_cfg s11_l_1 s11_n_1 rfl (by decide +kernel)
def s11_x_2 := toC16 s11_d_2
theorem s11_n_2 : 4 = s11_d_2.length := rfl
def s11_d_3 : List (List Nat) := [[w2,w5,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 4) (nx := s11_x_2) (decHints s11_P 4 [12816]) s11_cfg s11_l_2 s11_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 3380566053639302890
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s12_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s12_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s12_B s8_B s8_L (by decide +kernel)
def s12_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(14757395258967641292,4,[0,2,3],false),(18374966859414961920,3,[0,1,2],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,3,5,6,7,9,10,11,13],[0,2,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,4,16,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[1,2,0,4,3]]
def s12_d_4 : List (List Nat) := [[w2,w5,w24,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 1 [2]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 1 = s12_d_4.length := rfl
def s12_d_5 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 1) (nx := s12_x_4) (decHints s12_P 8 [155216386528]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 3238137542137097456
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s13_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
def s13_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_2
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(1,[]),(1,[(1,0,1)]),(2,[]),(1,[(2,0,1)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [16,32,64,128,1024,2048,8192]
def s13_QM : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s13_d_2 : List (List Nat) := [[w63,w0,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_2 : LevelN true s13_T 2 s13_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [4]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide +kernel)
def s13_x_2 := toC16 s13_d_2
theorem s13_n_2 : 1 = s13_d_2.length := rfl
def s13_d_3 : List (List Nat) := [[w2,w5,w0,w54]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 1) (nx := s13_x_2) (decHints s13_P 1 [3]) s13_cfg s13_l_2 s13_n_2 rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
theorem s13_n_3 : 1 = s13_d_3.length := rfl
def s13_d_4 : List (List Nat) := [[w2,w131,w5,w0,w3],[w2,w5,w0,w12,w3],[w58,w2,w5,w0,w3],[w212,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 1) (nx := s13_x_3) (decHints s13_P 12 [35597245875458]) s13_cfg s13_l_3 s13_n_3 rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := rfl
def s13_d_5 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 4) (nx := s13_x_4) (decHints s13_P 15 [1839494145993736704,126]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 6 := lowSearch s13_B s13_l_5 (by decide +kernel)

def s14_T : Nat := 9262356915991249034
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
def s14_Z : List SliceD := []
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := fun _ h => by cases h
def s14_C : List (Nat × List (Nat × Nat × Nat)) := []
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide +kernel)
def s14_PM : List Nat := [2,8,128,32768]
def s14_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 0 0 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := []
def s14_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 646839366466537722
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,8,16,32,64,128,2048]
def s15_QM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 16918593107414149834
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def s16_QM : List Nat := [1,4,16,32,256,1024,4096]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 646276407923050744
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s17_B s8_B s8_L (by decide +kernel)
def s17_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,16,32,64,128,2048]
def s17_QM : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 646542154729585322
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (1229782938247303441,4,[2,3,4],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s18_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (12297829382473034410,4,[4,3,2,1],true) := mkSlice (w := 1) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (3689348814741910323,6,[2,0,3,4],false) := mkSlice (w := 0) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s18_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (71777214294589695,4,[0,2,4,1],false) := mkSlice (w := 0) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_9 : SliceProp true s18_R s18_T (14355442858917939,3,[2,0,4],false) := mkSlice (w := 0) s18_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_10 : SliceProp true s18_R s18_T (12297641735351828480,3,[1,2,3],false) := mkSlice (w := 17) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_11 : SliceProp true s18_R s18_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_12 : SliceProp true s18_R s18_T (18446462603027742720,4,[0,1,2,3],false) := mkSlice (w := 16) s18_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_13 : SliceProp true s18_R s18_T (14757170082422194176,3,[0,2,3],false) := mkSlice (w := 18) s18_B s8_B s8_L (by decide +kernel)
def s18_Z : List SliceD := [(4919131752989213764,4,[2,3,4],false),(13889313184910721216,4,[0,3,4],false),(1229782938247303441,4,[2,3,4],false),(3472328296227680304,4,[0,3,4],false),(12297829382473034410,4,[4,3,2,1],true),(14757395258967641292,6,[0,2,3,4],false),(3689348814741910323,6,[2,0,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(71777214294589695,4,[0,2,4,1],false),(14355442858917939,3,[2,0,4],false),(12297641735351828480,3,[1,2,3],false),(14699973487531969536,3,[0,2,4],false),(18446462603027742720,4,[0,1,2,3],false),(14757170082422194176,3,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_13
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2),(0,0,1)]),(1,[(1,0,1)]),(1,[(2,0,1)]),(1,[]),(1,[(1,0,2)]),(1,[(2,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(1,0,2)]),(3,[(1,0,1)]),(9,[]),(10,[]),(2,[(0,0,1)]),(0,[(0,0,1)]),(2,[(2,0,1)]),(3,[(2,0,1)]),(2,[(0,0,1),(0,0,2)]),(0,[]),(0,[(0,0,2)]),(11,[]),(6,[(1,2,3),(0,4,0)]),(12,[]),(6,[(1,1,3)]),(2,[(0,0,2)]),(5,[(0,2,3)]),(6,[(1,2,3)]),(13,[]),(6,[(3,2,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,5,7,9,11,12,13,14,15,19,20,21,22,23,27],[0,4,6,8,10,16,17,18,25,26,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,32,128,512,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728]
def s18_QM : List Nat := [1,16,64,256,1024,65536,131072,262144,33554432,67108864,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 33 33 8191 15 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[7,6,12,10,8,9,11,3,16,26,22,15,33,36,17,13],[24,34,14,35,37,38,19,41,42,45,1,4,39,40,43,44],[46,47,29,32,18,21,25,48,54,56,57,28,0,2,5,20],[23,27,49,50,51,52,53,55,58,59,60,61,62,63,64,30],[65,66,67,31,68]]
def s18_d_3 : List (List Nat) := [[w132,w5,w32,w55],[w5,w32,w320,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 1 [29]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
theorem s18_n_3 : 2 = s18_d_3.length := rfl
def s18_d_4 : List (List Nat) := [[w2,w5,w24,w213,w1],[w27,w177,w2,w5,w1],[w2,w5,w24,w150,w1],[w2,w5,w24,w151,w1],[w132,w5,w0,w55,w1],[w5,w24,w32,w55,w1],[w214,w5,w24,w32,w1],[w2,w5,w24,w32,w215],[w132,w2,w5,w24,w32],[w5,w24,w32,w59,w1],[w178,w5,w24,w32,w1],[w321,w5,w151,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 2) (nx := s18_x_3) (decHints s18_P 11 [868099026847529755,15723]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
theorem s18_n_4 : 12 = s18_d_4.length := rfl
def s18_d_5 : List (List Nat) := [[w2,w5,w24,w0,w7,w1],[w2,w5,w50,w0,w3,w1],[w322,w2,w5,w0,w3,w1],[w27,w152,w2,w5,w0,w1],[w2,w5,w24,w0,w1,w179],[w27,w2,w5,w0,w1,w179],[w2,w5,w213,w0,w3,w1],[w177,w2,w5,w0,w3,w1],[w20,w2,w5,w24,w0,w1],[w27,w20,w2,w5,w0,w1],[w5,w0,w55,w3,w1],[w132,w2,w5,w0,w3,w1],[w27,w2,w5,w24,w1],[w2,w5,w24,w32,w3,w1],[w2,w5,w24,w0,w1,w17],[w52,w2,w5,w24,w0,w1],[w2,w5,w24,w0,w55,w1],[w5,w24,w0,w55,w1],[w214,w5,w24,w0,w1],[w2,w5,w24,w0,w1,w215],[w132,w2,w5,w24,w0,w1],[w2,w5,w24,w32,w1],[w2,w5,w0,w3,w150,w1],[w27,w2,w5,w0,w25,w1],[w69,w27,w2,w5,w0,w1],[w27,w2,w78,w5,w0,w1],[w27,w2,w5,w0,w1,w323],[w27,w2,w5,w0,w150,w1],[w5,w32,w0,w59,w3,w1],[w5,w0,w59,w3,w1],[w178,w5,w32,w0,w3,w1],[w324,w2,w5,w0,w3,w1],[w2,w5,w151,w0,w3,w1],[w2,w5,w151,w3,w1],[w2,w5,w325,w0,w3,w1],[w2,w5,w133,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 12) (nx := s18_x_4) (decHints s18_P 213 [5406325291301029633,3826710887518968688,9529818806781151083,31617016352242472,7383774765018811232,2811301358137781104,8876507727920150450,4268017697651631026,2070294361282298402,11170739082630426701,12442386782294339787,915011564293981959,7545507399244231984,4950790458500123760,4349661695622559876,12735154129826000949,7113888359852312674,413208163689]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
theorem s18_n_5 : 36 = s18_d_5.length := rfl
def s18_d_6 : List (List Nat) := [[w29,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w7,w1],[w152,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w1,w179],[w20,w2,w5,w0,w3,w1],[w2,w5,w24,w0,w3,w1],[w2,w5,w24,w0,w1],[w27,w2,w5,w0,w3,w1],[w27,w2,w5,w0,w1],[w2,w5,w32,w0,w3,w1],[w134,w2,w5,w0,w3,w1],[w2,w5,w0,w25,w3,w1],[w2,w5,w0,w3,w1,w17],[w69,w2,w5,w0,w3,w1],[w52,w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 36) (nx := s18_x_5) (decHints s18_P 514 [2622239794135409424,45346131585107092,3544794788028223752,1171053970594309429,3554846648529356417,4688674458553745475,1644121876271798801,5986305463841579329,4908994085716187731,18913066094772502,11608609968443647020,2599161659988696011,5621952715999558427,16942542125275283495,2337896849010197952,11185567096081452413,2371998141483371323,3549982063736902317,14801467204036482391,16942670304317455216,844105414570065920,16212236099252248688,10236043938770378865,1085665481942576647,3473811540108903442,13835100257789619717,6157287385103994309,10984279656010167045,1711561374863684320,13886063509424473108,10548031674802827303,4148958041326323746,1109309817289520438,4693426335216174598,8138006945351410452,18170213291811955234,17295570049901367842,10113825115941791376,10059464334220]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 15 = s18_d_6.length := rfl
def s18_d_7 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 15) (nx := s18_x_6) (decHints s18_P 36 [10022392750551552483,14606754917782327985,13024476151853820929,443854]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 4389950722111454444
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s19_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s19_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s0_B s0_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(0,[]),(1,[(0,0,2)]),(2,[]),(1,[(2,0,2)])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [4,8,32,64,128,1024,2048,4096,8192]
def s19_QM : List Nat := [1,2,16,256,512,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 6 6 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[2,4,1,6,0,3,5,7,8,9]]
def s19_d_2 : List (List Nat) := [[w5,w216,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_2 : LevelN true s19_T 2 s19_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [4]) s19_cfg (LevelN_nil true s19_T 1) rfl rfl (by decide +kernel)
def s19_x_2 := toC16 s19_d_2
theorem s19_n_2 : 1 = s19_d_2.length := rfl
def s19_d_3 : List (List Nat) := [[w2,w5,w216,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 1) (nx := s19_x_2) (decHints s19_P 1 [3]) s19_cfg s19_l_2 s19_n_2 rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w2,w70,w5,w0,w3],[w2,w5,w0,w3,w6],[w40,w2,w5,w0,w3],[w64,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 12 [2624495559938]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 4 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 4) (nx := s19_x_4) (decHints s19_P 20 [2166231558243877376,65116275]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 192531821872546476
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s20_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s20_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (71777214294589695,3,[0,1,2],false) := mkSlice (w := 0) s20_B s5_B s5_L (by decide +kernel)
def s20_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(3689348814741910323,4,[0,2,3],false),(71777214294589695,3,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_3
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(2,[(2,0,1)]),(2,[(2,0,2)]),(0,[]),(1,[(2,0,1)]),(1,[(0,0,2)]),(0,[(2,0,1)]),(2,[(0,0,1)]),(3,[]),(2,[(0,0,2)])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,5,7,9],[0,1,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,32,128,512]
def s20_QM : List Nat := [1,2,16,64,256,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 12 12 2047 5 11 2048 17600780175361 36028797018963967 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[1,2,5,10,0,7,12,3,13,15,16,18,21,14,17,19],[20,22,23,24,29,4,6,8,25,26,27,28,40,9,30,32],[33,34,35,37,38,39,44,11,31,36,41,42,43,45,46,47],[48,49,50,51,52,53,54,55,56,57,58,59]]
def s20_d_2 : List (List Nat) := [[w217,w12,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
def s20_x_2 := toC16 s20_d_2
theorem s20_n_2 : 1 = s20_d_2.length := rfl
def s20_d_3 : List (List Nat) := [[w2,w175,w12,w3],[w33,w35,w58,w3],[w33,w35,w5,w10],[w2,w218,w12,w3],[w135,w2,w12,w10],[w2,w136,w12,w3],[w33,w2,w12,w10],[w18,w2,w12,w3],[w2,w180,w12,w3],[w71,w64,w2,w0],[w219,w5,w0,w3],[w60,w12,w3,w10],[w137,w12,w3,w10],[w2,w54,w12,w10],[w71,w2,w12,w10],[w217,w0,w12,w3],[w219,w0,w12,w3],[w71,w181,w2,w0],[w326,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 6 [6702084]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
theorem s20_n_3 : 19 = s20_d_3.length := rfl
def s20_d_4 : List (List Nat) := [[w2,w5,w0,w175,w3],[w220,w2,w5,w0,w3],[w2,w5,w0,w3,w221],[w56,w2,w5,w0,w3],[w33,w63,w5,w0,w3],[w63,w2,w0,w12,w3],[w63,w2,w0,w3,w6],[w2,w5,w327,w0,w3],[w2,w5,w0,w3,w79],[w80,w2,w5,w0,w3],[w33,w35,w5,w0,w3],[w35,w58,w2,w3],[w35,w2,w5,w3,w10],[w2,w5,w328,w0,w3],[w2,w5,w0,w218,w3],[w135,w2,w0,w12,w3],[w58,w135,w2,w0,w3],[w135,w2,w5,w0,w10],[w2,w5,w222,w0,w3],[w2,w5,w0,w136,w3],[w33,w2,w0,w12,w3],[w33,w58,w2,w0,w3],[w33,w2,w5,w0,w10],[w33,w57,w2,w5,w0],[w223,w2,w5,w0,w3],[w2,w0,w12,w3,w6],[w64,w2,w0,w12,w3],[w2,w5,w12,w3,w10],[w2,w5,w0,w3,w97],[w71,w2,w5,w0,w3],[w223,w2,w0,w12,w3],[w220,w2,w0,w12,w3],[w2,w12,w3,w10],[w2,w0,w54,w12,w3],[w2,w0,w12,w3,w97],[w71,w2,w0,w12,w3],[w181,w2,w0,w12,w3],[w31,w2,w5,w0,w3],[w18,w2,w5,w0,w3],[w329,w2,w5,w0,w3],[w2,w5,w0,w180,w3],[w60,w2,w5,w0,w3],[w60,w5,w0,w3,w10],[w60,w5,w0,w3],[w137,w5,w0,w3,w10],[w66,w2,w5,w0,w3],[w330,w2,w5,w0,w3],[w2,w5,w114,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 19) (nx := s20_x_3) (decHints s20_P 110 [370063867301163361,2500215462630486712,266753213236316565,338545130748412084,1946235718663340123,4934550631745766401,142778186747196555,13094707059053825243,6149579622452054809,139]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
def s20_x_4 := toC16 s20_d_4
theorem s20_n_4 : 48 = s20_d_4.length := rfl
def s20_d_5 : List (List Nat) := [[w63,w2,w5,w0,w3],[w35,w2,w5,w0,w3],[w135,w2,w5,w0,w3],[w33,w2,w5,w0,w3],[w2,w5,w0,w12,w3],[w2,w0,w12,w3],[w58,w2,w0,w3],[w2,w5,w0,w3,w6],[w64,w2,w5,w0,w3],[w2,w5,w0,w3,w10],[w57,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 48) (nx := s20_x_4) (decHints s20_P 251 [2455467519484371489,12763219697363725234,12817810905478865284,4445372827539894278,18096345270584601345,113646772651082508,2459927650179750876,4269830727902387276,13907400290361851969,287135471615712280,5498811707777089600,15263490788684730644,554470648871523796,7857393632060164876,14995864239881110162,1169194360670138647,15477104660777605569,13883522131698703322,217017270681735179,865319710958128,50333635]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
theorem s20_n_5 : 11 = s20_d_5.length := rfl
def s20_d_6 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 11) (nx := s20_x_5) (decHints s20_P 26 [13407939754689832481,12689742634073197331,6]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 242635132242887518
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_1 : SliceProp true s21_R s21_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s21_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_2 : SliceProp true s21_R s21_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_s_3 : SliceProp true s21_R s21_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(3689348814741910323,4,[0,3,2],false),(6148914691236517205,4,[1,2,3],false),(1085102592571150095,4,[0,1,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_3
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[(1,0,1)]),(2,[]),(3,[(1,0,2)]),(2,[(1,0,1)]),(1,[]),(3,[]),(0,[]),(0,[(2,0,1)]),(2,[(1,0,2)]),(1,[(2,0,1)]),(3,[(1,0,1)]),(2,[(2,0,2)])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[0,2],[]],[1,2,3,4,6,8,9],[0,5,7,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,64,256,512]
def s21_QM : List Nat := [1,32,128,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 13 13 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[5,2,7,6,1,3,8,0,14,23,4,13,25,29,35,22],[24,17,26,9,27,19,28,10,34,15,16,39,20,21,43,18],[49,50,30,11,36,38,40,37,45,46,42,48,51,52,53,12],[44,33,54]]
def s21_d_3 : List (List Nat) := [[w224,w5,w0,w7],[w16,w5,w0,w7],[w2,w331,w0,w3],[w2,w12,w7,w10],[w71,w5,w0,w7],[w12,w7,w10],[w71,w0,w12,w7],[w71,w2,w12,w10],[w332,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 8 [1950830919]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
theorem s21_n_3 : 9 = s21_d_3.length := rfl
def s21_d_4 : List (List Nat) := [[w2,w85,w0,w12,w3],[w2,w5,w0,w225,w3],[w224,w2,w5,w0,w3],[w2,w0,w12,w3,w6],[w333,w2,w5,w0,w3],[w2,w5,w0,w3,w153],[w16,w2,w5,w0,w3],[w226,w2,w5,w0,w3],[w2,w0,w12,w3,w7],[w33,w5,w0,w12,w3],[w2,w5,w0,w7,w10],[w71,w2,w5,w0,w3],[w2,w0,w12,w225,w3],[w226,w5,w0,w3,w7],[w0,w12,w3,w7],[w33,w0,w12,w3],[w2,w12,w3,w10],[w2,w0,w12,w3,w97],[w71,w2,w0,w12,w3],[w33,w58,w0,w3],[w66,w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 9) (nx := s21_x_3) (decHints s21_P 79 [2715692035913812762,121710100791705657,11193898596364429233,6225468146987010901,1306806146989511093,7384897003889759617,288715]) s21_cfg s21_l_3 s21_n_3 rfl (by decide +kernel)
def s21_x_4 := toC16 s21_d_4
theorem s21_n_4 : 21 = s21_d_4.length := rfl
def s21_d_5 : List (List Nat) := [[w2,w5,w85,w0,w3],[w2,w5,w0,w9,w3],[w2,w5,w0,w12,w3],[w2,w0,w12,w3],[w33,w5,w0,w3],[w2,w5,w0,w3,w10]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_5 : LevelN true s21_T 5 s21_d_5 := levelStep_fast (nl := 21) (nx := s21_x_4) (decHints s21_P 137 [3292131377538932736,16264190397978818,775247099065995280,12700472947777473584,13984260555820243971,2167318065502627116,6647559084974195732,3250843641300722213,3806621801696697861,10867199108720057694,1373905553312519873,275]) s21_cfg s21_l_4 s21_n_4 rfl (by decide +kernel)
def s21_x_5 := toC16 s21_d_5
theorem s21_n_5 : 6 = s21_d_5.length := rfl
def s21_d_6 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 6) (nx := s21_x_5) (decHints s21_P 28 [1134537739379804848,1380390029849969209,12635]) s21_cfg s21_l_5 s21_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 191405904785572520
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s22_B s1_B s1_L (by decide +kernel)
def s22_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,32,128,512]
def s22_QM : List Nat := [1,2,4,16,64,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 4095 4 12 4096 68736258049 281474976710655 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [2272]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 790393795055717112
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s23_B s0_B s0_L (by decide +kernel)
def s23_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,64,128,512,2048]
def s23_QM : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [1504]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 12948046500200494
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide)) (by decide +kernel)
def s24_PM : List Nat := [2,4,8,32]
def s24_QM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 4095 4 12 4096 68736258049 281474976710655 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := []
def s24_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 2853146775397100
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (217020518514230019,4,[0,3,4],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (4222189076152335,3,[0,1,4],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (47851476196393130,4,[1,2,4],false) := mkSlice (w := 1) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (71777214294589695,6,[0,1,2,4],false) := mkSlice (w := 0) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (264913582878960,3,[0,1,3],false) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (12297829382473034410,7,[1,2,3,4],false) := mkSlice (w := 1) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (1085102592571150095,7,[0,1,4,3],false) := mkSlice (w := 0) s25_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_11 : SliceProp true s25_R s25_T (187647121205930,4,[2,1,3],false) := mkSlice (w := 1) s25_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_12 : SliceProp true s25_R s25_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_13 : SliceProp true s25_R s25_T (723401728380766730,4,[1,4,3],false) := mkSlice (w := 1) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_14 : SliceProp true s25_R s25_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s25_B s24_B s24_L (by decide +kernel)
def s25_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(217020518514230019,4,[0,3,4],false),(4222189076152335,3,[0,1,4],false),(16557098929935,4,[0,1,3],false),(47851476196393130,4,[1,2,4],false),(71777214294589695,6,[0,1,2,4],false),(264913582878960,3,[0,1,3],false),(14355442858917939,4,[0,2,4],false),(3689348814741910323,5,[0,2,3,4],false),(12297829382473034410,7,[1,2,3,4],false),(1085102592571150095,7,[0,1,4,3],false),(187647121205930,4,[2,1,3],false),(281470681808895,5,[0,2,1,3],false),(723401728380766730,4,[1,4,3],false),(17361641481138401520,4,[0,1,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_14
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(4,[(1,0,2)]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(5,[(1,1,3)]),(10,[]),(10,[(1,1,2),(2,4,3)]),(0,[]),(11,[]),(11,[(1,0,2)]),(10,[(1,1,2),(1,2,3)]),(12,[]),(13,[]),(5,[(3,2,3)]),(9,[(1,1,2),(1,4,3)]),(14,[]),(5,[(1,2,3),(0,4,0)]),(5,[(3,2,3),(1,4,1)]),(9,[(1,0,2),(1,0,3)]),(9,[(1,2,3),(1,4,0)]),(9,[(1,1,2),(1,0,3)]),(9,[(1,0,3),(1,2,3)]),(9,[(1,0,3),(2,4,2)]),(9,[(1,0,3),(1,4,2)]),(10,[(1,1,2)]),(9,[(2,0,3),(1,1,2)]),(9,[(1,1,2),(1,4,0)]),(9,[(1,1,2),(2,4,0)]),(9,[(1,1,2),(1,2,3)]),(10,[(1,2,3)]),(5,[(1,2,3)]),(9,[(1,2,3),(2,4,0)]),(9,[(1,0,2)]),(10,[(1,1,3)]),(9,[(2,0,3)]),(9,[(1,0,3)]),(10,[(2,1,2)]),(9,[(1,1,2)]),(9,[(1,2,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,5,6,7,9,13,17,19],[0,1,4,10,11,12,15,16,18,21,22,23,25,27,29])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,32,64,128,512,8192,131072,524288]
def s25_QM : List Nat := [1,2,16,1024,2048,4096,32768,65536,262144,2097152,4194304,8388608,33554432,134217728,536870912]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 46 46 32767 9 15 32768 (ofL [35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,32767]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[8,9,1,18,3,6,14,15,11,7,12,2,10,0,4,22],[42,5,19,16,31,28,29,47,51,52,27,45,48,49,56,46],[53,54,55,57,36,41,58,60,17,35,50,64,75,39,44,59],[61,76,30,32,62,63,65,68,69,70,73,74,77,78,81,82],[25,26,13,66,67,71,80,83,84,85,38,72,79,86,87,92],[21,40,43,88,89,90,91,93,94,20,23,24,33,34,95,96],[37]]
def s25_d_3 : List (List Nat) := [[w2,w10,w154,w155],[w40,w227,w10,w1],[w80,w63,w15,w17],[w60,w98,w5,w17],[w91,w80,w5,w17],[w80,w34,w63,w1],[w60,w98,w15,w17],[w60,w228,w15,w17],[w91,w80,w15,w17],[w182,w10,w15,w17],[w34,w60,w98,w1],[w91,w80,w34,w1],[w182,w34,w10,w1],[w35,w229,w15,w17],[w91,w34,w35,w17]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [15915]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
theorem s25_n_3 : 15 = s25_d_3.length := rfl
def s25_d_4 : List (List Nat) := [[w66,w2,w10,w1,w154],[w2,w230,w10,w1,w15],[w40,w2,w10,w1,w155],[w115,w40,w66,w2,w1],[w2,w5,w10,w334,w1],[w183,w40,w5,w10,w1],[w40,w2,w10,w116,w1],[w40,w231,w5,w10,w1],[w40,w232,w2,w10,w1],[w40,w2,w156,w10,w1],[w2,w3,w10,w155,w15],[w66,w2,w10,w15,w17],[w34,w66,w2,w10,w1],[w63,w2,w10,w15,w17],[w60,w2,w5,w15,w17],[w80,w2,w5,w15,w17],[w98,w2,w5,w10,w17],[w91,w2,w5,w10,w17],[w92,w2,w10,w15,w17],[w34,w63,w2,w10,w1],[w34,w60,w2,w5,w1],[w80,w34,w2,w5,w1],[w60,w2,w10,w15,w17],[w60,w2,w15,w17],[w80,w2,w15,w17],[w98,w2,w10,w15,w17],[w91,w2,w10,w15,w17],[w228,w2,w10,w15,w17],[w335,w2,w10,w15,w17],[w2,w184,w10,w15,w17],[w185,w2,w10,w15,w17],[w34,w60,w2,w1,w15],[w80,w34,w2,w1,w15],[w34,w98,w2,w10,w1],[w91,w34,w2,w10,w1],[w34,w2,w184,w10,w1],[w185,w34,w2,w10,w1],[w182,w3,w10,w1,w15],[w336,w2,w0,w15,w17],[w229,w2,w0,w15,w17],[w34,w68,w2,w15,w17],[w34,w35,w2,w15,w17],[w34,w98,w2,w0,w17],[w91,w34,w2,w0,w17],[w227,w5,w3,w10,w1],[w2,w5,w337,w10,w1],[w183,w5,w10,w17],[w2,w5,w10,w116,w17],[w2,w10,w116,w17],[w338,w2,w10,w116,w1],[w339,w2,w156,w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 15) (nx := s25_x_3) (decHints s25_P 77 [12988579378034426444,13817543606848897474,13669198672576660402,3110698012321225117,13741241911148648121,2629094326087189170,10100232747041373227,14685337117337091260,151752885]) s25_cfg s25_l_3 s25_n_3 rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_n_4 : 51 = s25_d_4.length := by decide +kernel
def s25_d_5 : List (List Nat) := [[w34,w2,w0,w6,w1,w15],[w92,w2,w0,w3,w1,w93],[w34,w2,w5,w0,w1,w93],[w2,w5,w10,w1,w154],[w2,w0,w3,w230,w1,w15],[w40,w2,w10,w1,w15],[w40,w66,w2,w10,w1],[w40,w2,w5,w99,w10,w1],[w40,w2,w5,w10,w1,w233],[w186,w40,w2,w5,w10,w1],[w115,w40,w2,w5,w10,w1],[w187,w0,w3,w1,w15],[w2,w188,w3,w1,w15],[w66,w2,w3,w10,w1,w15],[w2,w5,w10,w1,w15,w17],[w2,w5,w10,w15,w17],[w34,w2,w5,w10,w1,w15],[w34,w2,w5,w10,w1],[w92,w2,w0,w3,w1,w15],[w34,w2,w5,w0,w1,w17],[w92,w2,w0,w3,w15,w17],[w34,w2,w5,w0,w15,w17],[w2,w10,w1,w15,w17],[w2,w10,w15,w17],[w34,w2,w10,w1,w15],[w2,w3,w184,w10,w1,w15],[w185,w2,w3,w10,w1,w15],[w34,w2,w0,w1,w15,w17],[w34,w2,w0,w15,w17],[w34,w2,w0,w1,w15,w93],[w72,w2,w10,w1,w17],[w2,w5,w73,w10,w1],[w19,w2,w5,w10,w17],[w2,w5,w3,w10,w1,w155],[w66,w2,w5,w10,w1,w17],[w115,w66,w2,w5,w3,w1],[w2,w5,w10,w1,w17,w93],[w92,w2,w5,w10,w1,w17],[w2,w5,w99,w10,w17],[w186,w2,w5,w10,w17],[w183,w5,w3,w10,w1],[w2,w5,w3,w10,w116,w1],[w2,w3,w10,w116,w1],[w231,w5,w3,w10,w1],[w232,w2,w5,w3,w10,w1],[w2,w5,w156,w3,w10,w1],[w2,w156,w3,w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 51) (nx := s25_x_4) (decHints s25_P 401 [9388915481183460097,4763878374652793378,2355578192501269122,12808838432496028450,12949027342100115632,12016232023208963773,16585704628697369380,207735546762953219,2594280695983653136,15696694794760421970,945799911885768970,9585104924863236875,652882290009090640,5299344237214566588,2890750504470874987,17778539435220655565,10508780360798399233,4756373537816430957,1293112608429318280,13904494431034211087,4681161685410454816,2248141299892686611,4467861728354316786,9733475163382404,327431653452765579,8908667798155168584,2251997866258218012,15154648492110129355,5485261974453924928,11028156550824086815,13333822285263750155,4908713251636485552,4940655633191602974,17439148453710212875,5472429444052241233,17689016695299291545,16438212239255374704,1]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 47 = s25_d_5.length := rfl
def s25_d_6_0 : List (List Nat) := [[w2,w0,w3,w6,w1,w15],[w2,w5,w0,w3,w1,w93],[w2,w5,w0,w3,w1,w154],[w40,w2,w0,w3,w1,w15],[w40,w2,w5,w10,w1],[w72,w2,w0,w3,w1,w15],[w72,w2,w0,w3,w15],[w2,w5,w3,w10,w1,w15],[w2,w5,w0,w3,w1,w15,w17],[w2,w5,w0,w3,w15,w17],[w52,w2,w5,w0,w3,w15],[w2,w5,w0,w3,w1,w15,w93],[w34,w2,w5,w0,w3,w1,w15],[w34,w2,w5,w0,w3,w1],[w2,w3,w10,w1,w15],[w2,w0,w3,w1,w15,w17],[w2,w0,w3,w15,w17],[w52,w2,w0,w3,w15],[w2,w0,w3,w1,w15,w93],[w34,w2,w0,w3,w1,w15],[w187,w5,w0,w3,w1],[w2,w5,w188,w3,w1],[w72,w187,w0,w3,w1],[w72,w2,w188,w3,w1],[w72,w2,w3,w10,w1],[w72,w2,w0,w3,w1,w17],[w2,w5,w0,w3,w73,w1],[w19,w2,w5,w3,w10,w1],[w19,w2,w5,w0,w3,w17],[w2,w5,w3,w10,w97,w1],[w66,w2,w5,w3,w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_0 : LevelN true s25_T 6 s25_d_6_0 := levelStep_fast (nl := 47) (nx := s25_x_5) (decHints s25_P 959 [17658443780657837327,14196753473412923472,1370648125089284868,7706415559216897,2018943366939324424,1733905330376433920,11683111631674938641,1591478280086618786,8052771559964676626,12831130272428393022,13991032756790174643,12876551864681442850,2572315917282357939,14323067644882905902,13984112666594055111,7162472043593867547,216227629687316510,157034668226240798,12749603663990621410,10380146369794391991,14700351733291295952,841501350272761949,943525026115291979,13234795423249290188,2162868839575653050,6705235387244609843,3825052740438263040,289891751157642033,2017841696556129796,18001033692563321168,4061034865920842896,1247528590513950771,1083148745929833221,13812689593897626887,13813942395219196319,998911262782308278,1101575331653355592,3995570760802377626,4770511868077041511,3473189935437067074,9257917282028361856,12356390474770525063,5603745144496834567,69815143769162972,232074125710492467,9259434095249984487,9841089250313252477,13144798812071645312,3535469986205309227,15596230404791319296,9231544157296494734,1170403628105994496,2482083737174641710,1310015216772644983,2163102219817303102,3307485105821193745,6779888275708584450,351846117056200210,144713468432351774,11064655019670364192,2470462795168361357,4469622055192940546,5077376686119518595,135955936230508240,3676350168836453095,5845167248037187332,313475475445363733,12835457173384331535,148407827537470104,4688782688574781232,1365911403277328624,5405641174989622139,10715272504405058057,815234146111041716,12973482891816544938,14998309381471347440,860965034729988]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6_1 : List (List Nat) := [[w2,w5,w10,w1,w17],[w2,w5,w3,w99,w10,w1],[w2,w5,w3,w10,w1,w233],[w186,w2,w5,w3,w10,w1],[w115,w2,w5,w3,w10,w1],[w2,w5,w0,w3,w1,w17,w93],[w92,w2,w5,w0,w3,w1,w17],[w92,w2,w5,w0,w3,w1],[w2,w5,w189,w0,w3,w1],[w2,w189,w0,w3,w1],[w2,w340,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_6_1 : LevelN true s25_T 6 s25_d_6_1 := levelStep_fast (nl := 47) (nx := s25_x_5) (decHints s25_P 314 [17047178809784058800,13746040256883246139,6758789299979927235,4679805227427225037,14186613279178886944,12949110366310910377,17463846171221040968,6071055983340287025,5552728008656443978,5427387600115862340,5439023969081799967,11669472226465623867,12989589983697606980,12829509143814517936,813826914621105488,13695324095860162745,10050762526658609328,14538747989246811970,12956327587311012681,1138012422043611380,1084443985209002964,13406300262375354620,18378932043354842292,13194190591884067056,11665200462415738737,13722473636596570692,221207482366575075,16392649513274197124,2459002909118829409,1507]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_d_6 : List (List Nat) := (s25_d_6_0 ++ s25_d_6_1)
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := (LevelN_append s25_l_6_0 s25_l_6_1)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 42 = s25_d_6.length := rfl
def s25_d_7 : List (List Nat) := [[w2,w5,w0,w3,w6,w1],[w40,w2,w5,w0,w3,w1],[w2,w81,w5,w0,w3,w1],[w2,w5,w0,w3,w1,w15],[w2,w0,w3,w1,w15],[w72,w2,w5,w0,w3,w1],[w72,w2,w0,w3,w1],[w19,w2,w5,w0,w3,w1],[w2,w5,w3,w10,w1],[w2,w5,w0,w3,w1,w17],[w52,w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 42) (nx := s25_x_6) (decHints s25_P 717 [7120989450144671233,3250300202029941221,1361514138150462166,2746925447001412800,16507194700979970058,1274819067391968001,6489988441253962011,1593732282168971601,6133359423510172646,5932666856376980757,1950359789378856444,3899615788835909985,1520546593636008209,2441293913342152976,6586344792516600322,7329052433037242993,7328959365390219107,13871441561196314907,4520964296405953556,2532202333401100846,8965604428042844602,5601440871704706096,13212283355147223313,14534371327801258869,11189672885744278348,13535583569967699411,1274829972805958349,1805698371656617825,6562115265533946398,3595622813775520017,76843841722851601,2459002990908781025,14799299383933481507,13668442560562060577,12421045191436936638,3375200683815250998,2175415586400700191,4194458409295262491,1527617609203856180,3924454380508636702,1239353018468606238,3675205452287693859,12957931335346633475,6031397095283610579,14725652372504575006,6147711826947727056,14100824288144781839,16517809304981226416,13889959366767104193,11241463716623004592,17338116929418814784,17369455839647167392,2184544172489117632,11285075758833480771,3581262570253005797,16366641862075970331,6006169352459722513,4284958953750902558,3595350522072019429,5900628458218533827,5591893]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
theorem s25_n_7 : 11 = s25_d_7.length := rfl
def s25_d_8 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_8 : LevelN true s25_T 8 s25_d_8 := levelStep_fast (nl := 11) (nx := s25_x_7) (decHints s25_P 23 [14252569360446062107,12018600862956896961,1012385102]) s25_cfg s25_l_7 s25_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 9 := lowSearch s25_B s25_l_8 (by decide +kernel)

def s26_T : Nat := 788411135072206784
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,24,25),(1,4,6),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,6,[1,3,2,4],false) := mkSlice (w := 1) s26_B s19_B s19_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,6,[1,3,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[6,7,10,15,20,23,25,27],[2,4,5,16,24,26,28,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [64,128,1024,32768,1048576,8388608,33554432,134217728]
def s26_QM : List Nat := [4,16,32,65536,16777216,67108864,268435456,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [143328]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 1939392182312639210
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s27_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_1 : SliceProp true s27_R s27_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s27_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_s_2 : SliceProp true s27_R s27_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s27_B s1_B s1_L (by decide +kernel)
def s27_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(17361641481138401520,4,[0,1,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_2
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,32,64,128,512,2048,4096]
def s27_QM : List Nat := [1,4,16,256,1024,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 3 3 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0,1,2]]
def s27_d_5 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 9 [1093043712039904]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 254457261656114056
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s28_B s11_B s11_L (by decide +kernel)
def s28_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[3,7,8,9],[0,1,2,4,5,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [8,128,256,512]
def s28_QM : List Nat := [1,2,4,16,32,64,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 4095 4 12 4096 68736258049 281474976710655 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := [[0]]
def s28_d_4 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_4 : LevelN true s28_T 4 s28_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1504]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 5 := lowSearch s28_B s28_l_4 (by decide +kernel)

def s29_T : Nat := 9852337469565601978
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
def s29_Z : List SliceD := []
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := fun _ h => by cases h
def s29_C : List (Nat × List (Nat × Nat × Nat)) := []
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,32,128,2048,32768]
def s29_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := []
def s29_d_3 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 0 []) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 254731057231363212
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,4,12),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (6124988953138320640,4,[1,2,4],false) := mkSlice (w := 8) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s30_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (93823560602965,3,[3,1,2],false) := mkSlice (w := 0) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (2459565876494606882,4,[3,2,4],false) := mkSlice (w := 1) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_4 : SliceProp true s30_R s30_T (1229782938247303441,4,[3,2,4],false) := mkSlice (w := 0) s30_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_5 : SliceProp true s30_R s30_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s30_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_6 : SliceProp true s30_R s30_T (361700864190383365,4,[3,1,4],false) := mkSlice (w := 0) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_7 : SliceProp true s30_R s30_T (6148914691236517205,7,[3,1,2,4],false) := mkSlice (w := 0) s30_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_8 : SliceProp true s30_R s30_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_9 : SliceProp true s30_R s30_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s30_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_10 : SliceProp true s30_R s30_T (12297829382473034410,6,[1,2,3,4],false) := mkSlice (w := 1) s30_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_11 : SliceProp true s30_R s30_T (11574427654092267680,3,[1,3,4],false) := mkSlice (w := 5) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_12 : SliceProp true s30_R s30_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s30_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_13 : SliceProp true s30_R s30_T (1085102592571150095,6,[0,3,1,4],false) := mkSlice (w := 0) s30_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_14 : SliceProp true s30_R s30_T (281470681808895,4,[1,3,2,0],false) := mkSlice (w := 0) s30_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_15 : SliceProp true s30_R s30_T (13889313184910721216,3,[0,3,4],false) := mkSlice (w := 6) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_16 : SliceProp true s30_R s30_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s30_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_17 : SliceProp true s30_R s30_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s30_B s29_B s29_L (by decide +kernel)
def s30_Z : List SliceD := [(6124988953138320640,4,[1,2,4],false),(12249977906276641280,4,[1,2,4],false),(93823560602965,3,[3,1,2],false),(2459565876494606882,4,[3,2,4],false),(1229782938247303441,4,[3,2,4],false),(723401728380766730,4,[1,3,4],false),(361700864190383365,4,[3,1,4],false),(6148914691236517205,7,[3,1,2,4],false),(1085086035472220160,4,[0,3,1],false),(12297641735351828480,4,[1,2,3],false),(12297829382473034410,6,[1,2,3,4],false),(11574427654092267680,3,[1,3,4],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,6,[0,3,1,4],false),(281470681808895,4,[1,3,2,0],false),(13889313184910721216,3,[0,3,4],false),(18446462603027742720,5,[0,1,2,3],false),(14757395258967641292,4,[4,3,2,0],true)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_17
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[(1,0,1)]),(2,[]),(3,[(0,0,1),(0,0,2)]),(4,[]),(5,[]),(6,[]),(7,[(2,0,3),(1,4,1)]),(8,[(3,0,2),(1,3,1)]),(9,[]),(10,[]),(11,[]),(7,[]),(1,[]),(4,[(0,0,2)]),(7,[(2,0,1),(2,4,2)]),(3,[]),(7,[(3,1,3),(3,4,0)]),(7,[(2,0,3),(2,0,1)]),(8,[(1,0,1),(0,3,2)]),(7,[(1,1,3),(0,4,0)]),(8,[(2,0,1)]),(12,[]),(3,[(0,0,1)]),(13,[]),(14,[]),(8,[]),(3,[(0,0,2)]),(15,[]),(16,[]),(0,[(2,0,1)]),(7,[(1,2,3),(0,4,0)]),(4,[(2,0,2)]),(3,[(2,0,2)]),(17,[]),(7,[(1,1,3)]),(8,[(3,0,2)]),(8,[(1,0,1)]),(7,[(2,0,3)]),(13,[(1,1,2)]),(13,[(0,1,2)]),(13,[(3,1,2)]),(7,[(1,1,2),(1,2,3)]),(7,[(1,1,2),(0,4,0)]),(4,[(0,0,1)]),(13,[(2,1,2)]),(7,[(1,1,2),(0,4,3)]),(7,[(1,1,2),(0,0,3)]),(7,[(2,1,2),(2,0,2)]),(7,[(2,1,2),(0,0,3)]),(4,[(2,0,1)]),(13,[(1,1,2),(0,4,3)]),(7,[(2,0,1),(1,4,2)]),(7,[(2,0,1),(1,4,3)]),(7,[(3,1,3),(1,4,2)]),(7,[(2,0,2),(1,4,1)]),(7,[(2,0,2),(1,2,3)]),(7,[(1,2,3),(2,4,1)]),(7,[(0,0,3),(1,2,3)]),(7,[(0,0,3),(1,4,1)]),(7,[(0,0,3),(1,4,2)]),(7,[(1,1,2)]),(7,[(2,1,2)]),(7,[(2,0,1)]),(7,[(3,1,3)]),(7,[(2,0,2)]),(7,[(1,2,3)]),(7,[(3,2,3)]),(7,[(0,0,3)])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[2,3,7,10,11,12,13,14,15,19,23,24,25],[0,4,5,6,8,9,16,17,18,21,22,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,128,1024,2048,4096,8192,16384,32768,524288,8388608,16777216,33554432]
def s30_QM : List Nat := [1,16,32,64,256,512,65536,131072,262144,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 70 70 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[5,1,30,25,27,35,11,13,17,23,6,7,10,26,14,12],[29,0,3,41,15,33,18,32,40,71,75,70,72,73,74,76],[31,78,79,86,46,80,88,44,21,77,28,81,82,83,85,87],[92,95,97,42,103,123,148,152,64,65,69,89,96,38,101,102],[106,107,109,110,111,128,133,135,138,151,62,8,36,84,90,91],[98,39,100,104,105,108,116,117,119,120,124,125,126,127,129,130],[132,134,136,140,143,144,59,154,157,66,9,16,19,24,34,37],[93,94,99,43,45,112,113,114,115,118,49,121,122,131,51,52],[137,139,141,142,145,146,147,149,150,153,155,156,60,61,67,68],[158,2,4,20,22,47,48,50,53,54,55,56,57,58,63,159],[160,161,162,163,164,165,166,167,168,169]]
def s30_d_3 : List (List Nat) := [[w12,w25,w341,w41],[w342,w12,w25,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_3 : LevelN true s30_T 3 s30_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [27499]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide +kernel)
def s30_x_3 := toC16 s30_d_3
theorem s30_n_3 : 2 = s30_d_3.length := rfl
def s30_d_4 : List (List Nat) := [[w5,w0,w54,w117,w1],[w100,w5,w0,w117,w1],[w101,w114,w0,w3,w1],[w101,w0,w3,w118,w1],[w5,w0,w54,w234,w1],[w2,w5,w54,w25,w41],[w235,w2,w5,w3,w41],[w176,w12,w25,w3,w41],[w69,w2,w5,w236,w3],[w2,w5,w190,w86,w25],[w157,w2,w5,w86,w25],[w33,w5,w0,w237,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 2) (nx := s30_x_3) (decHints s30_P 7 [531261938323908081]) s30_cfg s30_l_3 s30_n_3 rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
theorem s30_n_4 : 12 = s30_d_4.length := rfl
def s30_d_5_0 : List (List Nat) := [[w5,w0,w12,w3,w117,w1],[w19,w5,w0,w3,w117,w1],[w13,w5,w0,w3,w117,w1],[w61,w5,w0,w54,w3,w1],[w61,w5,w0,w87,w3,w1],[w61,w5,w119,w0,w3,w1],[w61,w100,w5,w0,w3,w1],[w343,w5,w0,w3,w1],[w61,w5,w0,w138,w3,w1],[w13,w61,w5,w0,w25,w3],[w5,w0,w25,w3,w238,w1],[w5,w0,w3,w238,w1],[w101,w0,w12,w3,w1],[w5,w0,w54,w3,w7,w1],[w5,w0,w344,w3,w1],[w5,w0,w87,w3,w7,w1],[w239,w5,w0,w3,w7,w1],[w5,w119,w0,w3,w7,w1],[w64,w5,w0,w25,w7,w1],[w57,w101,w5,w0,w3,w1],[w13,w101,w5,w0,w3,w1],[w101,w5,w0,w25,w3,w1],[w100,w5,w0,w3,w7,w1],[w19,w240,w5,w0,w3,w1],[w240,w5,w0,w3,w1],[w5,w114,w0,w3,w7,w1],[w5,w0,w138,w3,w7,w1],[w13,w5,w0,w25,w3,w7],[w5,w0,w3,w7,w118,w1],[w345,w5,w0,w25,w3,w1],[w5,w0,w12,w3,w234,w1],[w139,w5,w0,w54,w3,w1],[w139,w5,w0,w87,w3,w1],[w40,w2,w12,w3,w1,w41],[w2,w5,w54,w3,w1,w41],[w2,w5,w87,w3,w41],[w2,w5,w12,w25,w3,w41],[w241,w2,w5,w12,w1],[w5,w0,w54,w346,w3,w1],[w2,w5,w54,w102,w3,w1],[w2,w5,w0,w54,w25,w1],[w52,w2,w5,w0,w54,w1],[w235,w2,w5,w0,w3,w1],[w2,w5,w0,w347,w3,w1],[w348,w2,w5,w0,w3,w1],[w2,w5,w0,w349,w3,w1],[w2,w5,w0,w191,w25,w1],[w52,w2,w5,w0,w191,w1],[w350,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w351,w1],[w352,w2,w5,w0,w3,w1],[w2,w5,w353,w102,w3,w1],[w354,w2,w5,w102,w3,w1],[w2,w5,w102,w25,w3,w1],[w69,w2,w5,w102,w3,w1],[w69,w242,w2,w5,w0,w3],[w2,w70,w114,w0,w3,w1],[w355,w2,w5,w0,w3,w1],[w2,w70,w5,w0,w120,w1],[w2,w70,w0,w3,w118,w1],[w2,w70,w243,w0,w3,w1],[w18,w2,w5,w3,w1,w356],[w18,w2,w5,w43,w3,w1],[w2,w5,w0,w3,w244,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_0 : LevelN true s30_T 5 s30_d_5_0 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 244 [2242424325465491968,3109834182307600,13436466811353385803,12800561253261747811,7187515325925515696,52354361567851446,800263121380461312,11869386812798010352,3179492533566027,13872763264405909823,7386385503714722061,798838154911135863,4368517025500009969,13261851860413056769,13022077782018171894,17024805835495458740,7731391293355142140,5434537754833107291,18088057574590290251,246404362408785554,9248995699051686176,5526394164795344304,25540018]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5_1 : List (List Nat) := [[w2,w5,w0,w3,w357,w1],[w40,w2,w5,w0,w120,w1],[w245,w5,w119,w0,w3,w1],[w2,w5,w236,w3,w1],[w69,w2,w5,w119,w0,w3],[w2,w5,w0,w190,w3,w1],[w2,w5,w0,w86,w25,w3],[w2,w5,w190,w86,w3,w1],[w157,w2,w5,w86,w3,w1],[w2,w5,w86,w25,w3],[w69,w2,w5,w86,w3],[w358,w2,w5,w0,w3,w1],[w2,w5,w359,w0,w3,w1],[w2,w5,w0,w25,w360,w3],[w158,w100,w5,w0,w3,w1],[w2,w5,w0,w237,w3,w1],[w100,w5,w361,w0,w3,w1],[w246,w5,w0,w138,w3,w1],[w57,w2,w5,w25,w3,w41],[w2,w362,w5,w0,w3,w1],[w363,w2,w5,w0,w25,w3],[w2,w364,w5,w0,w120,w1],[w365,w2,w5,w0,w120,w1],[w5,w0,w3,w247,w118,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_5_1 : LevelN true s30_T 5 s30_d_5_1 := levelStep_fast (nl := 12) (nx := s30_x_4) (decHints s30_P 87 [11046058458343060086,249506041209387851,5190328486325654587,3110857575449209899,12890617682741394428,7150224442439822002,8519425209937651632,2002775595980821427,90491]) s30_cfg s30_l_4 s30_n_4 rfl (by decide +kernel)
def s30_d_5 : List (List Nat) := (s30_d_5_0 ++ s30_d_5_1)
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := (LevelN_append s30_l_5_0 s30_l_5_1)
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 88 = s30_d_5.length := by decide +kernel
def s30_d_6_0 : List (List Nat) := [[w5,w0,w3,w117,w1],[w61,w5,w0,w12,w3,w1],[w64,w61,w5,w0,w3,w1],[w19,w61,w5,w0,w3,w1],[w57,w61,w5,w0,w3,w1],[w13,w61,w5,w0,w3,w1],[w61,w5,w0,w25,w3,w1],[w5,w0,w12,w3,w7,w1],[w64,w5,w0,w3,w7,w1],[w101,w5,w0,w3,w1],[w19,w5,w0,w3,w7,w1],[w57,w5,w0,w3,w7,w1],[w13,w5,w0,w3,w7,w1],[w5,w0,w25,w3,w7,w1],[w139,w5,w0,w12,w3,w1],[w2,w0,w12,w3,w6,w1],[w40,w2,w0,w12,w3,w1],[w2,w5,w12,w3,w10,w1],[w2,w5,w12,w3,w1,w41],[w2,w5,w0,w54,w12,w3,w1],[w2,w5,w0,w54,w3,w1],[w71,w2,w5,w0,w12,w3,w1],[w181,w2,w5,w0,w3,w1],[w2,w5,w0,w87,w12,w3,w1],[w2,w5,w0,w87,w3,w1],[w248,w2,w5,w0,w3,w1],[w2,w5,w0,w12,w25,w3,w1],[w52,w2,w5,w0,w12,w3,w1],[w2,w5,w0,w191,w3,w1],[w2,w5,w0,w366,w3,w1],[w58,w2,w0,w3,w6,w1],[w58,w57,w2,w5,w3,w1],[w58,w2,w5,w0,w25,w3,w1],[w52,w58,w2,w5,w0,w3,w1],[w2,w5,w0,w102,w3,w1],[w2,w5,w102,w3,w1],[w242,w2,w5,w0,w3,w1],[w57,w2,w70,w5,w0,w3,w1],[w2,w70,w5,w0,w3,w1,w41],[w13,w2,w70,w5,w0,w3,w1],[w2,w70,w5,w0,w25,w3,w1],[w69,w2,w70,w5,w0,w3,w1],[w18,w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_0 : LevelN true s30_T 6 s30_d_6_0 := levelStep_fast (nl := 88) (nx := s30_x_5) (decHints s30_P 1099 [8076925556492992704,1270483601471838977,12817638584661811482,13884791165414297105,11866985364672159232,1520839245039848011,1968073815808999696,2235192858795637531,5481250961064919473,14576850179279729120,12731880725885119150,12257286016683061684,480313183319427915,16191635903819657301,1276711168430023105,1241695755835292513,5407446131469728571,12805917043018648331,13261702328567402771,9965059150738130608,2447789183258698936,1154242781298321030,1985012116330164408,7357687586205224219,1360119308428467718,13402987480630801120,13266216580363263905,7531655856089511088,9231022465596342118,5417280187970015232,837686348189997851,1081058224748798129,7647377238599074994,800246154016787366,369025384157589690,12732168458309714316,1276719578075148468,76872622115067711,9261405724615946376,1128619001330237616,9822827649181135795,6557329066975521621,3843459285741949915,3458776609874531125,12682286084341149744,13092165012667619542,12914220042250662070,40701084054390453,5407560868843242297,6571742002126211993,5269011006754930845,17612245831161742340,5778980115841823584,13601658972461940528,14712529685550593656,13057817927175716747,13333103539728373430,12836021280610162870,13308193008484581618,8599173063727463190,13354627696554251605,14527652203549947060,13061163514976773625,4837754078076761031,4940998823041478709,7374436257218105643,5022623083106957142,593097871914126165,17709267726141503749,7769819113297457536,533789805961495473,13569898437443687,2462062279820247132,605565927856742187,1237157578320913187,16178531145665744447,12683740968782650242,10455444816514880949,4565254963447044420,17319819370300747967,10114841475172970705,2239291898777044400,3738135534025852364,11004980652360620848,11387670702258174347,11004951361496002056,13771844578733690959,2473489052364924534,577290539993522363,838673084179232048,4619021010587367808,336934427832662537,3148587899254678818,212319127332733680,2967875526881146471,16238104162527285938,165387697]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_1 : List (List Nat) := [[w18,w2,w5,w3,w1],[w2,w5,w0,w3,w8,w1],[w2,w5,w0,w3,w8],[w192,w2,w5,w0,w3],[w2,w5,w0,w367,w3,w1],[w2,w5,w0,w3,w244,w1],[w40,w2,w5,w0,w3,w1,w41],[w40,w13,w2,w5,w0,w3,w1],[w64,w245,w5,w0,w3,w1],[w2,w5,w0,w180,w3,w1],[w239,w2,w5,w0,w3,w1],[w64,w2,w5,w0,w3,w1,w368],[w64,w2,w5,w119,w0,w3,w1],[w2,w5,w119,w0,w3,w1],[w64,w2,w5,w0,w25,w3,w1],[w69,w64,w2,w5,w0,w3,w1],[w2,w5,w0,w86,w3,w1],[w2,w5,w86,w3,w1],[w369,w2,w5,w0,w3,w1],[w2,w81,w5,w0,w3,w10,w1],[w57,w2,w81,w5,w0,w3,w1],[w2,w81,w5,w0,w25,w3],[w69,w2,w81,w5,w0,w3],[w2,w5,w0,w370,w3,w1],[w2,w5,w0,w371,w3,w1],[w72,w2,w5,w0,w25,w3],[w19,w158,w5,w0,w3,w1],[w2,w5,w0,w103,w3,w1],[w19,w2,w5,w0,w3,w73,w1],[w19,w2,w100,w5,w0,w3,w1],[w2,w100,w5,w0,w3,w1],[w66,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w99,w1],[w57,w246,w5,w0,w3,w1],[w2,w5,w114,w0,w3,w1],[w372,w2,w5,w0,w3,w1],[w57,w2,w5,w0,w138,w3,w1],[w2,w5,w0,w138,w3,w1],[w57,w2,w5,w3,w1,w41],[w57,w2,w5,w0,w25,w3,w1],[w373,w2,w5,w0,w3,w1],[w2,w5,w0,w25,w3,w41],[w2,w5,w0,w120,w3,w1],[w2,w5,w0,w120,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_1 : LevelN true s30_T 6 s30_d_6_1 := levelStep_fast (nl := 88) (nx := s30_x_5) (decHints s30_P 995 [10542805649783624161,17669024182860387631,16242063904839963956,13346757911912981793,13321931381077767602,5958791540219035155,1347789441474631067,2181960188777325086,605847842080032225,3536325786594378526,8103812397242327595,12752286698231169030,2565375032655221291,13905382845555280655,9326957794508211201,517662286291817658,13147824485979717760,6150891328568153588,7374523592525154716,3124290008221316950,12852814957564890197,13238829962195858162,3841888411545138815,5774181188634999083,3107521475176886965,4252814571435572232,7423970685094792993,10664579108715391079,17596488508123505812,17302795133884695682,3398973358082423156,8576655271112406089,194258416826523650,17298389026300889088,12939011393537059732,2864221960906716083,1229731983266083506,2613542623829365429,13453294091960167214,1462033026898375089,13149885709478378945,4846763482772999617,464001081396290116,4277896571400872072,1989220721454492450,9645283673348891,13635557555948913079,8409830196579631584,6062728306756990582,4252295872971228308,12345804446977732945,14679056063203862280,383818825265296852,12877398523136790562,3860448508761226098,10741431537739563824,360594143125418257,3617028506410828469,13409632509892800993,2208380164383674544,6293122561950325259,5795972034347755367,229988228748474670,9058354813651266352,10683822910901675625,13695198285180221364,7451043386512151591,4833120191397736719,13372360786943622721,13092317147127100309,15301889350687978676,4837782147244823628,7377379756662825650,3336904898228922229,17448143901303722547,2500326529395530674,12917214010657714747,2462394919957634626,8986759017661247777,17655519824307216822,2514191897372613536,13394194238172967714,6871354976235299260,103499654112688]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6_2 : List (List Nat) := [[w241,w2,w5,w0,w1],[w13,w2,w5,w0,w25,w3],[w5,w0,w25,w3,w247,w1],[w2,w5,w0,w25,w3,w118,w1],[w2,w5,w0,w3,w118,w1],[w374,w2,w5,w0,w25,w3,w1],[w2,w5,w0,w25,w3,w249,w1],[w2,w5,w0,w3,w249,w1],[w92,w2,w5,w0,w3,w1],[w2,w5,w243,w0,w3,w1],[w2,w5,w189,w0,w3,w1],[w2,w5,w0,w82,w3,w1],[w2,w5,w82,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_6_2 : LevelN true s30_T 6 s30_d_6_2 := levelStep_fast (nl := 88) (nx := s30_x_5) (decHints s30_P 330 [16293482165171006945,4268108581722715201,8881402141662651435,4914187486376962940,3115218994239341092,12804773943770921499,1275559800810484146,13054592890671657275,7446444651417248002,5958795789021308263,1320136676607604021,17632351960229303217,5429953645094671397,4973386407779393355,3549719569432660292,4914033511417231123,2458424098026426627,2241492675846304181,4914027893005500960,8336692042269723571,6004059033860208241,16229588918654345273,5301881781282566513,3667089068171284560,16229651530826064402,12817626728696255410,1820627557550306370,62]) s30_cfg s30_l_5 s30_n_5 rfl (by decide +kernel)
def s30_d_6 : List (List Nat) := (s30_d_6_0 ++ (s30_d_6_1 ++ s30_d_6_2))
theorem s30_l_6 : LevelN true s30_T 6 s30_d_6 := (LevelN_append s30_l_6_0 (LevelN_append s30_l_6_1 s30_l_6_2))
def s30_x_6 := toC16 s30_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_n_6 : 100 = s30_d_6.length := by decide +kernel
def s30_d_7_0 : List (List Nat) := [[w61,w5,w0,w3,w1],[w5,w0,w3,w7,w1],[w2,w5,w0,w12,w3,w1],[w58,w2,w5,w0,w3,w1],[w2,w70,w5,w0,w3,w1],[w2,w5,w0,w3,w6,w1],[w40,w2,w5,w0,w3,w1],[w64,w2,w5,w0,w3,w1],[w2,w81,w5,w0,w3,w1],[w2,w5,w0,w3,w1,w15],[w72,w2,w5,w0,w3,w1],[w19,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w10,w1],[w57,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w1,w41]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_0 : LevelN true s30_T 7 s30_d_7_0 := levelStep_fast (nl := 100) (nx := s30_x_6) (decHints s30_P 946 [11595367051689879415,11797790559611650992,4259063074434169404,2190937913071144648,13411263230222565816,2189060661617040801,16933728177651511472,8099863634109478963,644279645270843240,13852316188167518216,3329518228506427480,4751670474477614012,15358440640975166801,8097578166266368246,369013698762834403,247416535650533888,3473177876457710382,3527131382450946099,6944674446162588131,16009481475354736,995299030404823071,6773763505989485056,1120167021910102411,4251399154476089591,7525920151691100288,17311081055521958000,5773000168304543089,11813277247479144784,1153022502303937521,12822329926065340222,16172538413691895825,281681147850801,10119034887684948482,15933609166948538080,9682826640117326328,1510310410819460358,3395623203173152213,2017627820384071461,9259556760186814592,14196754500152217680,2519123825460097305,11386796430321623281,3386759842908741128,281488698393331,153687940282712655,17488640958760562496,315571582214754,2887352837031886875,289961175597655854,2180566020683793668,8282931438624584418,2482154519591523042,2459284405812994848,2170735612563432783,1093849023173764576,15017365541317778989,7879099616847865726,3424126948865660212,578715575789624841,289646693306927816,6576860880948954373,837963285552382500,837963212151206842,3720177850401207975,3391229280600142669,3545199198880420602,797455037137871182,8638731702516731815,3544433364336335625,13641338341101918494,3691600655047910128,13406000232870551731,6562132729670001568,1093865855511710479,13417895308924105534,6848598035340139424,7089354530587075235,13627711748574526515,1093880269294808613,17501765447143538238,3734313203958936308,3]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7_1 : List (List Nat) := [[w13,w2,w5,w0,w3,w1],[w2,w5,w0,w25,w3,w1],[w2,w5,w0,w3,w1,w17],[w69,w2,w5,w0,w3,w1],[w52,w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_7_1 : LevelN true s30_T 7 s30_d_7_1 := levelStep_fast (nl := 100) (nx := s30_x_6) (decHints s30_P 337 [15295355116604270347,3765362557396856902,2179665303835708211,11682542242952763915,2469589012569977315,4909581051106577972,4256941013762031569,4287381860959796081,4261445462752678166,6264554652982899771,1261283678474401391,4809016617464934959,1462494171484882675,2474152040916634945,16229651521947701522,16221480041792876071,16293489566690586145,16290612845177086514,17447638895950176882,2464069613827269302,1962183735576240893,2405468774548050865,3030660388474862382,16303842370172890127,8002921921464701458,2193207874448003356,4264380879979295518,12817607205797898465,1243596158712066594,135714]) s30_cfg s30_l_6 s30_n_6 rfl (by decide +kernel)
def s30_d_7 : List (List Nat) := (s30_d_7_0 ++ s30_d_7_1)
theorem s30_l_7 : LevelN true s30_T 7 s30_d_7 := (LevelN_append s30_l_7_0 s30_l_7_1)
def s30_x_7 := toC16 s30_d_7
theorem s30_n_7 : 20 = s30_d_7.length := rfl
def s30_d_8 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_8 : LevelN true s30_T 8 s30_d_8 := levelStep_fast (nl := 20) (nx := s30_x_7) (decHints s30_P 32 [2032504329401844455,14395420603629945644,4409621288299868378,263998860]) s30_cfg s30_l_7 s30_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 9 := lowSearch s30_B s30_l_8 (by decide +kernel)

def s31_T : Nat := 552262331160725418
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s31_B s11_B s11_L (by decide +kernel)
def s31_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,8,32,128,256,512,1024]
def s31_QM : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w2,w5,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 17883058413734028
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s32_B s31_B s31_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[2,7,11,16,19,21],[0,6,9,10,23,27,29])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,128,2048,65536,524288,2097152]
def s32_QM : List Nat := [1,64,512,1024,8388608,134217728,536870912]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 127 6 7 128 34630287489 4398046511103 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_5 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1504]) s32_cfg (LevelN_nil true s32_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 6 := lowSearch s32_B s32_l_5 (by decide +kernel)

def s33_T : Nat := 12144234419855097052
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,5,13),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := fun _ h => by cases h
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[],[2,3,4,10,12,13,19,27],[0,5,8,18,20])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide)) (by decide +kernel)
def s33_PM : List Nat := [4,8,16,1024,4096,8192,524288,134217728]
def s33_QM : List Nat := [1,32,256,262144,1048576]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 31 8 5 32 35468117025 1099511627775 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := []
def s33_d_4 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_4 : LevelN true s33_T 4 s33_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T : Nat := 242819077102283434
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,16,20),(3,16,24),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (57421771435671756,4,[0,4,2],false) := mkSlice (w := 2) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (14355442858917939,4,[0,2,4],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (1229782938247303441,4,[4,2,3],false) := mkSlice (w := 0) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (3674993371882992384,3,[0,4,2],false) := mkSlice (w := 8) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (1085102592571150095,6,[0,4,1,3],false) := mkSlice (w := 0) s34_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (3472328296227680304,4,[0,3,4],false) := mkSlice (w := 4) s34_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (361700864190383365,4,[4,1,3],false) := mkSlice (w := 0) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (6148914691236517205,5,[4,1,2,3],false) := mkSlice (w := 0) s34_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (14757395258967641292,5,[0,2,3,4],false) := mkSlice (w := 2) s34_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (71777214294589695,6,[1,0,4,2],false) := mkSlice (w := 0) s34_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (3689348814741910323,6,[0,3,4,2],false) := mkSlice (w := 0) s34_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_14 : SliceProp true s34_R s34_T (1080880403494997760,3,[0,4,1],false) := mkSlice (w := 8) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_15 : SliceProp true s34_R s34_T (3689292520605548544,4,[0,3,2],false) := mkSlice (w := 16) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_16 : SliceProp true s34_R s34_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s34_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_17 : SliceProp true s34_R s34_T (71776119077928960,4,[1,0,2],false) := mkSlice (w := 16) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_18 : SliceProp true s34_R s34_T (13889313184910721216,4,[0,3,4],false) := mkSlice (w := 6) s34_B s11_B s11_L (by decide +kernel)
def s34_Z : List SliceD := [(57421771435671756,4,[0,4,2],false),(1085086035472220160,4,[0,1,3],false),(14355442858917939,4,[0,2,4],false),(1229782938247303441,4,[4,2,3],false),(3674993371882992384,3,[0,4,2],false),(1085102592571150095,6,[0,4,1,3],false),(3472328296227680304,4,[0,3,4],false),(6148820867675914240,4,[1,2,3],false),(361700864190383365,4,[4,1,3],false),(6148914691236517205,5,[4,1,2,3],false),(14757395258967641292,5,[0,2,3,4],false),(71777214294589695,6,[1,0,4,2],false),(3689348814741910323,6,[0,3,4,2],false),(18446462603027742720,7,[0,1,2,3],false),(1080880403494997760,3,[0,4,1],false),(3689292520605548544,4,[0,3,2],false),(18374966859414961920,4,[0,1,2,4],false),(71776119077928960,4,[1,0,2],false),(13889313184910721216,4,[0,3,4],false)]
theorem s34_Z_ok : ∀ s ∈ s34_Z, SliceProp true s34_R s34_T s := by
  intro s hs
  unfold s34_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s34_s_18
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(1,0,1)]),(8,[]),(9,[]),(10,[]),(7,[]),(11,[]),(12,[]),(13,[]),(14,[]),(13,[(1,1,2),(1,0,3)]),(15,[]),(13,[(1,0,3),(2,1,2)]),(16,[]),(17,[]),(18,[(1,0,1)]),(13,[(1,2,3),(1,0,3)]),(13,[(1,1,2),(2,4,0)]),(13,[(1,1,2),(1,2,3)]),(13,[(1,2,3),(2,4,0)]),(18,[]),(13,[(1,0,1)]),(13,[(1,0,2)]),(13,[(1,0,3)]),(13,[(1,1,2)]),(13,[(2,1,2)]),(13,[(1,1,3)]),(13,[(1,2,3)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,5,9,11,13,17,18,19,20,22,24,25],[2,8,10,12,16,21,23,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,32,512,2048,8192,131072,262144,524288,1048576,4194304,16777216,33554432]
def s34_QM : List Nat := [4,256,1024,4096,65536,2097152,8388608,67108864,134217728,268435456,536870912,1073741824]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 35 35 4095 13 12 4096 (ofL [281543712968705,281543712968705,16781313]) (ofL [1152921504606846975,1152921504606846975,68719476735]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[6,10,14,4,9,11,13,7,12,15,0,3,1,31,18,5],[8,30,36,27,35,20,24,32,2,37,16,25,26,29,17,19],[21,38,39,40,44,33,34,22,23,28,41,42,43,45]]
def s34_d_3 : List (List Nat) := [[w2,w87,w22,w10],[w2,w87,w7,w99]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 3 [111034]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 2 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w2,w87,w7,w10,w1],[w2,w12,w22,w10,w1],[w2,w12,w7,w99,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 2) (nx := s34_x_3) (decHints s34_P 12 [12906079630780996571,78755773]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 3 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w2,w12,w3,w79,w1],[w2,w12,w7,w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 3) (nx := s34_x_4) (decHints s34_P 37 [5429990356314161203,11879171129647319899,13022070567831450426,1214]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 2 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w2,w5,w0,w221,w1],[w2,w5,w0,w3,w79,w1],[w35,w2,w12,w3,w1],[w2,w0,w12,w3,w7,w1],[w58,w2,w0,w3,w7,w1],[w2,w5,w0,w7,w10,w1],[w2,w222,w0,w3,w1],[w139,w2,w5,w0,w3,w1],[w139,w2,w0,w12,w3,w1],[w2,w12,w3,w10,w1],[w137,w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 2) (nx := s34_x_5) (decHints s34_P 359 [16437667217096465889,16400776549207461510,1748526971764417825,2536409498190973057,6788945771504048947,1953255310306423527,15783780457720798043,12971497243163640628,3721035032461296767,2536722531163033530,15783762865267946275,5407472180240057411,14605526974143871820,4669189597240707653,13672946068605004464,3739449928944631242,1448421490573797,11220342851774853155,3833499191520607161,14111614705575749,13491442783259069267,12052887374673691459,5168521893899819957,8125649620319816203,535515701408334,4820835604689037835,11032798766143907154,2050417061844960284,28]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 11 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w2,w5,w85,w0,w3,w1],[w63,w2,w5,w0,w3,w1],[w2,w5,w0,w9,w3,w1],[w35,w2,w5,w0,w3,w1],[w2,w5,w0,w3,w7,w1],[w33,w2,w5,w0,w3,w1],[w2,w5,w0,w12,w3,w1],[w2,w0,w12,w3,w1],[w58,w2,w0,w3,w1],[w2,w5,w0,w3,w6,w1],[w2,w5,w0,w3,w10,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 11) (nx := s34_x_6) (decHints s34_P 656 [1374463283920245218,3325167413461394195,6004800581163896917,17025655279474791254,2174898358227351368,13407604222871011617,2486428521533414937,5016487865548415506,3314963799275268206,3837686870733570369,39252046346925378,4919694715861298689,198941797496867145,1589788402672279808,16249428982777319803,12695653813483274241,3552925454935727630,14416838321718247729,2190011893571673109,11783302674783019875,322764139725088363,7018415177824159739,7380181086251150126,1158025308672168470,9336403006349906196,1231753629504267745,2191052010566136883,2473129453558334180,11749136429757772256,153225890459496627,5918383167678599714,11913539946229531170,13447947882683610469,4743790204595219360,13835658574416880748,13054575611923357193,16297167650058546001,808329191966040579,13596574768673010611,7544500374212489395,14067891415326987550,7290806775956263466,13235106739651937566,5815743809033767800,10116806629543729497,4734459072826394214,2818798034098782396,449806577262077783,14392429499028529248,125401467]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
def s34_x_7 := toC16 s34_d_7
theorem s34_n_7 : 11 = s34_d_7.length := rfl
def s34_d_8 : List (List Nat) := [[w2,w5,w0,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_8 : LevelN true s34_T 8 s34_d_8 := levelStep_fast (nl := 11) (nx := s34_x_7) (decHints s34_P 32 [14395200743724792242,13979685675841218920,44637985148147241]) s34_cfg s34_l_7 s34_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 9 := lowSearch s34_B s34_l_8 (by decide +kernel)

def s35_T : Nat := 393766931115933776
def s35_R : List Nat := [0,1,2,3,4,5]
def s35_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,0,4),(3,4,12),(4,1,17),(5,5,37)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (1431633920,4,[1,2,3],false) := mkSlice (w := 16) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_1 : SliceProp true s35_R s35_T (252641280,4,[1,3,0],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_2 : SliceProp true s35_R s35_T (4919131751843889152,4,[2,4,3],false) := mkSlice (w := 34) s35_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_3 : SliceProp true s35_R s35_T (286331153,4,[4,2,3],false) := mkSlice (w := 0) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_4 : SliceProp true s35_R s35_T (50529027,4,[4,0,3],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_5 : SliceProp true s35_R s35_T (16711935,6,[4,2,1,0],false) := mkSlice (w := 0) s35_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_6 : SliceProp true s35_R s35_T (1229782937960972288,4,[2,3,4],false) := mkSlice (w := 32) s35_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_7 : SliceProp true s35_R s35_T (12297829382473034410,5,[2,5,1,3,4],false) := mkSlice (w := 1) s35_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_8 : SliceProp true s35_R s35_T (3674993371027341312,4,[2,0,4],false) := mkSlice (w := 40) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_9 : SliceProp true s35_R s35_T (1224997790627664128,4,[5,4,2],false) := mkSlice (w := 8) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_10 : SliceProp true s35_R s35_T (6148820866244280320,4,[1,2,3],false) := mkSlice (w := 48) s35_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_11 : SliceProp true s35_R s35_T (4222189075169280,4,[4,0,1],false) := mkSlice (w := 32) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_12 : SliceProp true s35_R s35_T (983055,4,[4,0,1],false) := mkSlice (w := 0) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_13 : SliceProp true s35_R s35_T (14699973484109365248,4,[2,0,4],false) := mkSlice (w := 42) s35_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_14 : SliceProp true s35_R s35_T (71777214277877760,6,[2,4,0,1],false) := mkSlice (w := 32) s35_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_15 : SliceProp true s35_R s35_T (1229782938247303441,6,[5,4,2,3],false) := mkSlice (w := 0) s35_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_16 : SliceProp true s35_R s35_T (71777214294589695,8,[2,5,4,1,0],false) := mkSlice (w := 0) s35_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_17 : SliceProp true s35_R s35_T (217020518463700992,4,[4,0,3],false) := mkSlice (w := 32) s35_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_18 : SliceProp true s35_R s35_T (6148914689804861440,6,[1,2,4,3],false) := mkSlice (w := 32) s35_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_19 : SliceProp true s35_R s35_T (858993459,7,[4,2,0,3],false) := mkSlice (w := 0) s35_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_20 : SliceProp true s35_R s35_T (4294901760,7,[1,2,0,3],false) := mkSlice (w := 16) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_21 : SliceProp true s35_R s35_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) s35_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_22 : SliceProp true s35_R s35_T (4294967295,9,[4,2,1,3,0],false) := mkSlice (w := 0) s35_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_23 : SliceProp true s35_R s35_T (4899991162510656512,4,[5,4,2],false) := mkSlice (w := 10) s35_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_24 : SliceProp true s35_R s35_T (6148914691236517205,7,[5,1,4,2,3],false) := mkSlice (w := 0) s35_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_25 : SliceProp true s35_R s35_T (3689348814741910323,9,[5,2,0,4,3],false) := mkSlice (w := 0) s35_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_26 : SliceProp true s35_R s35_T (3689348813882916864,6,[2,0,4,3],false) := mkSlice (w := 32) s35_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_27 : SliceProp true s35_R s35_T (14757395258967641292,6,[5,2,3,0,4],false) := mkSlice (w := 2) s35_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_28 : SliceProp true s35_R s35_T (18446462598732840960,7,[1,2,0,3],false) := mkSlice (w := 48) s35_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_29 : SliceProp true s35_R s35_T (17361641481138401520,5,[4,3,0,1,5],true) := mkSlice (w := 4) s35_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_30 : SliceProp true s35_R s35_T (18446744069414584320,9,[2,1,3,0,4],false) := mkSlice (w := 32) s35_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_s_31 : SliceProp true s35_R s35_T (3689292519746568192,4,[0,2,3],false) := mkSlice (w := 48) s35_B s1_B s1_L (by decide +kernel)
def s35_Z : List SliceD := [(1431633920,4,[1,2,3],false),(252641280,4,[1,3,0],false),(4919131751843889152,4,[2,4,3],false),(286331153,4,[4,2,3],false),(50529027,4,[4,0,3],false),(16711935,6,[4,2,1,0],false),(1229782937960972288,4,[2,3,4],false),(12297829382473034410,5,[2,5,1,3,4],false),(3674993371027341312,4,[2,0,4],false),(1224997790627664128,4,[5,4,2],false),(6148820866244280320,4,[1,2,3],false),(4222189075169280,4,[4,0,1],false),(983055,4,[4,0,1],false),(14699973484109365248,4,[2,0,4],false),(71777214277877760,6,[2,4,0,1],false),(1229782938247303441,6,[5,4,2,3],false),(71777214294589695,8,[2,5,4,1,0],false),(217020518463700992,4,[4,0,3],false),(6148914689804861440,6,[1,2,4,3],false),(858993459,7,[4,2,0,3],false),(4294901760,7,[1,2,0,3],false),(858980352,4,[0,2,3],false),(4294967295,9,[4,2,1,3,0],false),(4899991162510656512,4,[5,4,2],false),(6148914691236517205,7,[5,1,4,2,3],false),(3689348814741910323,9,[5,2,0,4,3],false),(3689348813882916864,6,[2,0,4,3],false),(14757395258967641292,6,[5,2,3,0,4],false),(18446462598732840960,7,[1,2,0,3],false),(17361641481138401520,5,[4,3,0,1,5],true),(18446744069414584320,9,[2,1,3,0,4],false),(3689292519746568192,4,[0,2,3],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_31
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(0,0,2),(0,0,3)]),(7,[(0,0,1),(1,2,3)]),(2,[(2,0,2)]),(8,[(3,1,2)]),(9,[(2,0,1)]),(9,[]),(10,[(1,0,2)]),(11,[]),(12,[]),(5,[(1,1,3)]),(13,[(1,0,1)]),(14,[]),(15,[]),(5,[(0,0,3)]),(16,[(0,2,4),(0,2,3)]),(16,[(0,2,3),(3,2,4)]),(16,[(2,2,3)]),(16,[(0,2,4),(1,5,0)]),(17,[]),(7,[(1,2,3)]),(11,[(0,0,2)]),(18,[(2,1,3)]),(8,[]),(9,[(0,0,2)]),(2,[(0,0,2)]),(5,[(3,2,3)]),(19,[(3,2,3),(1,2,3)]),(16,[]),(20,[(1,0,3),(1,4,2)]),(21,[]),(1,[]),(22,[]),(16,[(2,2,4),(2,5,0)]),(16,[(1,0,4),(0,5,3)]),(16,[(1,0,4),(0,5,2)]),(16,[(0,2,4)]),(16,[(3,2,4)]),(16,[(0,2,3)]),(16,[(1,0,4),(0,2,3)]),(16,[(2,2,3),(1,0,4)]),(18,[]),(7,[(0,0,1)]),(23,[]),(24,[]),(0,[]),(25,[]),(9,[(3,0,2)]),(16,[(1,0,2),(1,5,4)]),(19,[]),(26,[]),(27,[]),(20,[(1,1,2),(1,0,3)]),(28,[(1,1,2),(1,0,3)]),(16,[(0,2,3),(1,5,0)]),(12,[(0,0,2)]),(21,[(1,0,1)]),(12,[(0,0,1)]),(20,[(2,1,2),(1,0,3)]),(11,[(2,0,2)]),(12,[(2,0,2)]),(4,[(0,0,2)]),(21,[(3,0,1)]),(1,[(2,0,1)]),(18,[(0,1,3)]),(20,[(1,2,3),(1,0,3)]),(10,[]),(16,[(0,2,3),(2,5,4)]),(16,[(2,2,4)]),(11,[(2,0,1)]),(28,[(1,2,3),(1,0,3)]),(5,[(2,2,3)]),(16,[(3,0,3),(3,5,4)]),(25,[(3,1,3),(0,5,4)]),(25,[(3,1,4),(3,5,3)]),(25,[(0,3,4),(1,5,1)]),(12,[(0,0,2),(0,0,1)]),(20,[(1,0,3)]),(5,[(0,2,3),(1,4,1)]),(5,[(0,2,3),(3,4,0)]),(16,[(1,3,4),(0,5,2)]),(5,[(1,2,3),(0,4,0)]),(5,[(3,2,3),(1,4,1)]),(28,[(1,0,3),(2,4,1)]),(20,[(1,0,3),(2,4,1)]),(20,[(1,0,3),(1,4,1)]),(20,[]),(28,[]),(25,[(2,1,2),(3,2,3)]),(16,[(1,0,4)]),(7,[]),(29,[]),(18,[(3,1,3)]),(20,[(1,1,2),(1,2,3)]),(22,[(1,1,4),(1,3,4)]),(16,[(3,0,4),(1,0,4)]),(28,[(1,1,2),(1,2,3)]),(15,[(0,1,2)]),(12,[(2,0,1)]),(15,[(2,1,2)]),(16,[(3,0,4)]),(25,[(1,1,2),(0,5,4)]),(16,[(2,3,4),(2,5,0)]),(28,[(1,0,3)]),(15,[(1,1,2)]),(20,[(1,1,2),(2,0,3)]),(28,[(1,1,2),(2,0,3)]),(20,[(1,1,2),(1,1,3)]),(20,[(1,1,2),(2,4,3)]),(28,[(1,1,2)]),(20,[(1,1,2),(1,4,3)]),(16,[(1,0,4),(2,5,2)]),(30,[]),(20,[(1,1,2)]),(20,[(3,1,3),(1,1,2)]),(20,[(1,1,2),(3,4,3)]),(20,[(1,1,2),(0,4,3)]),(28,[(1,1,2),(0,4,3)]),(16,[(3,0,4),(3,5,2)]),(25,[(2,1,2),(3,5,4)]),(31,[]),(20,[(2,1,2),(2,0,3)]),(16,[(2,2,4),(1,5,0)]),(28,[(1,2,3),(2,4,1)]),(20,[(1,2,3)]),(28,[(1,2,3)]),(25,[(3,1,4)]),(16,[(3,0,2)]),(25,[(3,1,3)]),(25,[(0,3,4)]),(25,[(1,2,4),(0,3,4)]),(20,[(1,2,3),(2,4,1)]),(13,[]),(16,[(0,2,4),(2,5,0)]),(28,[(1,2,3),(0,4,1)]),(16,[(3,0,2),(0,2,4)]),(28,[(1,1,2),(1,4,3)]),(20,[(1,0,3),(2,4,2)]),(16,[(2,2,4),(3,5,3)]),(28,[(2,1,3),(1,0,3)]),(16,[(0,3,4),(1,5,0)]),(16,[(0,3,4),(3,5,2)]),(16,[(0,3,4),(3,0,3)]),(16,[(0,3,4)]),(16,[(0,3,4),(0,2,3)]),(16,[(1,3,4),(2,5,0)]),(16,[(1,3,4)]),(16,[(0,2,3),(1,3,4)]),(16,[(3,3,4),(1,5,0)]),(16,[(3,3,4),(3,5,2)]),(16,[(3,3,4),(3,0,3)]),(25,[(0,1,3),(1,2,4)]),(25,[(3,1,3),(1,2,4)]),(16,[(3,3,4)]),(16,[(3,3,4),(0,2,3)]),(16,[(2,3,4)]),(16,[(2,3,4),(0,2,3)]),(16,[(1,0,3)]),(25,[(0,3,4),(2,1,4)]),(16,[(3,0,3),(1,5,4)]),(16,[(0,2,3),(2,5,0)]),(16,[(3,0,3),(3,5,2)]),(25,[(0,3,4),(3,1,4)]),(16,[(3,0,3),(0,2,3)]),(25,[(3,1,3),(1,5,4)]),(16,[(3,0,2),(3,5,3)]),(25,[(3,1,3),(3,5,4)]),(16,[(0,2,3),(1,5,4)]),(28,[(1,0,3),(1,4,1)]),(16,[(2,2,3),(0,2,3)]),(16,[(0,2,3),(0,5,4)]),(28,[(1,0,3),(1,4,2)]),(16,[(0,2,3),(3,5,4)]),(28,[(1,0,3),(2,4,2)]),(25,[(0,3,4),(2,5,1)]),(20,[(1,0,2),(2,4,1)]),(20,[(1,1,3),(2,4,2)]),(20,[(3,2,3),(1,4,0)]),(16,[(1,0,2),(0,2,3)]),(20,[(1,0,3),(3,1,3)]),(25,[(2,3,4),(1,5,1)]),(20,[(3,1,3),(1,4,2)]),(28,[(3,1,3),(1,4,2)]),(20,[(3,1,3),(1,4,0)]),(22,[(2,1,4),(1,1,4)]),(25,[(1,1,2),(1,2,4)]),(30,[(1,0,3),(1,2,3)]),(22,[(3,3,4),(1,1,4)]),(22,[(1,1,4),(1,2,3)]),(30,[(1,0,3),(1,1,2)]),(22,[(1,1,4),(1,1,3)]),(22,[(2,1,3),(1,1,4)]),(25,[(3,1,3),(1,1,2)]),(22,[(1,1,4),(1,5,3)]),(30,[(1,0,3),(1,5,2)]),(22,[(1,1,4),(2,5,3)]),(30,[(1,0,3),(2,5,2)]),(25,[(1,1,2),(0,5,3)]),(25,[(1,1,2),(3,5,3)]),(22,[(3,1,4),(1,5,3)]),(22,[(3,1,4),(1,3,4)]),(22,[(3,1,4),(1,2,3)]),(22,[(2,1,4),(1,5,2)]),(30,[(2,0,3),(1,5,1)]),(25,[(2,1,2),(3,5,3)]),(22,[(2,1,4),(3,5,0)]),(22,[(2,1,4),(1,3,4)]),(20,[(2,1,2)]),(28,[(2,1,2)]),(22,[(2,1,4),(1,2,3)]),(25,[(3,2,3),(1,2,4)]),(22,[(1,3,4),(1,2,3)]),(30,[(1,2,3),(1,1,2)]),(22,[(1,3,4),(2,5,1)]),(30,[(1,2,3),(2,5,0)]),(25,[(1,2,4),(2,5,1)]),(25,[(1,2,4),(0,5,3)]),(22,[(3,3,4),(1,5,1)]),(22,[(3,3,4),(3,5,1)]),(25,[(3,2,3)]),(25,[(3,2,3),(0,5,1)]),(25,[(3,2,3),(1,5,1)]),(25,[(3,2,3),(2,5,1)]),(20,[(3,2,3)]),(28,[(1,1,3)]),(20,[(1,1,3)]),(28,[(2,1,3)]),(22,[(1,2,3),(0,5,4)]),(22,[(1,2,3),(1,5,4)]),(25,[(1,2,4)]),(22,[(1,2,3),(3,5,4)]),(22,[(1,2,3),(2,5,4)]),(22,[(2,1,3),(1,2,3)]),(30,[(2,0,2),(1,1,2)]),(22,[(1,2,3),(1,5,1)]),(25,[(2,1,4)]),(25,[(1,1,4)]),(16,[(3,0,3)]),(30,[(1,1,2),(2,5,0)]),(22,[(1,2,3),(2,5,1)]),(25,[(1,3,4)]),(20,[(1,0,2)]),(16,[(2,2,3),(1,5,0)]),(25,[(0,1,3)]),(20,[(1,0,1)]),(28,[(2,0,3)]),(20,[(2,0,3)]),(16,[(1,0,2)]),(22,[(2,1,3),(1,5,4)]),(30,[(2,0,2),(1,5,3)]),(25,[(0,1,3),(1,5,2)]),(25,[(3,1,3),(1,5,2)]),(25,[(3,1,3),(2,5,2)]),(25,[(3,1,3),(2,5,4)]),(20,[(3,1,3)]),(28,[(3,2,3)]),(28,[(3,1,3)]),(25,[(2,1,2)]),(22,[(0,1,4)]),(25,[(1,1,2)]),(22,[(1,1,4)]),(30,[(1,0,3)]),(22,[(3,1,4)]),(22,[(2,1,4)]),(30,[(2,0,3)]),(22,[(1,3,4)]),(30,[(1,2,3)]),(22,[(3,3,4)]),(22,[(1,2,3)]),(30,[(1,1,2)]),(22,[(1,1,3)]),(30,[(1,0,2)]),(22,[(2,1,3)]),(30,[(2,0,2)]),(25,[(2,3,4)])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[4,6,17,18,20,21,22,24,26,36,37,39,44,45,46,47,49,50,52,53,54,56,58],[1,2,3,5,7,8,10,12,13,14,16,19,23,25,28,29,32,33,34,35,40,41,43,48,51,55,57,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [16,64,131072,262144,1048576,2097152,4194304,16777216,67108864,68719476736,137438953472,549755813888,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,1125899906842624,4503599627370496,9007199254740992,18014398509481984,72057594037927936,288230376151711744]
def s35_QM : List Nat := [2,4,8,32,128,256,1024,4096,8192,16384,65536,524288,8388608,33554432,268435456,536870912,4294967296,8589934592,17179869184,34359738368,1099511627776,2199023255552,8796093022208,281474976710656,2251799813685248,36028797018963968,144115188075855872,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 281 281 4294967295 23 32 4294967296 (ofL [4294967297,68719476752,1099511628032,17592186048512,281474976776192,4503599628419072,72057594054705152,268435456,4294967297,68719476752,1099511628032,17592186048512]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[12,19,51,4,57,49,2,50,15,1,34,47,92,37,3,0],[36,29,52,83,5,55,38,118,93,96,18,6,97,119,56,72],[58,26,90,25,130,71,14,99,35,16,44,91,23,74,95,62],[138,17,137,30,66,39,41,134,42,109,143,133,105,115,89,114],[288,24,116,231,281,260,286,287,290,291,306,324,103,106,131,285],[289,59,61,13,295,326,349,60,293,310,320,331,340,343,380,76],[284,300,301,304,305,307,308,330,381,400,100,213,265,282,292,294],[311,312,313,317,325,327,328,329,332,27,339,350,355,365,374,387],[73,283,296,303,314,315,318,319,322,334,341,346,356,359,370,371],[385,46,395,402,407,77,225,299,302,309,316,323,333,347,348,361],[362,363,364,366,377,401,417,435,473,499,504,203,251,263,10,11],[298,321,338,342,344,360,373,375,376,388,45,390,392,393,398,404],[405,408,415,416,422,425,436,64,464,465,466,472,475,482,484,485],[503,79,549,124,132,135,249,297,21,335,337,345,353,354,358,367],[368,369,372,382,384,386,399,406,410,414,419,429,439,450,462,468],[470,476,477,479,480,495,509,513,525,537,565,102,111,129,201,219],[229,336,351,352,357,378,379,383,391,396,411]]
def s35_d_3 : List (List Nat) := [[w140,w9,w22,w8],[w9,w250,w7,w8],[w251,w9,w7,w8],[w9,w7,w8,w252],[w104,w0,w38,w6],[w0,w253,w11,w8],[w121,w11,w7,w8],[w0,w11,w38,w8],[w0,w11,w254,w8],[w28,w26,w0,w38],[w121,w9,w22,w8],[w375,w0,w7,w8],[w251,w30,w0,w7]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_3 : LevelN true s35_T 3 s35_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 5 [48851275]) s35_cfg (LevelN_nil true s35_T 2) rfl rfl (by decide +kernel)
def s35_x_3 := toC16 s35_d_3
theorem s35_n_3 : 13 = s35_d_3.length := rfl
def s35_d_4_0 : List (List Nat) := [[w36,w9,w38,w6,w1],[w0,w11,w7,w159,w4],[w0,w11,w7,w6,w53],[w0,w9,w7,w8,w53],[w14,w0,w11,w7,w8],[w140,w9,w22,w6,w1],[w140,w9,w7,w8,w1],[w11,w9,w7,w6,w53],[w9,w22,w7,w6,w53],[w9,w250,w7,w6,w1],[w9,w7,w8,w6,w53],[w9,w7,w8,w53],[w14,w11,w9,w7,w8],[w9,w7,w6,w252,w1],[w14,w9,w22,w7,w8],[w9,w7,w6,w255,w1],[w9,w7,w8,w255,w1],[w0,w11,w7,w6,w256],[w0,w257,w7,w6,w1],[w0,w9,w376,w6,w1],[w94,w0,w11,w7,w8],[w104,w0,w7,w8,w4],[w23,w104,w0,w7,w6],[w47,w7,w21,w1,w4],[w0,w47,w38,w6,w1],[w0,w160,w7,w8,w4],[w258,w0,w7,w6,w1],[w48,w0,w38,w6,w1],[w0,w11,w74,w7,w8],[w141,w0,w11,w7,w8],[w11,w37,w7,w8,w4],[w0,w11,w7,w8,w259],[w0,w253,w11,w6,w1],[w260,w0,w11,w7,w8],[w0,w11,w142,w7,w8],[w121,w11,w7,w6,w1],[w88,w0,w11,w7,w8],[w0,w11,w7,w8,w95],[w23,w0,w11,w7,w8],[w11,w7,w8,w21,w4],[w62,w11,w7,w8,w4],[w0,w11,w7,w8,w161],[w122,w0,w11,w7,w8],[w0,w11,w7,w8,w4],[w377,w0,w7,w6,w1],[w0,w378,w7,w6,w1],[w0,w11,w38,w6,w1],[w23,w28,w26,w0,w7],[w26,w0,w38,w6,w1],[w121,w9,w22,w6,w1],[w88,w0,w9,w22,w8],[w0,w261,w7,w8,w4],[w121,w9,w7,w8,w1],[w105,w7,w21,w1,w4],[w379,w9,w7,w8,w1],[w0,w380,w7,w8,w1],[w0,w381,w7,w8,w1],[w0,w9,w254,w8,w1],[w162,w9,w7,w8,w1],[w0,w163,w7,w8,w1],[w262,w0,w9,w7,w1],[w0,w106,w7,w8,w1],[w0,w9,w38,w8,w1],[w28,w0,w106,w7,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_0 : LevelN true s35_T 4 s35_d_4_0 := levelStep_fast (nl := 13) (nx := s35_x_3) (decHints s35_P 76 [1102133910284179771,7274635283484189689,10716613637280077387,13359536435769909139,13906006863969759475,4295116782595145951,5421506679400255737,63016301592841721,17963698911895139511,669717969526016849]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4_1 : List (List Nat) := [[w28,w0,w9,w38,w1],[w16,w5,w11,w7,w53],[w16,w2,w11,w6,w53],[w16,w2,w9,w8,w53],[w16,w2,w14,w11,w8],[w16,w2,w0,w8,w53],[w123,w37,w7,w6,w1],[w0,w37,w38,w6,w1],[w257,w37,w7,w6,w1],[w37,w38,w6,w1],[w0,w164,w7,w8,w4],[w39,w193,w0,w8,w4],[w0,w263,w7,w6,w1],[w30,w0,w38,w6,w1],[w0,w264,w7,w6,w1],[w0,w65,w38,w6,w1],[w51,w123,w0,w7,w6],[w51,w0,w38,w6],[w42,w0,w7,w8,w53],[w42,w0,w38,w8,w1],[w2,w382,w0,w6,w1],[w88,w30,w0,w22,w8],[w0,w263,w7,w8,w1],[w30,w0,w7,w8,w53],[w383,w0,w7,w8,w1],[w384,w0,w7,w8,w1],[w262,w30,w0,w7,w1],[w30,w0,w38,w8,w1],[w0,w55,w8,w44,w4],[w39,w55,w8,w21,w4],[w23,w51,w45,w0,w3],[w143,w51,w2,w0,w3],[w51,w0,w55,w8,w4],[w2,w385,w21,w1,w4],[w55,w6,w124,w1,w4],[w55,w6,w44,w124,w4],[w194,w55,w6,w44,w4],[w56,w55,w21,w1,w4],[w28,w55,w8,w21,w4],[w55,w107,w8,w1,w4],[w0,w265,w46,w1,w4],[w2,w265,w21,w1,w4],[w108,w55,w21,w1,w4],[w109,w55,w8,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_4_1 : LevelN true s35_T 4 s35_d_4_1 := levelStep_fast (nl := 13) (nx := s35_x_3) (decHints s35_P 21 [16111910102307411129,13020890909018855680,4031988106109339636,9]) s35_cfg s35_l_3 s35_n_3 rfl (by decide +kernel)
def s35_d_4 : List (List Nat) := (s35_d_4_0 ++ s35_d_4_1)
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := (LevelN_append s35_l_4_0 s35_l_4_1)
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_4 : 108 = s35_d_4.length := by decide +kernel
def s35_d_5_0 : List (List Nat) := [[w2,w0,w11,w7,w8,w4],[w2,w0,w106,w7,w6,w1],[w2,w0,w9,w38,w6,w1],[w50,w9,w7,w8,w1,w4],[w36,w14,w9,w7,w6,w1],[w36,w195,w9,w7,w6,w1],[w36,w9,w7,w8,w1,w4],[w23,w36,w9,w7,w6,w1],[w83,w0,w9,w6,w1,w4],[w18,w14,w9,w7,w6,w1],[w18,w0,w47,w7,w1,w4],[w0,w11,w7,w6,w41,w4],[w0,w9,w196,w6,w1,w4],[w0,w9,w7,w159,w1,w4],[w11,w9,w7,w6,w41,w4],[w9,w22,w7,w6,w41,w4],[w9,w196,w7,w6,w1,w4],[w386,w9,w7,w6,w1,w4],[w9,w387,w7,w6,w1,w4],[w13,w14,w9,w7,w6,w1],[w13,w0,w11,w7,w6,w4],[w140,w0,w9,w7,w6,w1],[w0,w9,w7,w6,w1,w53],[w14,w0,w47,w7,w6,w1],[w48,w14,w0,w7,w6,w1],[w14,w0,w11,w7,w6,w1],[w26,w14,w0,w7,w6,w1],[w14,w0,w9,w7,w8,w1],[w28,w14,w0,w9,w7,w1],[w140,w9,w7,w6,w1],[w9,w7,w6,w1,w53],[w14,w47,w9,w7,w6,w1],[w14,w11,w9,w7,w6,w1],[w14,w9,w22,w7,w6,w1],[w14,w9,w7,w8,w6,w1],[w14,w9,w7,w8,w1],[w28,w14,w9,w7,w1],[w0,w266,w9,w7,w6,w1],[w0,w266,w7,w6,w1],[w0,w9,w7,w6,w1,w256],[w94,w0,w11,w7,w6,w1],[w94,w26,w0,w7,w6,w1],[w94,w0,w9,w7,w8,w1],[w0,w47,w74,w7,w6,w1],[w0,w105,w7,w6,w1,w4],[w104,w0,w7,w6,w1,w4],[w0,w47,w7,w8,w1,w4],[w23,w0,w47,w7,w6,w1],[w0,w160,w7,w6,w1,w4],[w48,w0,w7,w8,w1,w4],[w23,w48,w0,w7,w6,w1],[w0,w11,w74,w7,w6,w1],[w141,w0,w11,w7,w6,w1],[w0,w11,w9,w7,w8,w4],[w11,w37,w7,w6,w1,w4],[w267,w0,w7,w6,w1,w4],[w0,w11,w7,w6,w1,w259],[w260,w0,w11,w7,w6,w1],[w0,w11,w142,w7,w6,w1],[w88,w0,w11,w7,w6,w1],[w0,w11,w7,w8,w6,w4],[w0,w11,w7,w8,w1,w4],[w0,w11,w7,w8,w4],[w192,w0,w11,w7,w6,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_0 : LevelN true s35_T 5 s35_d_5_0 := levelStep_fast (nl := 108) (nx := s35_x_4) (decHints s35_P 209 [17560859530520410544,17455834164949433232,9923286091023924097,13055766336866105784,2252355322154228579,11052994128856390072,7894463477215114764,1097028659784126267,5463135406747575477,4268038380206734863,17560731018087953334,16209501036215607216,17358206258115819110,10517238973230435123,13021829252427081291,9677105280297712020,6874234408501508923,13022638496379852796,17883658869068476308,18379083493326532565,904765457070501794,928302684771057183,17561574970428309307,17586801802003935380,5427959395180130435,11489514015101493145,18036798817988316669,133261250435]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_1 : List (List Nat) := [[w28,w0,w11,w7,w1,w4],[w0,w11,w7,w6,w1,w95],[w23,w0,w11,w7,w6,w1],[w0,w9,w7,w268,w1,w4],[w165,w0,w9,w7,w8,w4],[w0,w197,w7,w6,w1,w4],[w26,w0,w7,w8,w1,w4],[w28,w26,w0,w7,w1,w4],[w26,w0,w7,w6,w1,w95],[w23,w26,w0,w7,w6,w1],[w0,w9,w7,w6,w1,w269],[w0,w74,w9,w7,w8,w1],[w28,w0,w74,w9,w7,w1],[w0,w9,w7,w6,w1,w388],[w141,w0,w9,w7,w8,w1],[w9,w7,w6,w67,w1,w4],[w88,w0,w9,w22,w6,w1],[w0,w9,w22,w7,w8,w4],[w0,w261,w7,w6,w1,w4],[w0,w9,w7,w389,w1,w4],[w198,w0,w9,w7,w8,w4],[w0,w9,w142,w7,w8,w1],[w121,w9,w7,w6,w1],[w0,w9,w7,w6,w1,w390],[w88,w0,w9,w7,w8,w1],[w9,w7,w6,w21,w1,w4],[w9,w7,w8,w21,w1,w4],[w62,w9,w7,w8,w1,w4],[w0,w105,w7,w8,w1,w4],[w199,w0,w7,w8,w1,w4],[w0,w9,w7,w8,w1,w161],[w122,w0,w9,w7,w8,w1],[w0,w9,w7,w8,w1,w95],[w23,w0,w9,w7,w8,w1],[w0,w391,w7,w6,w1,w4],[w23,w28,w0,w9,w7,w1],[w162,w9,w7,w6,w1],[w0,w163,w9,w7,w6,w1],[w0,w163,w7,w6,w1],[w0,w106,w9,w7,w6,w1],[w0,w106,w7,w6,w1],[w0,w9,w38,w7,w6,w1],[w0,w9,w38,w6,w1],[w36,w5,w9,w3,w38,w1],[w5,w14,w9,w125,w7,w1],[w5,w0,w11,w125,w7,w4],[w16,w5,w9,w7,w1,w53],[w16,w5,w14,w11,w7,w1],[w16,w5,w0,w106,w7,w1],[w16,w5,w0,w9,w38,w1],[w5,w0,w105,w7,w1,w4],[w5,w0,w11,w7,w8,w4],[w5,w0,w197,w7,w1,w4],[w5,w14,w166,w9,w7,w1],[w2,w14,w167,w9,w6,w1],[w45,w14,w9,w3,w6,w1],[w45,w0,w47,w3,w1,w4],[w16,w13,w2,w14,w6,w1],[w16,w2,w9,w6,w1,w53],[w16,w2,w14,w11,w6,w1],[w16,w26,w2,w14,w6,w1],[w16,w2,w14,w9,w8,w1],[w16,w2,w0,w11,w8,w4],[w16,w392,w0,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_1 : LevelN true s35_T 5 s35_d_5_1 := levelStep_fast (nl := 108) (nx := s35_x_4) (decHints s35_P 225 [18023323216357621791,10714098237189340067,4585220478252941817,10715923248305652729,17963566505102241375,2273346046397911009,11498235410123918840,10717792279838317053,868250218797514047,12969235771153986483,3390198972469868143,17397274499423336156,10642431400461484003,468256390291328591,5737198832649109071,502564773201407229,13785257854986305355,13785453559777560564,13892267383406434292,14298716831195295104,13119829863437742568,11184772357995377459,13335028202502468507,9562131484340629737,4590004953106987443,17946627958293644282,6944481416236293893,3961198305680229299,8041654264458644985,2985931251]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_2 : List (List Nat) := [[w16,w2,w0,w393,w1,w4],[w16,w2,w0,w268,w1,w4],[w165,w16,w2,w0,w8,w4],[w16,w2,w0,w6,w1,w269],[w16,w2,w0,w74,w8,w1],[w16,w2,w162,w9,w6,w1],[w16,w2,w0,w163,w6,w1],[w16,w2,w0,w106,w6,w1],[w16,w2,w0,w159,w1,w4],[w16,w2,w0,w6,w1,w53],[w16,w2,w14,w0,w8,w1],[w122,w16,w2,w0,w8,w1],[w23,w16,w2,w0,w8,w1],[w104,w2,w0,w3,w8,w4],[w23,w104,w2,w0,w3,w6],[w2,w47,w3,w21,w1,w4],[w2,w0,w160,w3,w8,w4],[w258,w2,w0,w3,w6,w1],[w2,w0,w394,w11,w8,w4],[w0,w11,w3,w7,w8,w4],[w33,w0,w11,w3,w8,w4],[w152,w2,w0,w11,w8,w4],[w2,w11,w3,w8,w21,w4],[w62,w2,w11,w3,w8,w4],[w2,w0,w395,w126,w6,w1],[w2,w105,w3,w21,w1,w4],[w13,w0,w89,w7,w6,w4],[w0,w270,w7,w8,w1,w4],[w396,w0,w7,w6,w1],[w35,w0,w38,w6,w1],[w2,w110,w0,w7,w1,w4],[w2,w75,w0,w7,w8,w4],[w2,w110,w3,w21,w1,w4],[w127,w2,w110,w0,w3,w4],[w2,w75,w3,w8,w21,w4],[w397,w2,w76,w0,w1,w4],[w127,w2,w0,w7,w1,w4],[w2,w0,w7,w144,w1,w4],[w39,w0,w3,w8,w144,w4],[w29,w39,w3,w8,w21,w4],[w127,w2,w0,w3,w8,w4],[w2,w76,w3,w21,w1,w4],[w32,w37,w7,w6,w1,w4],[w13,w37,w7,w6,w1,w4],[w14,w0,w37,w7,w6,w1],[w14,w37,w7,w6,w1],[w0,w271,w37,w7,w6,w1],[w0,w37,w7,w8,w1,w4],[w23,w0,w37,w7,w6,w1],[w272,w37,w6,w1,w4],[w26,w37,w7,w6,w1,w4],[w271,w37,w7,w6,w1],[w37,w7,w8,w1,w4],[w23,w37,w7,w6,w1],[w39,w96,w0,w7,w8,w4],[w39,w0,w7,w8,w21,w4],[w62,w39,w0,w7,w8,w4],[w49,w39,w0,w7,w8,w4],[w0,w273,w7,w6,w1,w4],[w0,w111,w22,w7,w6,w4],[w0,w109,w7,w6,w1,w4],[w30,w14,w0,w7,w6,w1],[w23,w30,w0,w7,w6,w1],[w0,w274,w7,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_2 : LevelN true s35_T 5 s35_d_5_2 := levelStep_fast (nl := 108) (nx := s35_x_4) (decHints s35_P 155 [355871692460442475,3454533797171519339,5721822360239087514,9490855949307719694,3696113099405266491,265928677023304523,4254841276476439308,10431381597729803149,14932634678258780937,1215848795306182135,12738723537742782367,13372230424511693747,7196862931835750756,1025442974167852619,5447398479543071871,13135597932036232438,11310824872757627236,408310]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_3 : List (List Nat) := [[w20,w50,w0,w22,w6,w4],[w20,w83,w0,w6,w1,w4],[w20,w0,w43,w7,w6,w4],[w14,w0,w65,w7,w6,w1],[w14,w65,w7,w6,w1],[w0,w275,w7,w6,w1,w4],[w276,w0,w7,w6,w1,w4],[w0,w277,w65,w7,w6,w1],[w0,w65,w7,w8,w1,w4],[w23,w0,w65,w7,w6,w1],[w51,w32,w0,w7,w6,w4],[w51,w0,w7,w8,w4],[w23,w51,w0,w7,w6],[w0,w278,w7,w6,w1,w4],[w31,w123,w0,w7,w6,w1],[w31,w0,w38,w6,w1],[w42,w0,w196,w6,w1,w4],[w42,w0,w7,w159,w1,w4],[w42,w0,w7,w398,w1,w4],[w42,w0,w7,w6,w1,w53],[w42,w14,w0,w7,w8,w1],[w122,w42,w0,w7,w8,w1],[w23,w42,w0,w7,w8,w1],[w42,w123,w0,w7,w6,w1],[w42,w0,w38,w6,w1],[w2,w50,w6,w67,w1,w4],[w2,w50,w0,w22,w8,w4],[w399,w2,w0,w7,w6,w1],[w36,w2,w0,w38,w6,w1],[w0,w164,w7,w6,w1,w4],[w0,w168,w7,w8,w1,w4],[w128,w2,w0,w7,w8,w4],[w48,w83,w0,w6,w1,w4],[w48,w0,w84,w7,w6,w1],[w2,w83,w0,w84,w6,w1],[w2,w400,w83,w0,w6,w1],[w2,w83,w14,w0,w6,w1],[w2,w83,w0,w8,w1,w4],[w23,w2,w83,w0,w6,w1],[w2,w193,w0,w6,w1,w4],[w2,w0,w43,w7,w8,w4],[w143,w2,w0,w7,w6,w1],[w18,w2,w0,w38,w6,w1],[w0,w200,w7,w6,w1,w4],[w0,w59,w7,w8,w1,w4],[w28,w0,w59,w7,w1,w4],[w26,w0,w7,w6,w1,w401],[w26,w0,w201,w7,w6,w1],[w88,w2,w202,w0,w6,w1],[w30,w0,w22,w7,w8,w4],[w122,w30,w0,w7,w6,w1],[w0,w107,w7,w8,w1,w4],[w107,w7,w8,w1,w4],[w0,w109,w7,w8,w1,w4],[w30,w0,w7,w8,w1,w402],[w30,w403,w0,w7,w8,w1],[w30,w14,w0,w7,w8,w1],[w94,w30,w0,w7,w8,w1],[w30,w0,w404,w7,w1,w4],[w198,w30,w0,w7,w8,w4],[w30,w0,w142,w7,w8,w1],[w88,w30,w0,w7,w8,w1],[w30,w0,w7,w8,w1,w161],[w122,w30,w0,w7,w8,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_3 : LevelN true s35_T 5 s35_d_5_3 := levelStep_fast (nl := 108) (nx := s35_x_4) (decHints s35_P 144 [5435065249022350207,17464743074265975611,6919300664606831015,17357915778641050443,17613407390646234935,13165059790964734887,7381236285609128163,13488078532620805743,1005568507983935929,981609856545798930,5699603544017187691,657133071904100241,13488064496268849743,11172370724854899955,5431561530938952121,17754516065915790518,9723272036521539146,6710454]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_4 : List (List Nat) := [[w30,w0,w7,w8,w1,w95],[w23,w30,w0,w7,w8,w1],[w0,w203,w7,w8,w1,w4],[w112,w0,w7,w8,w1,w4],[w279,w0,w7,w8,w1,w4],[w2,w193,w0,w8,w1,w4],[w5,w0,w200,w7,w1,w4],[w405,w2,w5,w3,w1,w4],[w2,w406,w0,w3,w22,w4],[w2,w24,w0,w8,w44,w4],[w407,w0,w3,w8,w46,w4],[w39,w24,w0,w8,w46,w4],[w2,w0,w164,w3,w8,w4],[w39,w0,w203,w3,w8,w4],[w112,w39,w0,w3,w8,w4],[w39,w2,w24,w8,w21,w4],[w2,w204,w0,w3,w8,w4],[w39,w145,w0,w3,w8,w4],[w2,w24,w109,w6,w1,w4],[w169,w45,w0,w3,w1,w4],[w2,w0,w264,w3,w6,w1],[w51,w45,w0,w3,w1,w4],[w51,w2,w0,w43,w3,w4],[w23,w18,w51,w2,w0,w3],[w51,w0,w3,w8,w46,w4],[w51,w2,w24,w0,w8,w4],[w51,w2,w123,w0,w3,w6],[w31,w45,w24,w0,w1,w4],[w31,w45,w0,w84,w3,w1],[w408,w45,w0,w3,w1,w4],[w31,w45,w14,w0,w3,w1],[w23,w31,w45,w0,w3,w1],[w31,w145,w0,w3,w1,w4],[w143,w31,w2,w0,w3,w1],[w409,w0,w3,w46,w1,w4],[w31,w24,w0,w46,w1,w4],[w31,w2,w24,w21,w1,w4],[w410,w2,w0,w3,w6,w1],[w2,w24,w6,w124,w1,w4],[w2,w123,w0,w3,w6,w44],[w112,w0,w3,w6,w44,w4],[w2,w24,w6,w44,w124,w4],[w194,w2,w24,w6,w44,w4],[w2,w0,w3,w6,w44,w411],[w2,w412,w0,w3,w6,w44],[w2,w0,w280,w3,w8,w4],[w2,w0,w413,w3,w6,w1],[w2,w0,w43,w3,w205,w4],[w56,w143,w2,w0,w3,w1],[w56,w112,w0,w3,w1,w4],[w56,w2,w24,w21,w1,w4],[w2,w78,w0,w8,w1,w161],[w2,w78,w162,w6,w1],[w18,w146,w2,w14,w6,w1],[w18,w146,w2,w84,w6,w1],[w23,w18,w146,w2,w6,w1],[w18,w414,w2,w6,w1,w4],[w27,w18,w143,w2,w6,w1],[w128,w2,w3,w8,w21,w4],[w23,w2,w204,w0,w3,w6],[w2,w0,w43,w415,w8,w4],[w152,w2,w0,w43,w8,w4],[w2,w43,w3,w8,w21,w4],[w62,w2,w43,w3,w8,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_4 : LevelN true s35_T 5 s35_d_5_4 := levelStep_fast (nl := 108) (nx := s35_x_4) (decHints s35_P 48 [5721374379621692918,5692919055420198913,14410814879397014531,17928949168650275643,3439899984195482567,10860768707259192051,57]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5_5 : List (List Nat) := [[w2,w0,w201,w126,w6,w1],[w281,w2,w3,w6,w1,w4],[w28,w2,w24,w8,w21,w4],[w2,w24,w107,w8,w1,w4],[w2,w416,w107,w8,w1,w4],[w282,w0,w3,w8,w1,w4],[w282,w0,w3,w46,w1,w4],[w90,w24,w0,w46,w1,w4],[w90,w2,w24,w21,w1,w4],[w90,w145,w0,w3,w1,w4],[w30,w0,w417,w8,w1,w4],[w108,w112,w0,w3,w1,w4],[w108,w2,w24,w21,w1,w4],[w2,w24,w109,w8,w1,w4],[w281,w2,w3,w8,w1,w4],[w2,w0,w43,w418,w8,w4],[w283,w2,w0,w201,w3,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5_5 : LevelN true s35_T 5 s35_d_5_5 := levelStep_fast (nl := 108) (nx := s35_x_4) (decHints s35_P 10 [12634268878062460111,3891547914]) s35_cfg s35_l_4 s35_n_4 rfl (by decide +kernel)
def s35_d_5 : List (List Nat) := ((s35_d_5_0 ++ (s35_d_5_1 ++ s35_d_5_2)) ++ (s35_d_5_3 ++ (s35_d_5_4 ++ s35_d_5_5)))
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := (LevelN_append (LevelN_append s35_l_5_0 (LevelN_append s35_l_5_1 s35_l_5_2)) (LevelN_append s35_l_5_3 (LevelN_append s35_l_5_4 s35_l_5_5)))
def s35_x_5 := toC16 s35_d_5
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_5 : 337 = s35_d_5.length := by decide +kernel
def s35_d_6_0 : List (List Nat) := [[w20,w0,w147,w6,w1,w4],[w2,w0,w147,w8,w1,w4],[w2,w0,w3,w8,w419,w1,w4],[w420,w2,w0,w3,w8,w1,w4],[w2,w113,w14,w9,w3,w1],[w2,w50,w9,w6,w1,w4],[w2,w14,w0,w9,w7,w6,w1],[w2,w14,w9,w7,w6,w1],[w2,w0,w11,w7,w6,w1,w4],[w2,w0,w9,w7,w8,w1,w4],[w23,w2,w0,w9,w7,w6,w1],[w23,w36,w2,w5,w9,w3,w1],[w50,w9,w7,w6,w1,w4],[w36,w0,w9,w7,w6,w1,w4],[w36,w9,w7,w6,w1,w4],[w18,w0,w9,w7,w6,w1,w4],[w0,w9,w7,w6,w1,w41,w4],[w9,w7,w6,w1,w41,w4],[w134,w9,w7,w6,w1,w4],[w13,w0,w9,w7,w6,w1,w4],[w14,w0,w9,w7,w6,w1],[w14,w9,w7,w6,w1],[w94,w0,w9,w7,w6,w1],[w0,w47,w9,w7,w6,w1,w4],[w0,w47,w7,w6,w1,w4],[w48,w0,w7,w6,w1,w4],[w0,w11,w9,w7,w6,w1,w4],[w0,w11,w7,w6,w1,w4],[w165,w0,w9,w7,w6,w1,w4],[w26,w0,w7,w6,w1,w4],[w0,w74,w9,w7,w6,w1],[w141,w0,w9,w7,w6,w1],[w0,w9,w22,w7,w6,w1,w4],[w198,w0,w9,w7,w6,w1,w4],[w0,w9,w142,w7,w6,w1],[w88,w0,w9,w7,w6,w1],[w0,w9,w7,w8,w6,w1,w4],[w0,w9,w7,w8,w1,w4],[w192,w0,w9,w7,w6,w1,w4],[w28,w0,w9,w7,w1,w4],[w0,w9,w7,w6,w1,w95],[w23,w0,w9,w7,w6,w1],[w36,w5,w14,w9,w3,w7,w1],[w36,w5,w195,w9,w3,w7,w1],[w23,w36,w5,w9,w3,w7,w1],[w13,w5,w0,w11,w3,w7,w4],[w5,w0,w9,w125,w7,w1,w4],[w16,w5,w9,w7,w1,w41,w4],[w134,w16,w5,w9,w7,w1,w4],[w16,w5,w14,w0,w9,w7,w1],[w16,w5,w14,w9,w7,w1],[w16,w5,w0,w11,w7,w1,w4],[w23,w16,w5,w0,w9,w7,w1],[w5,w0,w11,w7,w6,w1,w4],[w284,w5,w0,w11,w7,w1,w4],[w26,w5,w0,w7,w6,w1,w4],[w5,w0,w166,w9,w7,w1,w4],[w5,w9,w3,w7,w67,w1,w4],[w33,w13,w5,w0,w11,w3,w4],[w33,w26,w5,w0,w11,w3,w4],[w285,w5,w0,w9,w3,w1,w4],[w26,w285,w5,w0,w3,w1,w4],[w20,w2,w0,w11,w3,w6,w4],[w2,w0,w167,w9,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_0 : LevelN true s35_T 6 s35_d_6_0 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 859 [12683907903827024203,7255462504276735492,4277117844472947168,14102515774387663798,10102471178568577712,11183296059486211081,13131198781452379059,13318182877661476019,14417793974842344372,669787338185636630,17455841360106273039,576666615348935524,13582913345479739467,614242277090733824,4272591169516917791,7812626938697813869,2238312170801336064,2255041040615536741,305977729383350072,1246108296442493288,13591665166178536267,1030066603481493988,14265248543354383419,12912867881351690376,10071373385326953652,8283072958718202187,3725524198091621094,10164455601643994824,3430399010914105419,16571891630950290168,16284668526898427494,4275029524141553211,7378013534215228396,62851707246739679,15327079181795944152,9692861626882958582,8007238974449186540,11184832571685145612,503646041269711771,6926373534086161398,17324222314067324945,12967563443263119251,14120685254614977024,17729597639056619206,14536923004880781570,12820043779892302838,1113221114852514068,14957574906040903679,3455377468150175430,790802997754983665,7509454123631571039,11118063332815883083,14324779161236581037,16631036560257890710,4288182325588491505,7515219391792002796,11185175330171108486,11308925060321296415,892750143473616486,13315956760536400652,2735586507887427519,15973662388641114102,8035750318743455340,5723112730358411030,12682193420005638146,17296550026263906436,7377044591172021491,10088174967713057528,12725936200825827328,12611326904148094985,17782814535640637190,3427239896064733091,17632920404483641237,11513816415775706034,17906282377114025929,8009072904769314594,18194261479034660085,17869104012188020695,10511674161394874699,7387019281331171328,14955593097002419807,4306298915230449769,13314449398755511149,12617661598565874105,7379551951898070888,17991632587558763368,13143900990186489941,13381184831027164083,3094657952552819513,9168116028984720079,40347807393992958,12734075745087778028,16135392018797819600,17936971849688599568,17012611513572187928,18361023886580904591,12102174255448301576,13471171141711918607,35898]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_1 : List (List Nat) := [[w27,w2,w14,w9,w6,w1],[w45,w0,w9,w3,w6,w1,w4],[w18,w2,w14,w9,w3,w6,w1],[w18,w2,w0,w47,w3,w1,w4],[w16,w13,w2,w0,w6,w1,w4],[w13,w2,w0,w11,w3,w6,w4],[w16,w2,w9,w6,w1,w41,w4],[w134,w16,w2,w9,w6,w1,w4],[w16,w2,w14,w0,w9,w6,w1],[w16,w2,w14,w9,w6,w1],[w94,w16,w2,w0,w9,w6,w1],[w16,w2,w0,w11,w6,w1,w4],[w16,w2,w0,w6,w1,w421,w4],[w165,w16,w2,w0,w6,w1,w4],[w16,w26,w2,w0,w6,w1,w4],[w16,w2,w0,w74,w9,w6,w1],[w16,w2,w0,w74,w6,w1],[w141,w16,w2,w0,w9,w6,w1],[w16,w2,w0,w9,w8,w1,w4],[w16,w2,w0,w9,w6,w1,w95],[w23,w16,w2,w0,w9,w6,w1],[w16,w2,w0,w6,w1,w41,w4],[w16,w2,w14,w0,w6,w1],[w16,w2,w0,w8,w1,w4],[w23,w16,w2,w0,w6,w1],[w2,w14,w47,w9,w3,w6,w1],[w48,w2,w0,w47,w3,w1,w4],[w2,w0,w47,w74,w3,w6,w1],[w2,w14,w0,w47,w3,w6,w1],[w2,w0,w105,w3,w6,w1,w4],[w104,w2,w0,w3,w6,w1,w4],[w2,w0,w47,w3,w8,w1,w4],[w23,w2,w0,w47,w3,w6,w1],[w48,w2,w14,w9,w3,w6,w1],[w48,w2,w0,w74,w3,w6,w1],[w48,w45,w0,w3,w6,w1,w4],[w199,w2,w0,w3,w6,w1,w4],[w2,w0,w160,w3,w6,w1,w4],[w48,w2,w0,w422,w3,w6,w1],[w48,w2,w14,w0,w3,w6,w1],[w48,w2,w0,w3,w8,w1,w4],[w23,w48,w2,w0,w3,w6,w1],[w26,w2,w0,w11,w3,w6,w4],[w2,w0,w11,w9,w3,w8,w4],[w267,w2,w0,w3,w6,w1,w4],[w2,w0,w11,w3,w8,w6,w4],[w2,w0,w11,w3,w8,w4],[w26,w2,w0,w126,w6,w1,w4],[w2,w0,w197,w3,w6,w1,w4],[w2,w9,w3,w6,w21,w1,w4],[w2,w0,w3,w6,w286,w1,w4],[w287,w2,w0,w3,w6,w1,w4],[w2,w9,w3,w8,w21,w1,w4],[w62,w2,w9,w3,w8,w1,w4],[w2,w0,w105,w3,w8,w1,w4],[w2,w0,w3,w8,w286,w1,w4],[w287,w2,w0,w3,w8,w1,w4],[w199,w2,w0,w3,w8,w1,w4],[w19,w423,w0,w9,w3,w1,w4],[w19,w0,w9,w288,w1,w4],[w19,w289,w0,w9,w3,w1,w4],[w2,w5,w14,w167,w9,w3,w1],[w40,w13,w2,w0,w11,w3,w4],[w2,w5,w0,w11,w3,w125,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_1 : LevelN true s35_T 6 s35_d_6_1 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 408 [3689490138424819395,8871696372996583647,17526668220892701425,652475521882352592,14897968244416968811,17072111606925303358,1008463834559054648,5258191016230510419,11075351955764868495,17766609914629409008,17778200255175629085,12923352271704612860,13455271043949575881,10221233783657330358,17969304238185724140,18352057665969053692,12468694444225096568,13381099081941608688,7740437385933600438,12647788268788818399,486299828314179263,9629223130192803504,11183400409256552555,7203144360872618907,141512075623584696,18066674599641197467,2281983924898087315,11664221843880909050,13454991243569643464,1006619861146279413,12031285907080777088,4344917476467582896,12350780831827660715,10329951308342701979,12370167847264934762,13100495875081252763,14943495283835280885,2159773991546713334,14253507850024398794,17708349310352882069,6656871955507183713,17850585540984698554,12728212178645819189,17608859774709705541,14253789324845899713,828393079787453173,12971974097565299167,12177663460505839029,6112744948387607990,2473902627365082325,3631403379172189106,554100515746827643]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_2 : List (List Nat) := [[w40,w26,w2,w0,w11,w3,w4],[w13,w2,w0,w79,w6,w1,w4],[w2,w14,w0,w79,w6,w1],[w2,w0,w79,w8,w1,w4],[w23,w2,w0,w79,w6,w1],[w0,w89,w7,w6,w1,w4],[w13,w5,w0,w89,w3,w7,w4],[w13,w2,w0,w89,w3,w6,w4],[w35,w13,w0,w7,w6,w1,w4],[w35,w14,w0,w7,w6,w1],[w35,w0,w7,w8,w1,w4],[w23,w35,w0,w7,w6,w1],[w2,w0,w3,w8,w424,w1,w4],[w2,w0,w270,w3,w8,w1,w4],[w2,w0,w3,w425,w1,w4],[w2,w0,w3,w426,w1,w4],[w2,w75,w0,w7,w6,w1,w4],[w2,w75,w5,w0,w3,w22,w4],[w20,w2,w75,w0,w3,w6,w4],[w2,w110,w0,w3,w6,w1,w4],[w2,w110,w0,w3,w1,w4],[w2,w75,w0,w3,w8,w6,w4],[w2,w75,w0,w3,w8,w4],[w2,w76,w0,w7,w1,w4],[w29,w2,w14,w7,w6,w1],[w29,w2,w0,w7,w8,w1,w4],[w29,w2,w5,w3,w67,w1,w4],[w29,w37,w3,w6,w1,w4],[w29,w39,w0,w3,w8,w4],[w20,w2,w76,w0,w3,w1,w4],[w127,w2,w0,w3,w6,w1,w4],[w2,w76,w0,w3,w8,w1,w4],[w2,w76,w45,w0,w3,w1,w4],[w48,w2,w76,w0,w3,w1,w4],[w2,w110,w76,w0,w3,w1,w4],[w127,w2,w76,w0,w3,w1,w4],[w127,w2,w0,w3,w1,w4],[w2,w0,w3,w6,w144,w1,w4],[w29,w2,w3,w6,w21,w1,w4],[w2,w0,w3,w8,w144,w1,w4],[w2,w0,w3,w144,w1,w4],[w2,w110,w0,w3,w8,w1,w4],[w29,w2,w3,w8,w21,w1,w4],[w427,w2,w0,w3,w1,w4],[w428,w2,w0,w1,w4],[w2,w429,w0,w3,w1,w4],[w0,w37,w7,w6,w1,w4],[w37,w7,w6,w1,w4],[w5,w272,w37,w3,w1,w4],[w39,w0,w7,w8,w4],[w5,w0,w111,w7,w6,w1,w4],[w0,w111,w7,w6,w1,w4],[w5,w0,w111,w3,w22,w7,w4],[w30,w0,w7,w6,w1,w4],[w169,w0,w7,w6,w1,w4],[w20,w50,w0,w7,w6,w1,w4],[w36,w20,w0,w7,w6,w1,w4],[w20,w77,w0,w7,w6,w1,w4],[w18,w20,w0,w7,w6,w1,w4],[w20,w0,w22,w7,w6,w4],[w20,w5,w50,w0,w3,w22,w4],[w0,w65,w7,w6,w1,w4],[w51,w0,w7,w6,w1,w4],[w31,w32,w0,w7,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_2 : LevelN true s35_T 6 s35_d_6_2 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 713 [4295197155050426491,5452640458674752268,13135698318301142534,2205369835234321332,17631762779537648555,2163053905679109062,8000570449239072843,17357911766359584028,12949603215577988036,12912863262519903156,337973313000697956,13021678264926908560,16408880890418951091,12736430120011515888,5418757495105010563,10583559595298764294,4914437190523422352,102647190991192544,615618732566256633,12338921459554955824,16697546082689872319,4633815062626295696,11046047824006283316,11068636081041983744,18208579988519689791,9826861534783069979,1025560897985965115,4272663957295817656,18352695190419294990,4284252592531262235,1626066706821417233,2157752605577142417,10430863442755086843,3753402196917260137,2158236879267277628,3927142173658758940,12330285766310636528,12330275283534846262,16833851903960157689,12817028124571447459,16941966047571805631,10683454067579983647,12817063539942330377,13483207401773065209,16184127129685901791,16181521287156926865,7735894563060843957,16849163433281870702,16104319288782097904,13969968260669813697,4278637402657780661,7476502793706932489,17337765608015650560,16090037561935834141,13117873885438786497,13105716936935742995,2157228341374771395,4674502728340209836,12875839043382980614,18429256470269984258,16149462716610678744,1030085490099629671,5421522478680029215,9364308213606599441,7808430266040393291,16169540509331639210,5407125308402849011,338298170101484288,11344292907756860598,14322771411283427551,13121788072542803126,14321451969291242484,4030804370298820346,1498976584449654956,8931683418724048385,13802405660351923126,5416130514834620521,17633300082792073407,11478318679851744797,2158525198434021379,64923767796078]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_3 : List (List Nat) := [[w13,w31,w0,w7,w6,w1,w4],[w31,w14,w0,w7,w6,w1],[w31,w0,w7,w8,w1,w4],[w23,w31,w0,w7,w6,w1],[w42,w32,w0,w7,w6,w1,w4],[w42,w0,w7,w6,w1,w41,w4],[w134,w42,w0,w7,w6,w1,w4],[w13,w42,w0,w7,w6,w1,w4],[w42,w14,w0,w7,w6,w1],[w42,w0,w7,w8,w1,w4],[w23,w42,w0,w7,w6,w1],[w206,w2,w0,w7,w6,w1,w4],[w2,w50,w0,w22,w6,w1,w4],[w2,w50,w0,w7,w8,w1,w4],[w129,w2,w0,w7,w6,w1,w4],[w2,w0,w148,w7,w6,w1,w4],[w36,w2,w0,w195,w7,w6,w1],[w36,w2,w14,w0,w7,w6,w1],[w36,w2,w0,w7,w8,w1,w4],[w23,w36,w2,w0,w7,w6,w1],[w0,w168,w7,w6,w1,w4],[w128,w2,w0,w7,w6,w1,w4],[w2,w77,w0,w7,w8,w1,w4],[w48,w18,w0,w7,w6,w1,w4],[w18,w2,w83,w0,w6,w1,w4],[w2,w83,w0,w6,w1,w4],[w49,w2,w0,w7,w6,w1,w4],[w2,w0,w43,w7,w6,w1,w4],[w18,w2,w0,w84,w7,w6,w1],[w18,w2,w14,w0,w7,w6,w1],[w18,w2,w0,w7,w8,w1,w4],[w23,w18,w2,w0,w7,w6,w1],[w0,w59,w7,w6,w1,w4],[w207,w2,w0,w7,w6,w1,w4],[w170,w2,w0,w7,w6,w1,w4],[w171,w13,w0,w7,w6,w1,w4],[w26,w13,w0,w7,w6,w1,w4],[w2,w202,w0,w7,w6,w1,w4],[w2,w290,w0,w7,w6,w1,w4],[w13,w2,w0,w22,w7,w6,w4],[w2,w0,w7,w6,w67,w1,w4],[w2,w0,w22,w7,w8,w4],[w30,w0,w7,w8,w6,w1,w4],[w2,w0,w7,w6,w21,w1,w4],[w90,w0,w7,w8,w1,w4],[w2,w0,w7,w8,w46,w1,w4],[w30,w2,w0,w7,w8,w1,w4],[w30,w0,w7,w8,w1,w4],[w2,w96,w0,w7,w8,w1,w4],[w2,w0,w7,w8,w21,w1,w4],[w62,w2,w0,w7,w8,w1,w4],[w49,w2,w0,w7,w8,w1,w4],[w206,w2,w5,w0,w3,w22,w4],[w2,w5,w50,w3,w67,w1,w4],[w2,w5,w0,w148,w3,w22,w4],[w5,w0,w59,w7,w6,w1,w4],[w13,w2,w5,w3,w22,w67,w4],[w172,w13,w2,w5,w3,w22,w4],[w2,w81,w208,w0,w3,w22,w4],[w2,w5,w208,w3,w67,w1,w4],[w2,w81,w0,w3,w22,w67,w4],[w172,w2,w81,w0,w3,w22,w4],[w172,w129,w2,w5,w3,w1,w4],[w129,w2,w81,w0,w3,w22,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_3 : LevelN true s35_T 6 s35_d_6_3 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 539 [8932537047496559601,14102093928466157115,16275838301334057904,12943146317547257345,17357916083857907812,13322174823631912477,4281580996038541539,7783991786966410166,2157398072935359990,13699369988289589422,7664962048680028767,7375756767989971247,13166941799441675958,6120405289714720243,494865933745319953,11958934937574176350,13429570721401403999,213470895331548662,7739385241361161115,10131968394697293627,3670960823210537181,7255390194682491788,11239746749739951856,1098801015668322668,7636983600222155707,2159956447223091019,7494853244256729951,7524511251801180835,12722787799273173472,17634126202374912447,17770955575030645238,2159108368330960669,5907045835853149119,14924350687455080928,17775970641203937131,13812543214328086301,17996296261466876409,18135747157125170445,4281004852247650107,2157438558427741119,12827059900044277999,2158262363343564281,16116844320022139903,16121905054899160066,13383036440031393026,896018542515940383,11046048921793310921,18130113862739362527,17324357731109318137,12703298979691659074,17294062206271815609,21229009974042669,4825237566079551152,17343412699667737707,5405640413658136885,3318519332567317403,16169242091770807631,5431869281072991075,342206844534386688,1359806909552713518,3311468519658434033,1359894870299434912,17003361144023150598,18166941115653690079,18163825457010274159,12741015356651649496,16069774799369908068,1115759062626860562,17505823750332816886,17294436053895397593,2310960088044676365,157842333516]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_4 : List (List Nat) := [[w2,w0,w3,w8,w44,w4],[w39,w0,w3,w8,w46,w4],[w39,w2,w96,w0,w3,w8,w4],[w39,w2,w0,w3,w8,w21,w4],[w62,w39,w2,w0,w3,w8,w4],[w49,w39,w2,w0,w3,w8,w4],[w20,w2,w430,w0,w3,w1,w4],[w2,w0,w273,w3,w6,w1,w4],[w30,w0,w3,w6,w46,w1,w4],[w2,w0,w109,w3,w6,w1,w4],[w2,w0,w274,w3,w6,w1,w4],[w18,w169,w2,w0,w3,w1,w4],[w431,w2,w0,w3,w6,w1,w4],[w432,w2,w0,w3,w6,w1,w4],[w20,w45,w0,w3,w6,w1,w4],[w20,w2,w0,w43,w3,w6,w4],[w2,w14,w0,w65,w3,w6,w1],[w2,w14,w65,w3,w6,w1],[w2,w0,w275,w3,w6,w1,w4],[w276,w2,w0,w3,w6,w1,w4],[w2,w0,w277,w65,w3,w6,w1],[w2,w0,w65,w3,w8,w1,w4],[w23,w2,w0,w65,w3,w6,w1],[w18,w51,w2,w0,w3,w1,w4],[w51,w2,w32,w0,w3,w6,w4],[w51,w2,w0,w3,w8,w4],[w23,w51,w2,w0,w3,w6],[w18,w31,w45,w0,w3,w1,w4],[w31,w45,w0,w3,w1,w4],[w49,w31,w2,w0,w3,w1,w4],[w31,w2,w0,w43,w3,w1,w4],[w18,w31,w2,w0,w84,w3,w1],[w18,w31,w2,w14,w0,w3,w1],[w23,w18,w31,w2,w0,w3,w1],[w2,w0,w278,w3,w6,w1,w4],[w31,w0,w59,w3,w6,w1,w4],[w170,w31,w2,w0,w3,w1,w4],[w31,w0,w3,w8,w46,w1,w4],[w31,w0,w3,w46,w1,w4],[w31,w2,w0,w3,w21,w1,w4],[w291,w2,w0,w3,w6,w1,w4],[w2,w0,w433,w3,w6,w1,w4],[w149,w2,w0,w434,w3,w6,w1],[w149,w2,w14,w0,w3,w6,w1],[w149,w2,w0,w3,w8,w1,w4],[w23,w149,w2,w0,w3,w6,w1],[w435,w2,w0,w3,w6,w1,w4],[w2,w32,w0,w3,w6,w44,w4],[w13,w2,w0,w3,w6,w44,w4],[w2,w0,w3,w6,w124,w1,w4],[w23,w2,w0,w3,w6,w44],[w2,w436,w0,w3,w6,w44,w4],[w2,w0,w3,w6,w44,w124,w4],[w194,w2,w0,w3,w6,w44,w4],[w291,w2,w0,w3,w6,w44,w4],[w2,w14,w0,w3,w6,w44],[w437,w2,w0,w3,w6,w44],[w2,w14,w0,w130,w3,w6,w1],[w2,w14,w130,w3,w6,w1],[w2,w0,w280,w3,w6,w1,w4],[w438,w2,w0,w3,w6,w1,w4],[w2,w0,w439,w130,w3,w6,w1],[w2,w0,w130,w3,w8,w1,w4],[w23,w2,w0,w130,w3,w6,w1]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_4 : LevelN true s35_T 6 s35_d_6_4 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 410 [4746914679223088096,225988320214572132,7052757728938307056,16070570661619132124,17354885879542017985,471480172942422573,17334968467081226425,4093648415227945517,16103547886994841452,11474234013060560337,3416041762500768,16094645968444240842,1004521240979905570,8932556587325427013,15298973379932720699,4332130648974406584,4295300171723219115,12753150837530008380,11180745876147223397,3314406192446627731,4899991415815008515,86376534938485942,881381054798246623,7255830833462709819,5827409682833309499,17310494477570689013,27916535736976173,4840796483565530608,16111683601995869680,3310234647352252722,7436251345884804082,9452479075097039675,3690385292623999803,3665648641937452528,78332559290747659,2103989257457191776,13381236601029047242,3311753832397749094,4884915120095603683,16077224250089344454,14329394820692356914,4498470252803534333,15881623469678874847,15856543455507656176,234995793273318852,4912853140420055263,14329441049331687388,15883569942618954861,7910127904792376294,16408506486798475020,4281662165715562690,451168839230966587,13166752651594609610,18064983033952202900,462169011245]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_5 : List (List Nat) := [[w18,w2,w0,w3,w205,w1,w4],[w18,w440,w2,w0,w3,w1,w4],[w56,w49,w2,w0,w3,w1,w4],[w56,w2,w0,w43,w3,w1,w4],[w56,w18,w2,w0,w84,w3,w1],[w56,w18,w2,w14,w0,w3,w1],[w23,w56,w18,w2,w0,w3,w1],[w2,w0,w441,w3,w6,w1,w4],[w56,w170,w2,w0,w3,w1,w4],[w56,w2,w0,w3,w21,w1,w4],[w442,w2,w0,w3,w6,w1,w4],[w42,w0,w59,w3,w6,w1,w4],[w42,w0,w3,w8,w46,w1,w4],[w2,w78,w14,w0,w6,w1],[w94,w2,w78,w0,w6,w1],[w2,w78,w0,w8,w1,w4],[w2,w78,w0,w6,w1,w95],[w23,w2,w78,w0,w6,w1],[w18,w146,w2,w0,w6,w1,w4],[w27,w18,w2,w14,w6,w1],[w18,w146,w2,w6,w1,w4],[w27,w49,w18,w2,w6,w1,w4],[w27,w18,w2,w43,w6,w1,w4],[w27,w18,w2,w84,w6,w1],[w23,w27,w18,w2,w6,w1],[w27,w2,w0,w8,w46,w1,w4],[w27,w30,w2,w0,w8,w1,w4],[w2,w0,w164,w3,w6,w1,w4],[w2,w0,w168,w3,w8,w1,w4],[w128,w2,w0,w3,w8,w6,w4],[w128,w2,w0,w3,w8,w4],[w2,w77,w3,w6,w21,w1,w4],[w2,w77,w3,w8,w21,w1,w4],[w13,w2,w0,w3,w6,w292,w4],[w2,w45,w0,w84,w3,w6,w1],[w2,w204,w0,w3,w6,w1,w4],[w2,w45,w14,w0,w3,w6,w1],[w2,w45,w0,w3,w8,w1,w4],[w23,w2,w45,w0,w3,w6,w1],[w48,w2,w0,w84,w3,w6,w1],[w18,w2,w3,w6,w21,w1,w4],[w49,w2,w0,w43,w3,w6,w4],[w2,w145,w0,w3,w6,w1,w4],[w49,w2,w3,w6,w21,w1,w4],[w18,w2,w0,w43,w3,w8,w4],[w2,w0,w443,w3,w6,w1,w4],[w13,w2,w0,w43,w3,w6,w4],[w2,w0,w43,w3,w8,w6,w4],[w2,w0,w43,w3,w8,w4],[w18,w2,w3,w8,w21,w1,w4],[w62,w18,w2,w3,w8,w1,w4],[w2,w0,w200,w3,w6,w1,w4],[w2,w444,w0,w3,w6,w1,w4],[w13,w2,w0,w293,w6,w1,w4],[w2,w294,w0,w3,w6,w1,w4],[w2,w294,w0,w3,w1,w4],[w13,w2,w0,w126,w6,w1,w4],[w2,w0,w445,w3,w6,w1,w4],[w295,w2,w0,w3,w6,w1,w4],[w2,w96,w3,w6,w21,w1,w4],[w28,w2,w96,w0,w3,w8,w4],[w28,w2,w0,w3,w8,w21,w4],[w112,w2,w0,w3,w6,w1,w4],[w157,w2,w0,w6,w21,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_5 : LevelN true s35_T 6 s35_d_6_5 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 341 [3726802217471323633,3312744508520051638,3676066798433918884,12950580032278052547,4121806942982345523,1892312051063598,14136218729247735817,14054674076624894361,10127587965914066424,4268176162392951011,7774389378508143257,3943139876893109747,3460657019949521203,5971610327403903376,4090087841706880496,10606976086987517427,16084819250479231897,8006829951263387730,8790962286387442625,10378827041654332251,5971660345812425028,3831992677667150227,1264730514539903744,4984914290745752730,15247846089914449455,3311756660432240648,890381414998686595,12716926038938983339,5971627530687557111,322987342216499093,8443679300420357104,1100004419300774623,10904023154526582723,4371661806221415135,8905523886124895392,7824210465332324622,3313158156381238298,15027303790702656677,12223945826464590000,2352169183]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6_6 : List (List Nat) := [[w62,w49,w2,w3,w6,w1,w4],[w62,w28,w2,w0,w3,w8,w4],[w28,w49,w2,w0,w3,w8,w4],[w2,w0,w107,w3,w8,w1,w4],[w2,w107,w3,w8,w1,w4],[w446,w2,w3,w8,w1,w4],[w90,w0,w3,w8,w46,w1,w4],[w90,w0,w3,w46,w1,w4],[w90,w2,w0,w3,w21,w1,w4],[w49,w90,w2,w0,w3,w1,w4],[w30,w0,w3,w8,w46,w1,w4],[w295,w2,w0,w3,w8,w1,w4],[w2,w0,w3,w8,w44,w46,w4],[w2,w0,w447,w3,w8,w1,w4],[w108,w30,w0,w3,w8,w1,w4],[w108,w2,w0,w3,w21,w1,w4],[w108,w49,w2,w0,w3,w1,w4],[w2,w0,w109,w3,w8,w1,w4],[w2,w0,w203,w3,w8,w1,w4],[w2,w96,w3,w8,w21,w1,w4],[w112,w2,w0,w3,w8,w1,w4],[w49,w2,w3,w8,w21,w1,w4],[w157,w2,w0,w8,w21,w1,w4],[w2,w279,w0,w3,w8,w1,w4],[w62,w49,w2,w3,w8,w1,w4],[w2,w145,w0,w3,w8,w1,w4],[w49,w2,w0,w43,w3,w8,w4],[w0,w448,w3,w73,w1,w4],[w2,w449,w0,w3,w1,w4],[w13,w283,w2,w0,w3,w1,w4],[w2,w450,w0,w82,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_6_6 : LevelN true s35_T 6 s35_d_6_6 := levelStep_fast (nl := 337) (nx := s35_x_5) (decHints s35_P 185 [10045570986017444575,7255515800986115964,16077302833755828476,7257020839571950930,16145719151486896459,3665900607244749665,338039549749906273,13114501239050481136,3312703387485659028,16166630737178128678,17751882842036540593,5056971749545993517,7362820254106739423,7074586648144883787,5419288267149215647,17609883513764469648,16094624075527844397,6582866074356069184,7124559568028708342,17334968465599114738,8948926814277104941,15636618429146701133,2262005345816478473,5288034546487816695,574208]) s35_cfg s35_l_5 s35_n_5 rfl (by decide +kernel)
def s35_d_6 : List (List Nat) := ((s35_d_6_0 ++ (s35_d_6_1 ++ s35_d_6_2)) ++ ((s35_d_6_3 ++ s35_d_6_4) ++ (s35_d_6_5 ++ s35_d_6_6)))
theorem s35_l_6 : LevelN true s35_T 6 s35_d_6 := (LevelN_append (LevelN_append s35_l_6_0 (LevelN_append s35_l_6_1 s35_l_6_2)) (LevelN_append (LevelN_append s35_l_6_3 s35_l_6_4) (LevelN_append s35_l_6_5 s35_l_6_6)))
def s35_x_6 := toC16 s35_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_6 : 415 = s35_d_6.length := by decide +kernel
def s35_d_7_0 : List (List Nat) := [[w20,w5,w0,w3,w147,w1,w4],[w2,w0,w147,w6,w1,w4],[w296,w2,w0,w3,w6,w1,w4],[w297,w5,w0,w9,w3,w1,w4],[w297,w5,w0,w3,w1,w4],[w20,w68,w0,w3,w6,w1,w4],[w68,w2,w0,w3,w8,w1,w4],[w2,w113,w0,w9,w3,w1,w4],[w2,w0,w9,w7,w6,w1,w4],[w2,w5,w50,w9,w3,w1,w4],[w36,w2,w5,w9,w3,w1,w4],[w2,w5,w0,w11,w3,w7,w1,w4],[w2,w5,w0,w9,w3,w22,w1,w4],[w0,w9,w7,w6,w1,w4],[w19,w0,w9,w3,w7,w1,w4],[w5,w50,w9,w3,w7,w1,w4],[w36,w5,w0,w9,w3,w7,w1,w4],[w36,w5,w9,w3,w7,w1,w4],[w13,w5,w0,w9,w3,w7,w1,w4],[w16,w5,w0,w9,w7,w1,w4],[w5,w0,w11,w9,w3,w7,w1,w4],[w5,w0,w11,w3,w7,w1,w4],[w26,w5,w0,w3,w7,w1,w4],[w52,w5,w0,w9,w7,w1,w4],[w5,w0,w9,w3,w22,w7,w1,w4],[w33,w19,w0,w9,w3,w1,w4],[w33,w13,w5,w0,w9,w3,w1,w4],[w33,w5,w0,w11,w9,w3,w1,w4],[w33,w5,w0,w11,w3,w1,w4],[w33,w26,w5,w0,w9,w3,w1,w4],[w33,w26,w5,w0,w3,w1,w4],[w20,w2,w0,w9,w3,w6,w1,w4],[w20,w2,w5,w0,w11,w3,w4],[w27,w2,w0,w9,w6,w1,w4],[w18,w2,w0,w9,w3,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_0 : LevelN true s35_T 7 s35_d_7_0 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 1062 [1081181357809468082,8577985284358344985,13672278372516567810,17789677136904720672,4288415709987463568,8867895191242064072,891927912136308960,720755735010351163,13454519539420172356,6938658790124494362,8586976364035325560,806903145438412979,9225657311126872243,16250079399635526187,806745972370444981,5419766248651219123,2184491099321636017,7255458847019602160,17293980900041706257,373524230731464739,5430788122130821211,5432667290499173129,5980830973702508881,377005079115541265,6973274489217755984,72340724772845115,1081727445443024577,7282104822406623243,5904747572323040571,13185303425898531659,1108115237562335167,3112846317613950,3459806005728256005,8072545013643085964,9240044052399465083,1008453029716513504,753543607510843174,5488111938684518443,11725168968219171848,17546324568502447794,5692700696373297361,9669164595406479239,17043960092879144751,3423574107313814845,7832597785763823625,4568431200421989983,17872903488737968262,17344761014635159716,7385736289006514372,1539983704008807672,14712347548311426385,6137089855997735533,14755294089103347404,2452210340714377228,13582909818451194808,17873443836374550528,2452341418009495619,2234052543621590331,1062481085716561929,8256213915119521264,2250891821103362283,2163146461845913610,7855120853015722815,17784715953863327980,9273066443819855638,935850089484468157,14757378701435592271,2243580050168511687,18292190099641531594,13991770141582144013,13743335475866562796,13744087463816772270,14756847776581905662,14709333612673807036,17433962802730429388,22518549905535712,3109415321952452616,14754320613246804138,12528113424815649788,1247725248405105629,1248923164794264851,7359485782545117730,18392458645019456178,2391194846160745229,2287022445915451980,14047837892461621793,18396960544101956260,13988513747924321805,18060048798472240932,5489361347024306706,1006669262594001698,10055169007983291621,2011837043216948774,2516141919725335074,165590995774153458,4822430065558302,3678019448517701680,13317066830383059424,4688351909446795199,17330536393264738576,427062]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_1 : List (List Nat) := [[w13,w2,w0,w9,w3,w6,w1,w4],[w16,w2,w0,w9,w6,w1,w4],[w16,w2,w0,w6,w1,w4],[w2,w0,w47,w9,w3,w6,w1,w4],[w2,w0,w47,w3,w6,w1,w4],[w48,w2,w0,w9,w3,w6,w1,w4],[w48,w2,w0,w3,w6,w1,w4],[w2,w0,w11,w9,w3,w6,w1,w4],[w2,w0,w11,w3,w6,w1,w4],[w26,w2,w0,w9,w3,w6,w1,w4],[w26,w2,w0,w3,w6,w1,w4],[w2,w0,w9,w3,w8,w6,w1,w4],[w2,w0,w9,w3,w8,w1,w4],[w28,w2,w0,w9,w3,w1,w4],[w19,w158,w0,w9,w3,w1,w4],[w19,w298,w0,w9,w3,w1,w4],[w19,w2,w0,w103,w9,w3,w1,w4],[w19,w2,w103,w9,w3,w1,w4],[w19,w2,w209,w9,w3,w1,w4],[w19,w2,w0,w9,w451,w3,w1,w4],[w19,w2,w452,w0,w9,w3,w1,w4],[w2,w0,w9,w3,w73,w1,w4],[w2,w5,w0,w11,w3,w10,w1,w4],[w2,w5,w0,w167,w9,w3,w1,w4],[w16,w13,w2,w5,w0,w3,w1,w4],[w13,w2,w5,w0,w11,w3,w4],[w2,w5,w0,w11,w3,w153,w1,w4],[w2,w5,w0,w9,w3,w299,w1,w4],[w2,w5,w0,w3,w299,w1,w4],[w2,w5,w0,w9,w3,w125,w1,w4],[w16,w2,w5,w0,w11,w3,w1,w4],[w16,w26,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w3,w125,w1,w4],[w26,w2,w5,w0,w11,w3,w4],[w2,w5,w0,w11,w3,w453,w1,w4],[w284,w2,w5,w0,w11,w3,w1,w4],[w26,w2,w5,w0,w3,w126,w1,w4],[w2,w5,w82,w9,w3,w1,w4],[w2,w5,w133,w9,w3,w1,w4],[w2,w5,w0,w454,w3,w1,w4],[w2,w5,w0,w166,w9,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_1 : LevelN true s35_T 7 s35_d_7_1 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 1026 [3424565397661244441,849081383268615622,9259400909706953502,3098126553405968128,12654254443832721743,6266394322690582003,166482486127782763,553943282615323214,12640392460119837438,3344870526756710068,6980324625091851951,283019810566155,585713228888017199,13450951224769591024,6572141939586202375,17296834972371156827,9692098267481858263,17313509075924471660,17359037489967462076,13095674987294672397,12379534336816024309,891958046414012587,17990462164413999535,6898817931151180194,11090103221975578049,13672280838448820609,13625010745882324828,46759326214317513,6648708888051070202,18066952695209926571,16559119399105142545,15404221154983627665,11052385190294791674,18062477954360429387,2282019087390295250,15477071721139332038,7057393267787031034,2159545420950335759,14949122059018815656,12722481980105544446,15058235093032528056,10511674207014027135,7057956194137677305,12611889920199327580,17897207054846328773,14462665639267884263,6624062912018625989,4746809797191524369,17296365937162838080,6656572863760425201,13093585759465004902,5842791486531683781,6067163510629811525,7371659018736325444,6112744881718169165,3535700713970879813,2458425052366446065,13029588968750326706,5865047425214143298,5556973940713611028,16577175550138073781,4689466756594487637,5565149771383067857,6148612737855219214,3108080036064073043,5560650375959896635,7347160193296823733,2600038604052157989,16185103424803943638,1004812121985570003,14941636368674082055,13116467791485672689,14924068317930980790,8079863309814259489,17840996125376102328,9705400145164384970,2462320191929907999,11669357362530464283,2427934676036681535,17362236324463979307,2018952416794304368,16979054520920240578,1946034085561831403,13958095624701719264,723508822968222129,13526296562047367982,1095063803658303163,12974660479185591204,10316087721422205110,9707513459291182070,18354537964176290015,5166438703031389989,750765173742306427,12974605318326267402,12817854954223352763,5697896522033577655,2373891518048574964,11723556984984424492,17779032715193271951,2503636421187791680,16163419612865655183,4259316742641643602,9731698253081812027,8612868173066079772,4265507003960721456,10127525405088002875,6087538144624831235,1994727130680066052,13541094489331970480,8133425936028388283,1006274551951592953,8133403130369126567,11]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_2 : List (List Nat) := [[w2,w5,w0,w166,w3,w1,w4],[w2,w0,w79,w6,w1,w4],[w13,w2,w5,w0,w3,w79,w1,w4],[w2,w5,w0,w3,w455,w1,w4],[w5,w0,w89,w3,w7,w1,w4],[w2,w0,w89,w3,w6,w1,w4],[w19,w2,w0,w89,w3,w4],[w13,w2,w5,w0,w89,w3,w4],[w35,w0,w7,w6,w1,w4],[w35,w13,w5,w0,w3,w7,w1,w4],[w35,w13,w2,w0,w3,w6,w1,w4],[w35,w2,w0,w3,w8,w1,w4],[w20,w2,w113,w0,w3,w1,w4],[w2,w0,w3,w456,w1,w4],[w457,w2,w0,w3,w1,w4],[w2,w458,w0,w3,w1,w4],[w459,w2,w0,w3,w1,w4],[w20,w5,w0,w3,w300,w1,w4],[w2,w460,w0,w3,w1,w4],[w2,w5,w0,w3,w461,w4],[w301,w2,w0,w6,w1,w4],[w2,w302,w0,w3,w1,w4],[w2,w75,w5,w0,w3,w7,w1,w4],[w20,w2,w75,w5,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_2 : LevelN true s35_T 7 s35_d_7_2 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 753 [8865252666438977287,16115865146194460676,18022028751266360176,13506541348605110029,1905268550964853948,16185948098325977662,13893551231444994946,17789353841455610720,4254882141644572957,12732432618101772767,5166889915243813619,551590632987150928,3151308140885883678,3164664201065721874,826129786977357600,16253808473477752690,11483111093797039874,4656733442410498824,13453572479199678724,5842494856650293530,394928612590899473,16236568657173734686,6971785783170899492,2571773143065560379,8192651728315155717,8715224099825235835,5485977127609141490,3319203571915624738,17891541142587973295,4278631588173921206,881401573543903713,8718607457593831622,6636249450261033648,9230562604790549935,17293923724364299020,405850700178835741,66815142735317391,10511677439132829878,13021678256331515056,5766070641012000018,1385748642509765393,12682524758560287509,16149424341923539794,16611108874774241334,6793576543233785921,2158033755298628326,9237839677953663114,3834029152693269984,16385614056002872629,3690196542786916434,3831246837673943893,16431915624890250597,3112747117904651314,1020960755700097718,195112747996741664,15842285916986747767,4901575411628256043,136856341995085376,3882192076140635742,3665986415565856894,16157754909073999792,14066395922358984857,4901575412970435384,5901463865029647939,753542317120611934,16107844913314070749,4013300053010688673,12876269820452152091,2462109047100453409,21428449660760652]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_3 : List (List Nat) := [[w2,w75,w0,w3,w6,w1,w4],[w29,w2,w0,w7,w6,w1,w4],[w36,w29,w2,w5,w3,w1,w4],[w29,w2,w5,w0,w3,w22,w1,w4],[w29,w5,w37,w3,w1,w4],[w29,w39,w0,w3,w6,w1,w4],[w29,w20,w2,w0,w3,w6,w1,w4],[w29,w20,w0,w3,w6,w1,w4],[w2,w76,w0,w3,w6,w1,w4],[w2,w76,w0,w3,w1,w4],[w29,w2,w0,w3,w8,w6,w1,w4],[w29,w2,w0,w3,w8,w1,w4],[w28,w29,w2,w0,w3,w1,w4],[w462,w2,w0,w3,w1,w4],[w19,w29,w2,w103,w3,w1,w4],[w29,w2,w0,w3,w73,w1,w4],[w463,w2,w5,w0,w3,w1,w4],[w29,w2,w5,w82,w3,w1,w4],[w5,w0,w37,w3,w7,w1,w4],[w5,w37,w3,w7,w1,w4],[w39,w0,w7,w6,w1,w4],[w20,w2,w0,w7,w6,w1,w4],[w36,w20,w2,w5,w0,w3,w1,w4],[w20,w2,w5,w0,w3,w22,w4],[w5,w0,w111,w3,w7,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_3 : LevelN true s35_T 7 s35_d_7_3 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 1014 [1991118357037171089,12285820445185825611,3716676134931930617,3691468144259153067,11430663105316160331,15098380131831357919,17330661301938696467,13815278457505450781,246589740790847935,13122114871884034051,8072808070363742483,362604896937292327,3302107170929886526,12836322100981178847,195756024025650096,16221415187719858974,3521566499336730867,12875987812808245263,1813664268504183264,1207182084421847313,653555269017647353,77606592794151755,6645258707017604601,13411148728931123245,10057858947052954443,6565844257336810379,1004606979176819035,11281318693645687220,4905792253737898315,11664045589412688033,12338803784694478268,626527016027423491,17337484109370754569,50066262784518941,27127610944295040,8865256415772477496,12817131341266149171,9439601127665114620,218433620258554755,12817016494831198982,13308663859635150654,14480193332940774904,14486120229154623542,17983367950792259999,17984483777615806251,16109534589337991709,11026414836445737649,10325510074599742969,5303520664191323036,41623388212551568,6583016771589570569,5425440702535310953,3844767146419457897,16070449879953659227,4013610756061115841,12890765262112641894,13065898429930755509,8133331993983408946,6585201996066020158,6139907422949759798,5841928158540682549,7078298665785286443,2157397523605665339,7328835296669965676,16092502692955227574,11357505474546750528,548687148464774400,33693731877531760,1953341896789179015,12103474409683898,5787275862215231568,1410331820393440,13563641665343856773,8597672388402884120,14757208339595309536,3143695124031851531,14371194007055237808,2157310106909323276,3316354676355162508,850092689738809823,12817468871931726796,2073591725156073952,279658712212299537,6775951380014236385,868258200469326764,12402344693803652022,5452798173187913440,1233434345888041857,7789461216227735195,1246108482584712897,5412764997405729121,2007337416421690208,1954563248132991083,12803749890263549872,16079192907122344382,1007893580281150401,3110631310213832456,4478673871282946594,2356899856863]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_4 : List (List Nat) := [[w20,w0,w7,w6,w1,w4],[w20,w5,w50,w0,w3,w7,w1,w4],[w36,w20,w5,w0,w3,w7,w1,w4],[w20,w5,w0,w3,w22,w7,w4],[w31,w0,w7,w6,w1,w4],[w42,w0,w7,w6,w1,w4],[w2,w50,w0,w7,w6,w1,w4],[w2,w50,w0,w6,w1,w4],[w36,w2,w0,w7,w6,w1,w4],[w2,w77,w0,w7,w6,w1,w4],[w18,w2,w0,w7,w6,w1,w4],[w2,w32,w0,w7,w6,w1,w4],[w13,w2,w0,w7,w6,w1,w4],[w2,w0,w22,w7,w6,w1,w4],[w2,w0,w7,w8,w6,w1,w4],[w2,w0,w7,w8,w1,w4],[w28,w2,w0,w7,w1,w4],[w36,w19,w2,w0,w3,w1,w4],[w206,w2,w5,w0,w3,w7,w1,w4],[w2,w5,w50,w0,w3,w22,w1,w4],[w129,w2,w5,w0,w3,w7,w1,w4],[w2,w5,w0,w148,w3,w7,w1,w4],[w36,w2,w5,w0,w3,w22,w1,w4],[w129,w2,w5,w0,w3,w1,w4],[w36,w2,w5,w0,w148,w3,w1,w4],[w2,w5,w0,w148,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_4 : LevelN true s35_T 7 s35_d_7_4 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 960 [5467922781890890604,12683191448914364973,7219099439371918836,10369811923059321931,12415100000908734479,13911624420883344459,6966025233256958970,480764417079510063,10282470339154168582,16081049277619187087,14981496979768650560,16942672781447536114,13861268144825237739,11255040964015436281,3320770380829081600,135527031380181264,16085686840575696734,10232707473505045201,17559752702955487647,1878293518748868715,15122942404052381713,2189279243546889214,7340913541501751296,725108720348028718,1155174236241842680,18130255714529359873,484280861143595883,14465565507958644510,11791277505156079368,16155309318524150576,229683787969661330,691552134327017264,1167339139397335305,17298610976603154593,13382694641888624157,17337622293902323638,17293979315243392835,12735649720939818525,134577989887073782,85621236305889281,13754520498082416561,16170317262115291065,1089290640839191537,2242213245320556784,17632927825150287344,6853899120279244573,3734011161009429403,11092372956526936192,17900717182109217248,8930813083165761309,625751790000319660,17273726799255117296,3683527471910329216,2085693893944986568,5425463296414971585,11453181136958120415,3430486170473074287,8026252062025117620,9456093335473551499,3311215838606178379,8354716912083315712,18069814642210377744,333123564641974347,1154248317715275692,11217357244877963265,301577476729069723,9510132022396510124,13776561769211236352,13970212162926931971,12393465837344751770,11457175114727399168,1079572740325465610,6944550947538049964,18423957038031744096,17654918748248746781,577269375156903981,12415017122787097280,2159758144335470688,207060227194019774,5452816037231734267,12720432492154152620,12730632718679780356,3415049994207890118,12415134197682555748,10236434966804172768,14174159269100970156,5387121533160696938,13246512914297590869,13245347869410972081,15409013356628937402,12732432727025612757,17356182688515439097,17445848893741817117,4089413460519338715,17858991197856148391,13259076200924965676,14037576543391054256,13845418765684251425,14390205563520183169,2070400125283836353,18122730897929932491,9042414535519877133,13224459471865781275,9941871307739884414,9015111347664027005,3241379802699047631,35322617346723531]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_5 : List (List Nat) := [[w5,w0,w59,w3,w7,w1,w4],[w207,w2,w5,w0,w3,w7,w1,w4],[w207,w2,w5,w0,w3,w1,w4],[w171,w13,w5,w0,w3,w7,w1,w4],[w26,w13,w5,w0,w3,w7,w1,w4],[w2,w5,w202,w0,w3,w7,w1,w4],[w13,w2,w5,w0,w3,w22,w7,w4],[w13,w2,w5,w0,w3,w22,w4],[w2,w5,w0,w3,w7,w67,w1,w4],[w2,w5,w208,w0,w3,w22,w1,w4],[w2,w5,w0,w3,w22,w67,w1,w4],[w2,w5,w0,w3,w67,w1,w4],[w172,w2,w5,w0,w3,w22,w1,w4],[w129,w2,w5,w0,w3,w22,w1,w4],[w2,w5,w0,w303,w3,w1,w4],[w19,w2,w0,w136,w3,w1,w4],[w2,w5,w0,w304,w136,w3,w1,w4],[w2,w5,w0,w304,w3,w1,w4],[w464,w2,w5,w0,w3,w1,w4],[w2,w0,w465,w3,w1,w4],[w2,w5,w0,w466,w3,w1,w4],[w33,w5,w0,w59,w3,w1,w4],[w33,w26,w13,w5,w0,w3,w1,w4],[w2,w0,w37,w3,w6,w1,w4],[w2,w37,w3,w6,w1,w4],[w2,w305,w0,w3,w1,w4],[w173,w2,w305,w3,w1,w4],[w173,w2,w3,w6,w1,w4],[w2,w0,w306,w6,w1,w4],[w467,w2,w5,w0,w3,w1,w4],[w39,w2,w0,w3,w8,w4],[w20,w2,w302,w0,w3,w1,w4],[w210,w20,w2,w0,w3,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_5 : LevelN true s35_T 7 s35_d_7_5 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 869 [14067145108021580511,12590525800785607884,14757313216233749155,17346092971980474603,12990553593022557981,12804237830753616311,13599688606455728625,3352885772592602044,12875924361847553149,12871842059863847856,2159383386597946034,13583101852120718575,3601122338765996046,17509998650321857515,17570809328626015281,17518892741813276973,207108375899511857,1006289541664907726,2031455419444730856,255636534511062463,14128600520771711199,1146181442528685553,12808726000620544039,5167334531501923201,1016794230111138939,2020438500903601935,2074958465637396912,2019144214368734155,8155442098946228738,5543981663945626335,3240079206381596146,5166889912548917373,12011594745137614848,13482682287192144384,9037523561214626747,423713371457868885,12848775489497276960,15842376762969432497,13995792478148961963,5166890059116792865,8222291377340358589,12834309004186468898,3036195511186797771,2062659772548938658,12518805339291044786,5796098782872346895,4278631590744962304,361701247486788068,3038297732944771845,13194177502025906978,1953201045647794801,2531904986757774258,5485990667350059048,5489675908106281642,16069287543114903058,6660267560574785473,1097577337922009902,3870210853254859430,12953414917128150108,1985856631745134874,436582951247802385,13117873404891782238,881401530985484563,136243776107819206,3725008299641160516,12704742854744214540,5766100742419800259,16002334063838081507,5787214093384752645,3467229907453526960,6971792381104588512,6776949241899114811,1271107475571346491,14174159286274399770,1707211020487541690,881419144663169809,12990553593005453510,13513607729695399943,5764813935338244971,17302795122658450432,17429030742228222187,7124871829237312541,16118715058218463712,10046988571206614034,4995258015215911398,3111534228608824148,24300492600554806,16070468285415732523,10102902959044951826,1731]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_6 : List (List Nat) := [[w2,w0,w111,w3,w6,w1,w4],[w26,w20,w2,w0,w3,w6,w1,w4],[w468,w2,w5,w0,w3,w1,w4],[w20,w2,w5,w0,w303,w3,w1,w4],[w30,w20,w2,w0,w3,w6,w1,w4],[w30,w2,w0,w3,w6,w1,w4],[w169,w2,w0,w3,w6,w1,w4],[w27,w20,w2,w0,w6,w1,w4],[w20,w2,w77,w0,w3,w6,w1,w4],[w18,w20,w2,w0,w3,w6,w1,w4],[w137,w20,w5,w0,w3,w1,w4],[w469,w2,w5,w0,w3,w1,w4],[w2,w0,w65,w3,w6,w1,w4],[w51,w2,w0,w3,w6,w1,w4],[w18,w31,w2,w0,w3,w1,w4],[w31,w2,w32,w0,w3,w6,w1,w4],[w13,w31,w2,w0,w3,w6,w1,w4],[w31,w2,w0,w3,w8,w1,w4],[w149,w2,w0,w3,w6,w1,w4],[w2,w32,w0,w3,w6,w174,w1,w4],[w13,w2,w0,w3,w6,w174,w1,w4],[w2,w0,w3,w8,w174,w1,w4],[w2,w0,w3,w6,w44,w1,w4],[w2,w0,w3,w6,w44,w4],[w2,w0,w130,w3,w6,w1,w4],[w2,w0,w3,w6,w205,w1,w4],[w56,w18,w2,w0,w3,w1,w4],[w56,w2,w32,w0,w3,w6,w1,w4],[w56,w13,w2,w0,w3,w6,w1,w4],[w56,w2,w0,w3,w8,w1,w4],[w42,w2,w32,w0,w3,w6,w1,w4],[w13,w42,w2,w0,w3,w6,w1,w4],[w42,w2,w0,w3,w8,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_6 : LevelN true s35_T 7 s35_d_7_6 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 999 [13022353328201862731,13023497386105631928,5440894689997010372,12988419669194223786,5421396803634551572,16577185495443520572,13309864175016812107,8908131523461510324,13486770842360642372,360300870963743564,12871867088033817120,992158730889902038,2512846952594081974,13238961327255188225,18234578370186726311,382592679160097707,3530857112107222781,5451527884331229919,17296834972370420752,16068853425988762653,16162117562994570274,4468583689153073301,11212715056419626907,11027513388023451792,84997692219585715,2512835066614562095,5239518350449758487,1945622237954712287,12689766061985234958,66405133855083965,4674602332793659216,12084362522111905275,17059278803282471458,3122366917159662256,10439095540016013598,17562106564344217602,16188796950436815405,17705263268521853089,7190765076547093037,17730147124473707580,4333271305536270893,12326638329092874250,2157253610708198342,3665648866750095741,5404625540459212272,16085533385610638047,13764182294518596402,16089406472781578255,4936840153045792306,3665648663025168384,3665648641313283584,3581256644537742953,17420818297563089795,16109722268349625353,5058350905069411362,3310221416205204236,1134907835973406946,12683737507520100528,116812529264700916,17429197936787644160,13128801072782010637,93278951278907748,12283864787653903376,3311752873936634132,12336535791911480100,4908368962682806443,17745663433348760287,18286431077704885293,1004456892141068049,1224353013767004041,4616471902779163359,6065772867668205312,14286619440698169052,7226225388135898189,1441167026135909515,4818623336893571088,15914740516076576570,16148248277912470239,17004963552572464193,12370222755204478180,323708605061513958,16437582634364568036,16442076278263393777,296780534505226975,16081903353272229380,4908372261221568850,3831986805182253899,16474695935483311030,17677437070848896497,12953414917128152365,1752708827556213018,12940299630508302206,723409814382894900,1289237986775708672,13162802674770143921,16086931812371324740,14487500631708797266,15361205230771065567,7949661483566161664,16082642538719423990,1806982220139679120,17946264973893522143,3311276277680001759,4961920607790077045,16086301817884132788,5455317042693341344,17308659702812377366,8930996699225142829,7034867847714242518,24189892703500541,14994085156499623872,17293928534541795343,16068844940107513897,18258789162691658400,4054]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_7 : List (List Nat) := [[w2,w78,w0,w6,w1,w4],[w27,w2,w77,w6,w1,w4],[w27,w18,w2,w0,w6,w1,w4],[w27,w18,w2,w6,w1,w4],[w27,w2,w0,w8,w6,w1,w4],[w27,w2,w0,w8,w1,w4],[w28,w27,w2,w0,w1,w4],[w2,w0,w168,w3,w6,w1,w4],[w128,w2,w0,w3,w6,w1,w4],[w2,w77,w0,w3,w8,w6,w1,w4],[w2,w77,w0,w3,w8,w1,w4],[w28,w2,w77,w0,w3,w1,w4],[w13,w2,w0,w3,w6,w97,w1,w4],[w2,w0,w3,w8,w97,w1,w4],[w2,w0,w3,w6,w292,w1,w4],[w2,w0,w3,w6,w470,w1,w4],[w307,w2,w0,w3,w8,w1,w4],[w18,w2,w45,w0,w3,w6,w1,w4],[w2,w45,w0,w3,w6,w1,w4],[w48,w18,w2,w0,w3,w6,w1,w4],[w49,w18,w2,w0,w3,w6,w1,w4],[w49,w2,w0,w3,w6,w1,w4],[w18,w2,w0,w43,w3,w6,w1,w4],[w2,w0,w43,w3,w6,w1,w4],[w18,w13,w2,w0,w3,w6,w1,w4],[w18,w2,w0,w3,w8,w6,w1,w4],[w18,w2,w0,w3,w8,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_7 : LevelN true s35_T 7 s35_d_7_7 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 912 [4679524354635232,3918940062631976976,6775774349354216947,11974494769388583107,16357933656280441824,16069744572638300421,4026270844401351522,13381055391406431888,3716475745770618377,4089430550282789599,16069692285069221632,14319410477325196898,13313488213389795128,9081790129791514822,10378837345691372191,1079574849150086032,7712044928381598137,11027354383334545072,482002846679107849,248506131068946697,7740437135488516240,10858619465823682713,648797663478246297,13360806324152049086,1000325784154445542,1160425018683036702,17705255915537633441,12338803478388979833,1702239188972396288,8978673525231748532,9287490928018801812,3713274581534878635,10913030684337451912,14394501874834783289,4865908432943577271,10400832374381428959,651220138476042943,13373379013520366076,6586052072506496437,16149514032453847305,4630994858237228097,10511433455919563849,10838227002757569371,3311138083755037824,10376368506018499495,1005428642803073840,6575485074648137802,3770145449752132,3518236036910088512,738696830235118972,16432823912897970186,15468645417695865523,6573074231050899456,10664534956759856003,1025812136000087179,5278289441770355384,2163493951514086720,678183452996638985,13199476949534118703,6859809084607312607,1667140003437686272,12817150445639213380,6583074280447154185,1007315120171655903,16658234508883914842,9671189929236029280,589398456753193775,10953179664557863391,1092173451899608966,3402520035450550211,16696708181631622941,18066122297572960912,18334061361057643568,16840416917060545037,2196747226203617217,8946451209662816091,16106635841949385487,17735983570316367234,16101263634358816541,16808352460672846930,45897448470476737,8946451204095624090,18066954894232981419,8973472767707907341,4383228680253047519,9697517235471572875,9430409609749186825,326027291718093672,1008740622153970399,9851761183871856778,9430356593225798491,17105532695752865733,693799920132798406,3311175066351896862,14055527857737661624,231]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_8 : List (List Nat) := [[w28,w18,w2,w0,w3,w1,w4],[w2,w0,w59,w3,w6,w1,w4],[w170,w2,w0,w3,w6,w1,w4],[w171,w13,w2,w0,w3,w6,w1,w4],[w2,w308,w0,w3,w6,w1,w4],[w26,w13,w2,w0,w3,w6,w1,w4],[w2,w0,w309,w6,w1,w4],[w49,w13,w2,w0,w3,w6,w1,w4],[w471,w13,w2,w0,w3,w6,w1,w4],[w2,w290,w0,w3,w6,w1,w4],[w2,w0,w3,w8,w6,w46,w1,w4],[w2,w0,w3,w6,w46,w1,w4],[w30,w2,w0,w3,w8,w6,w1,w4],[w2,w96,w0,w3,w8,w6,w1,w4],[w2,w0,w3,w8,w6,w21,w1,w4],[w2,w0,w3,w6,w21,w1,w4],[w62,w2,w0,w3,w8,w6,w1,w4],[w49,w2,w0,w3,w8,w6,w1,w4],[w28,w2,w0,w3,w8,w4],[w90,w2,w0,w3,w8,w1,w4],[w2,w0,w3,w8,w46,w1,w4],[w108,w2,w0,w3,w8,w1,w4],[w30,w2,w0,w3,w8,w1,w4],[w2,w96,w0,w3,w8,w1,w4],[w2,w0,w3,w8,w21,w1,w4],[w62,w2,w0,w3,w8,w1,w4],[w49,w2,w0,w3,w8,w1,w4],[w2,w0,w211,w3,w6,w1,w4],[w28,w2,w0,w211,w3,w1,w4],[w28,w2,w472,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_8 : LevelN true s35_T 7 s35_d_7_8 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 996 [2162932628254360724,14246495039312289860,13835216422377893479,11465593369602279015,6655271512665415560,18014583813097853715,13913241453251053613,14251011252775275189,4833315538642792843,8954418520418400820,16108234435173563563,14067136248421416242,10269015688140801991,16085464307127273615,12797379029838974193,3312866536369821877,3537740549636415480,11046005634431204523,10583260189640683791,18075580393972584321,11532036384512498785,2192011326564958944,13105640806528583600,14376298756412052198,11591999892434839947,966383896921320954,1008790784069676529,8905792024330417338,4340532725434587771,11286266218294798763,3314142309455360030,289456644038201430,81872934594076462,17543195163350785024,15853129872002791725,4684099857923768715,6938672390007962795,18257612877919870859,3312598080200099776,16123438152122155849,3312805304221955218,5237931149152521128,12114109651322008667,3313557786347942367,10583203346441756420,3312892279353253783,15313047407087712647,1517145863494693088,15614130738497102042,3869732331792844976,4389336127555416276,10055205750903253820,10139905111064703894,7530827351797083635,14055621384701403019,4901011520587640311,1126145106492253323,10583293295458443038,7340900827704929786,10583398848512690990,765330524269940749,158434450392284160,5777537817190133088,2161906903979782144,3039351005373313247,16090064827061442123,16138981252132632066,4192288112587505826,15712493678745222592,14169133248156955359,5622093820890648061,13825024109697937631,14827457896115078590,16068853394564907021,6576396476484683904,11736149757356453888,11736102112634543623,13122927559473507832,11736272617527528292,6570194060605752826,17921441222017396959,17676487997329993773,34390456950190164,265958656660337999,11736100183999569726,12767132233600203019,8277503400665416169,11067795892296127927,16100924140778463967,18267127414469399954,11736312433484971037,15721486731709132273,17996942798453740255,9001057356115474881,1002629195259355871,3310245819002174495,16112122381998284794,6560915531056076434,7971616981263635547,651665080119548909,6582926583416249241,4104396464276069273,16848298220381548025,3596435661707112946,11088981212532252563,16874407836920241929,16792409003100470285,17706327306357386738,207037332928255536,11109802637139774972,11430944654989595359,14312294690563666655,3528512664742006263,10683697205690240636,768251759989920224,8970103621197011486,14126300834626841515,4632314249212315207,16699875820698616956,14246495043867969888,5280830944780707783,2092278672479830084,3344123493101572832,646016736777]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_9 : List (List Nat) := [[w28,w2,w0,w73,w1,w4],[w19,w2,w0,w310,w3,w1,w4],[w19,w2,w310,w3,w1,w4],[w19,w2,w473,w3,w1,w4],[w311,w2,w0,w103,w3,w1,w4],[w19,w2,w0,w474,w3,w1,w4],[w19,w2,w0,w475,w3,w1,w4],[w19,w2,w0,w288,w1,w4],[w19,w476,w0,w3,w1,w4],[w19,w477,w0,w3,w1,w4],[w28,w2,w0,w103,w3,w1,w4],[w19,w289,w2,w0,w3,w1,w4],[w478,w19,w2,w0,w1,w4],[w28,w2,w209,w0,w3,w1,w4],[w19,w2,w479,w0,w3,w1,w4],[w312,w19,w2,w0,w3,w1,w4],[w2,w480,w0,w3,w73,w1,w4],[w312,w2,w0,w3,w73,w1,w4],[w19,w2,w0,w211,w3,w1,w4],[w2,w481,w0,w3,w1,w4],[w2,w5,w0,w3,w482,w1,w4],[w483,w2,w5,w0,w59,w3,w1,w4],[w13,w2,w5,w0,w3,w293,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_9 : LevelN true s35_T 7 s35_d_7_9 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 842 [143556517441046500,16149457146664918537,4689379589151731301,874739437714898452,2427917730884313286,2786562529944058546,1230683381680903185,2572085695528965092,12704742854744214540,3117649905696137411,16002384662983082724,13117873162071199749,891927888248459347,4997661549209666107,13118523112701576628,4919538715850704133,5647759417283974213,1034435882193851732,6561165330869452886,16098888440503577515,1536026562733102512,2666223021151363678,13670355249286748955,136615785376410301,16233489924606727454,13995813411251937577,382899448377467072,16454433555515575355,3112747117904651314,16225113097702892214,4688603729514116161,13995813411252724030,4252810942242054336,5022697020405630476,4923930073557654341,22550252100672345,12963201846299286277,13066550988913358101,1274995126763274581,13093465567201581995,373241318019020389,5766102880407061765,5787213749731482414,7735879169901350992,6583536279257767275,5787200679965922740,13092052099260957742,1034518595271809797,6148291250896591718,1951466374601986899,15842376762969665819,6150603949220453291,12805340420502541588,12370080920871217969,6557334644884591872,12889193283416055054,7399948209457749508,30133609149892278,15007648016524051897,6586152077550836489,1034420581587508075,313962271210143851,6144040467045848132,10812716116435292497,8970074362679198981,8965186630748711851,12889095450662928868,136944304267484741,5165644923827054174,11576652493877478523,14680816399620446976,7883258100069003,997203357882]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7_10 : List (List Nat) := [[w484,w2,w0,w3,w1,w4],[w13,w2,w5,w0,w3,w126,w1,w4],[w13,w2,w485,w5,w0,w3,w1,w4],[w486,w2,w0,w3,w1,w4],[w28,w2,w0,w82,w3,w1,w4],[w28,w2,w133,w0,w3,w1,w4],[w313,w2,w5,w0,w82,w3,w1,w4],[w313,w2,w5,w0,w3,w1,w4],[w314,w2,w0,w82,w3,w1,w4],[w314,w2,w0,w3,w1,w4],[w2,w5,w0,w487,w3,w1,w4],[w2,w0,w488,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_7_10 : LevelN true s35_T 7 s35_d_7_10 := levelStep_fast (nl := 415) (nx := s35_x_6) (decHints s35_P 364 [215699872758892516,3343330217060343339,16087129149572914219,12745023642764247442,18185043256464826166,13022071319439475172,136932138581429748,3310146254632314462,693000948410221435,130770075772837632,13380439810097487150,12745023579505780918,11088023776226310409,13338918118229934544,11033266493988759734,2049148187415479993,14631627501471072491,47006835236385003,13599951398693355194,12744993435356630715,13478705996877204987,6164035860912865285,15784536495861289040,17676717138785410076,1005940722020178701,15784542567777294043,5787158849142392804,6125059665401238240,5901645214725738953,986533708671504464,5166889925361009411,3143523755950624768,13316224613066939163,136322194208439484,5766048179703579950,4847001178231497187,14326658068972926]) s35_cfg s35_l_6 s35_n_6 rfl (by decide +kernel)
def s35_d_7 : List (List Nat) := (((s35_d_7_0 ++ s35_d_7_1) ++ (s35_d_7_2 ++ (s35_d_7_3 ++ s35_d_7_4))) ++ ((s35_d_7_5 ++ (s35_d_7_6 ++ s35_d_7_7)) ++ (s35_d_7_8 ++ (s35_d_7_9 ++ s35_d_7_10))))
theorem s35_l_7 : LevelN true s35_T 7 s35_d_7 := (LevelN_append (LevelN_append (LevelN_append s35_l_7_0 s35_l_7_1) (LevelN_append s35_l_7_2 (LevelN_append s35_l_7_3 s35_l_7_4))) (LevelN_append (LevelN_append s35_l_7_5 (LevelN_append s35_l_7_6 s35_l_7_7)) (LevelN_append s35_l_7_8 (LevelN_append s35_l_7_9 s35_l_7_10))))
def s35_x_7 := toC16 s35_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_7 : 309 = s35_d_7.length := by decide +kernel
def s35_d_8_0 : List (List Nat) := [[w2,w5,w0,w3,w147,w1,w4],[w296,w2,w5,w0,w3,w1,w4],[w68,w5,w0,w9,w3,w1,w4],[w20,w68,w5,w0,w3,w1,w4],[w68,w2,w0,w3,w6,w1,w4],[w19,w68,w2,w0,w3,w1,w4],[w29,w2,w5,w0,w9,w3,w1,w4],[w29,w5,w0,w9,w3,w1,w4],[w2,w5,w0,w9,w3,w7,w1,w4],[w5,w0,w9,w3,w7,w1,w4],[w33,w5,w0,w9,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_0 : LevelN true s35_T 8 s35_d_8_0 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 826 [17503142609192190951,12889623123519989648,216702011766935831,9275201065073640238,2164857065715473931,13524321776074600576,12735261313362342075,8582578547682631867,1955039643140233137,13477997676274426402,12829571215019150091,16241374303981829051,801116438427459877,16656247318934315186,10266086475761153843,3996696260024305633,584917305396441856,12901453021789760384,1668362525619552736,13220070424713486878,16686108691424289504,1719105909702750642,12136488235634494,144711171171279403,4539938590520667659,1225279544788393490,1423607069529938097,1949779354511846161,901766901965795358,16195215702243915276,1518021191290373045,16505997327931358740,1247797611636403731,12815866512679834033,5900044133410646813,4278631586449990912,12737882043690845445,249793516881916195,8174440008538792832,13189762064718526542,12908010816478387728,3134514184187481584,3680353538274437922,819153975990186771,3567716302452888331,8607241665955050259,12735811269118047203,12732577620246934320,807000900939299008,9764621028452141964,8122219382455075559,3996186096982745355,3396524390857363696,16189010243214307519,2539936198246984609,15524717953638383282,16191215472531545859,16069214355133166323,89231764940382128,12795277491091403009,526701803974653200,14739380841318489904,1004496990877224031,9668947628707215372,17811639975564009146,13776379661989506005,277102734565306544,13876417332110700296,54288434066552844,16713693893455900856,15555818439543650102,38130093109763603,12808482581313086088,12105860714080243184,816275367167130415,16190476402589548767,1838582]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_1 : List (List Nat) := [[w20,w2,w5,w0,w9,w3,w1,w4],[w2,w0,w9,w3,w6,w1,w4],[w19,w2,w0,w9,w3,w1,w4],[w2,w5,w0,w9,w3,w10,w1,w4],[w27,w2,w5,w0,w9,w3,w1,w4],[w2,w5,w32,w0,w9,w3,w1,w4],[w13,w2,w5,w0,w9,w3,w1,w4],[w2,w5,w0,w9,w3,w153,w1,w4],[w2,w5,w0,w3,w153,w1,w4],[w16,w2,w5,w0,w9,w3,w1,w4],[w16,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w11,w9,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_1 : LevelN true s35_T 8 s35_d_8_1 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 959 [3683432887848395122,9345562056484565531,8587250833915605504,13218759708211114679,2461061140398072176,3368323097457373707,1953192363209897791,9300508394754083803,1458952226420746257,7201638503201099837,9894127170514674017,6871514215981838344,7362274840029486991,2994899427508447,1089806215205029951,13843791464588899332,16107721737637316789,4327385556322005696,578721421672905532,7799959404840369926,13897974567579058272,18248392378287322386,6178550861341570326,6647136712958635252,3103310431091314961,6849721180550474513,17677386175588933921,7116298888723704677,6854005664065396982,14033693743480226262,12830594494733429794,2694600793644543421,8071298255759237830,5764890363944792176,1006704170691986176,47985015487236172,2029763851366985840,702490880257931704,12731688431172722816,6526703019539456,12691143895946298113,16154464640926681858,3652474137282122997,16337371299221397299,11239853877968476977,3689066260524665864,16297176309527826824,3522011975313260595,2534439388547525691,1953210602167120360,3131000217233231067,8206144910658366222,13194188921864135095,12745383430334185601,3442424891152974770,1008629759249423418,13991315301160659820,17487978811747738290,1957705858442533876,3110610598717348635,1158516377586270208,8138512565484389632,16941447217396780828,1147160038043681744,13742373351979925175,14100772641698776758,16108265291826004146,554013651476809664,9351726960247909892,11385635009858595612,13527438898335779199,3344972811632381104,6526703019475167,788165121980724993,17296083165071323312,13835146018426314850,4392152291060170993,4399649462708519135,9497852968817455199,15594676521413293007,11736556812692938499,8102152179848316848,12697600198201041056,17352334983258229515,9515969496567177396,274753023202734383,8264715698978057054,16983908926240798699,17374614619612598763,3202952327613935367,13961770318304846375,9225653670082718754,12880541989644004331,3367514255111475907,14033828531634352684,12433423772426484]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_2 : List (List Nat) := [[w2,w5,w0,w11,w3,w1,w4],[w26,w2,w5,w0,w9,w3,w1,w4],[w26,w2,w5,w0,w3,w1,w4],[w52,w2,w5,w0,w9,w3,w1,w4],[w2,w5,w0,w3,w79,w1,w4],[w2,w5,w0,w89,w3,w1,w4],[w35,w29,w5,w0,w3,w1,w4],[w35,w5,w0,w3,w7,w1,w4],[w35,w2,w0,w3,w6,w1,w4],[w35,w19,w2,w0,w3,w1,w4],[w35,w2,w5,w32,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_2 : LevelN true s35_T 8 s35_d_8_2 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 876 [3108260762900107762,2534149051436347947,3180313082196259647,1292672916221542178,8868137456326745899,1292567212025921663,3182956609756721279,8270627735888774338,13534081587019391410,14034048712047733794,14916009565234459844,14677843278348074247,12881081414930079988,2471434007689219003,2401844542119748290,16950191012515945262,3108242595892629003,16135248548200442654,2504789471528221888,8064729918250032158,3183678463950110386,13988449611245863659,14703680756818031298,18080582682878627508,3220622160847351948,14649307761221094322,3111621115680371394,4550975294775931627,1092998241879731893,13897845641549975025,3182956609769573884,3106405242961708226,2454264211981906402,3180144714366853676,4539629594500082722,193426092791169052,11308924721779698462,199196382895046656,24453700974544896,4405100067757891627,3182948840170971306,125464937104087835,8624084513368834560,12889648412287690663,3315178555397837079,2486584072072725023,8583310979569332831,12101205231841451783,14630993470363992496,13897877603006270219,1979175594044911229,1231649705473372023,1616554640029114747,194431155722891806,16191016215859333616,13524511405442468385,13483984751614013616,3995376812956844731,1434162759720662047,2464346421339427121,16225165540745928883,2164877591812702257,12050856843401691656,4500344172896036727,16149369151172838625,1004505504363438130,2162324888014949356,16099817815508262411,4246913832824217280,1229501476156121569,12952663352264429963,76987673913007647,5442002161126740559,6971800650455403256,4277862947071529275,5841727328529466892,1230908845432324369,8007701064803098133,12762552476869176086,5899766437573106362,16235778695434752273,6971785782334128216,14270846211975349563,2531800496216089520,1070486385273284648,5847978964793012658,14101394956738508881,13993284629983977652,548]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_3 : List (List Nat) := [[w35,w13,w2,w5,w0,w3,w1,w4],[w29,w2,w113,w0,w3,w1,w4],[w2,w113,w0,w3,w1,w4],[w2,w5,w0,w3,w300,w1,w4],[w301,w2,w5,w0,w3,w1,w4],[w210,w2,w5,w0,w3,w1,w4],[w2,w75,w5,w0,w3,w1,w4],[w29,w2,w5,w0,w3,w7,w1,w4],[w29,w39,w5,w0,w3,w1,w4],[w29,w20,w2,w5,w0,w3,w1,w4],[w29,w20,w5,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_3 : LevelN true s35_T 8 s35_d_8_3 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 951 [3107960617854248743,6855237510913729068,1979035309315336226,3108248019886206386,2558053530826012450,2460007398795594811,16299126350972880627,1707164773125334209,3687097036381172497,1247867851753337523,12766344938259681587,3856577807456277170,3842509835171222325,3703662097136298803,3704428626145805699,12777082890080047425,17604874640899354386,9170252084078310709,3653311243675264107,9620565174798831839,16084075065002779957,720587476799717584,3886677378902216526,3666021219787540400,9476562766025224928,121626913763715891,10104864575073598208,9169337301883653227,13033470131314885644,13478569082451853745,845462923614341888,16183397052202222398,14066395853639508054,4237679680887205432,217196574134481716,14684889059443815331,3617009232612870988,3330480325594874418,16298019404776649506,14015809122399433265,3106114999288997060,2531321107528659499,2462099566199190059,4807513105378452271,12837272915681749803,12694425204453126833,14639879380331112450,3331462725548854475,4047906980943286495,9449894256357089835,5488518719621706627,14177942414941104972,15050804220363158052,754104538504615811,2930299508509812766,505220675729603826,217110534719282871,5552358589266194560,12682710147994684171,1346883239028853552,12838402570644322065,15783950159528532769,8266329997392013067,2166994351559008574,12732434681474777131,12691191226683355314,1955039092159985376,12615340612401638171,1955174666984693270,2007438968789019406,586069049984803186,1663852129171502880,8610521759528171383,16289877127829616498,1957696611157745841,12758182153694589467,2441711100596287346,15783747469930797867,3108094103675656971,803742100962877966,3103737892002255071,18325392205858278897,797896557859038477,17450079328576351009,3108094118590089987,3107680214858117298]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_4 : List (List Nat) := [[w29,w2,w0,w3,w6,w1,w4],[w19,w29,w2,w0,w3,w1,w4],[w52,w29,w2,w5,w0,w3,w1,w4],[w39,w5,w0,w3,w7,w1,w4],[w20,w2,w5,w0,w3,w7,w1,w4],[w20,w5,w0,w3,w7,w1,w4],[w2,w0,w7,w6,w1,w4],[w19,w2,w0,w3,w7,w1,w4],[w2,w5,w50,w0,w3,w7,w1,w4],[w2,w5,w50,w0,w3,w1,w4],[w36,w2,w5,w0,w3,w7,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_4 : LevelN true s35_T 8 s35_d_8_4 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 1044 [216184478132944264,9512551600916957551,9478819582876065272,12336421767088427768,1729816495687567377,2197550947653062672,17886046161425610262,9684939182165230536,15920330444185342339,14281020394814636431,9358246221267174251,5860614351722034266,17720808369341030187,13138918620791903528,3107011721971286242,2500256121661600541,12876102165116860075,12831365657879818514,3106959461952394770,5958863423658730162,16153046456269689426,8072477061253554049,4105031140056760592,12686089297124668160,16188896809980004403,13672279424810203297,2452297958757894145,13568221976425676584,16691439606036385400,351630938669610913,194464153747724911,2164995619559742494,12682665080234182519,795970599463688961,9358887516034030555,1993452660841918130,3317877122969633200,9131025641984602290,13189767267198464062,16068891114018828304,13010653043455894417,854306357096684289,3364563932606618587,2315042290227131791,8622734261260839842,5859636254443768615,203166602576846593,12798193687012114733,12268294103029008,836589544685342507,146870321400717067,689578079083868828,13668629111973200411,836555866539504112,12620477329976531394,17437075812455131816,12824875904059681958,10876208020275666425,12445407913356885679,18130663040958455724,12758833026059788283,13389447549165828855,17627616276221132735,13815277355947547165,11239767570669746623,5764676042075263199,1230982453679986928,1247802011843630053,5859636463319470160,11664135039921508357,1323326686418315719,11263590994140579089,12730457154597376432,2764474233084818781,526781136302024604,14492003059008888686,9376222464608064736,7713429879116652322,9225263771853458187,14465565507852478704,3966046430523058952,12889358415810212003,6318603260641608370,16105717037351140100,5776799264495832465,3691323347958759504,12951150981876396827,16365522198623728444,10102421701263886472,72083615272862515,17449937686164567968,13028647689218931229,7563479292720384441,17573186506272452352,910253799908600652,1006185101470138493,1291235533]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_5 : List (List Nat) := [[w36,w2,w5,w0,w3,w1,w4],[w2,w5,w32,w0,w3,w7,w1,w4],[w13,w2,w5,w0,w3,w7,w1,w4],[w52,w2,w5,w0,w7,w1,w4],[w2,w5,w0,w3,w22,w7,w1,w4],[w2,w5,w0,w3,w22,w1,w4],[w315,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w136,w3,w1,w4],[w2,w5,w489,w0,w3,w1,w4],[w2,w5,w0,w3,w490,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_5 : LevelN true s35_T 8 s35_d_8_5 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 857 [6077520220071796592,14593640859195964164,11664071367447088113,14775737238595182078,13527490537185856459,3318255177901916896,362547123945599101,15050748625458163717,16178342766737051741,7740365013080197249,482002842375999711,13208204949056255672,2893712811453702030,15640426551903373448,1005385795777378040,9476594006308461785,3106905064216724224,4159558101315992008,11285037876877887544,13532667832182774555,18354275624899689917,730169529242479544,12116595084041376,13295388825509101596,6889271149546123769,16112925676943869692,1081130687613959824,14541719535327698736,3601123242838006841,2015860775488101410,1953327057678867483,705307837335805915,521865117915622919,18130272336448520219,12249799985713495984,16184806743952076298,2162484955085249370,7781089431256834716,12725767027519651995,18130256093485448639,517361107289766763,10511291776870754215,9614623358305628169,47563369234346463,7754190434914312671,2164472232353966538,11244937876380588802,43947342860163995,15128401060705804108,15109763399222860528,144683150803214509,5006596360171947269,427012905989593008,16131050390846217296,16121512253666048433,14023096523963710641,2255261746870590505,2308595130422696995,2255383267577168384,13527577621563227315,290396279238990882,3459023027633683204,12739499174945997536,6774840997264994316,2789070440081662620,8831129794099946976,8867895198328191607,2170649118330048993,800547993091606391,3318023786804007135,13969897892022968488,16071988012538534689,12731883613826301904,17789412181942516924,8825493377457323277,1259620205348156206,9647127218492284403,2164603555650123233,12732436025640629155,16157702412587282619,16203682288093766449,16660750918568042672,4474298860020283308,2657540568467497261,13775986942598631905,2308695007924264482,8606907409434157066,14631011887367305995,38348617658891]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_6 : List (List Nat) := [[w33,w20,w5,w0,w3,w1,w4],[w33,w19,w2,w0,w3,w1,w4],[w33,w2,w5,w32,w0,w3,w1,w4],[w33,w13,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w37,w3,w1,w4],[w2,w5,w37,w3,w1,w4],[w173,w2,w5,w0,w3,w1,w4],[w173,w2,w5,w3,w1,w4],[w2,w5,w0,w3,w306,w1,w4],[w39,w2,w0,w3,w6,w1,w4],[w210,w20,w2,w5,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_6 : LevelN true s35_T 8 s35_d_8_6 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 750 [1979222596896322167,2441370701626044855,13220213354773430046,2166897805675799264,2164859994257555501,1230908844008997378,1237101350469189140,12802346232925851925,2162542688550902557,6260549875233263893,4259882980843004641,361700865102364866,2386659466168110139,3635096225268789875,12804326494019201059,8247711458309291453,16323386258317501058,2369092182373695649,8246694285494360987,2462327438734176946,12870200463016988914,2842364945911980465,2455958735813001695,12830204812073672714,17298082635001821625,13467770920993563136,8194149006779569650,8894073697656599223,6780100928056307985,2163433350360064300,3182670696311820060,11965886137023278091,1955039616052609504,14630994227015396380,2318433567527078667,17831263227620024496,6780382403569969122,2505706736979140908,144891308845085378,12761845035023756811,8897738584776184599,2428059924782790519,14630994227093484315,8063619317168278283,230212632351112720,12901453050781336350,7929433803876664304,220987276691316339,2164828378206708608,285382349480336871,16646420092579512801,5626658014375866812,8867895198329085424,16081794815521543393,16193185839246331329,13843514528224016241,13596573642573613577,5627743479853530288,16105401734368051679,2169822284026092481,1972313858093683114,1926047374795084203,13250055128710033198,10042479406373813784,1230527286068591390,6972617722294745056,3180300833900935948,2454790962168156849,5484032986941554731,3364806991895727835,10105565958088305438,18270908175738876450,2356911681037]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_7 : List (List Nat) := [[w2,w5,w0,w111,w3,w1,w4],[w26,w20,w2,w5,w0,w3,w1,w4],[w177,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w3,w491,w1,w4],[w315,w20,w2,w5,w0,w3,w1,w4],[w20,w2,w0,w3,w6,w1,w4],[w20,w2,w5,w0,w3,w10,w1,w4],[w27,w20,w2,w5,w0,w3,w1,w4],[w31,w2,w0,w3,w6,w1,w4],[w2,w0,w3,w6,w174,w1,w4],[w56,w2,w0,w3,w6,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_7 : LevelN true s35_T 8 s35_d_8_7 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 818 [1956569612160252130,13961925077096341938,1005472263383491249,18329896675014926310,12838792922474167821,3036073203417133506,2819730671401574432,12883614509321403314,6130157941399731755,13204323978003264033,16943134551451743425,16351214222227222194,16351210300384616691,2471401031446034676,2605247112608330354,3035461514197891876,3151308245414583079,359773067159478987,9088795653906334691,12727202280169595468,290394491976809985,2581089450179036462,722667220588711006,3148239394897069834,17298327667405889598,12689816579265966155,12892448944857743597,2788328503230193710,16149910463020309538,13319660780160074321,11734211988263266548,4637570523057017312,12360992396251450176,12361126693936811734,16714071074055188907,3243385351248043777,7028730934473064705,15032734275221369227,7199209414904043250,3243383573639118550,6946996536412254304,3315415379174189232,16177188934113149379,17273240671808921635,8101978687187681520,580683061664874608,202662169257509120,12806002034948831247,2007438910785957889,16941981192738109455,1153329079831168703,15788260314094502576,11757538749690092507,1079612726360148480,12103435551480619,3098564504727846955,8931730061527147184,1707281502257119505,16073655693835573921,16261109656102575825,1004476526682287876,13384570481554939993,14546872241408046260,4800676678663364800,4254882141613326400,1153203048573165791,1157442782391177537,16465974005263818496,5331643773950500338,1576345708371250678,9087692183575589905,12818523869028082143,7689046700089690810,1865017178540007214,1243305624758982673,13955277427750017201,16070498569956299027,16122356645079420816,16085694714324761825,6773714261265927392,891927912216665588,216063803]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_8 : List (List Nat) := [[w42,w2,w0,w3,w6,w1,w4],[w27,w2,w0,w6,w1,w4],[w2,w77,w0,w3,w6,w1,w4],[w2,w0,w3,w6,w97,w1,w4],[w307,w2,w0,w3,w6,w1,w4],[w18,w2,w0,w3,w6,w1,w4],[w2,w32,w0,w3,w6,w1,w4],[w13,w2,w0,w3,w6,w1,w4],[w2,w0,w3,w8,w6,w1,w4],[w2,w0,w3,w8,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_8 : LevelN true s35_T 8 s35_d_8_8 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 915 [12258249868703171652,17298636332875192240,270403994276331611,18226067760958058556,1157447168623181825,17313013452047843344,16203776576263683499,4751824745409879661,1000044507615723584,12730163866851286512,18157277367875862535,716233832337305755,16069097404426353563,16112634353013355761,16112751427926867680,18130356237984462577,13817009434399579131,1197708977176972793,4647723126211248259,3766241157427793924,9847256354270153379,12618514974827362719,14543462669773491,9477900493052637232,3494937553967416195,5281862406285160544,16177892785471646655,17861347883558518855,5305027366129515021,6985328689648992472,6773960156188509214,12937837345108452,4883216647412298820,1084790157796684740,16070048827599750164,13027774922330358512,2181959570665258058,9476497404428564192,206960937335383686,17510803563178516034,4904654142986731565,17904913229216156292,16095915613690150669,9236311879036946178,4345707518526816991,773130332194195195,17356592077051791951,8935350696564801283,4543560691909205488,9826605829902430208,9944756701461234760,11459496173231272159,3310251738929863161,5105943417242967984,6849403720721983558,4072242630936623123,16085162145155346312,4091734797425835233,3785339809049491587,9487739405310549892,9456075667923008316,4073568228167137331,4091734797261701944,14684201233695325835,17371192526604466232,18050683155993534765,1116893751581542656,17624558824632220320,12330440245405569325,13310455481060093372,17298194549446773434,2170154544826100253,16767167356506862751,9842757789825154177,13310540443638755807,17066651958632822920,14429123219400723328,17333101285125688267,13836361934353264803,17368152713840161039,5107608929643642859,626002486545539551,2157241606565398704,18091768437215853679,18307941232214524205,17640351233365471277,18087264382776311581,10055391616426557485,12249721146161462026,16767007425387233419,8049004380437562432,1048006842401917756,7544808584926694212,17922275426994533515,18433164621301628864,3310184067541785117,13802180655924305682,16139874060233730227,8227502723914396706,18197774021727968907,1359856791255419771,7596703541439]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_9 : List (List Nat) := [[w28,w2,w0,w3,w6,w1,w4],[w28,w2,w0,w3,w1,w4],[w311,w19,w2,w0,w3,w1,w4],[w19,w2,w158,w0,w3,w1,w4],[w492,w19,w2,w0,w3,w1,w4],[w19,w298,w2,w0,w3,w1,w4],[w493,w19,w2,w0,w3,w1,w4],[w19,w2,w0,w103,w3,w1,w4],[w248,w19,w2,w0,w3,w1,w4],[w19,w2,w209,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_9 : LevelN true s35_T 8 s35_d_8_9 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 834 [9380422172117566484,12890550139097482308,12989442333593611080,2125139252516620986,16770770792957821408,12990035266808220513,4919699571836268024,3311276043585610822,2139823284490728594,13136672771017990027,43048090240565000,2097938969190248477,13751288363290160896,13153613762467137720,2512812965196696424,16297949472335474172,12805407271686328593,12370000434297680154,208557761951359297,5766259074929857604,5788170108960748002,1313657326048137296,6076839435983471636,17659815171852603669,6580134079601398210,7950460095398039889,13090653160057451899,6566911392588618589,1250644336695993782,12989510721149883457,5382960531303121986,1273299631887728052,4688603751257293124,5859553999884210494,9155239870872890961,17502780707674459638,5022992719200485133,6076834814822974549,16225080848097951253,8868103466400276305,2139679416221634993,16224746535330165211,6971785782334128209,14270846211975349563,3687873342593049520,4919536372976390628,4948133083447903301,4488605262188698587,18326242215930881067,16509741818535326466,13062112573441912421,5022994513740870725,6585489040418234303,12778787107341587445,12890818557464630709,17677389693234535253,13722713695360618253,3311653523003920613,1971199341625236339,7905694948355963739,6175943255547173723,5023121463066322269,4919536360383398174,12343134824754922565,5384814550314638148,14784830785789510958,3124191006803514340,17502780707677605366,6576397141287415565,9452479866011862107,6563252518550516533,16497447788286128863,7306346394110208821,8877111300557845572,12347524056876260187,4229966210209265323,12924023841909582677,3844760938054809189,6268063724901]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_10 : List (List Nat) := [[w19,w2,w0,w3,w73,w1,w4],[w2,w0,w3,w73,w1,w4],[w28,w19,w2,w0,w3,w1,w4],[w19,w2,w0,w3,w10,w1,w4],[w27,w19,w2,w0,w3,w1,w4],[w137,w2,w5,w0,w3,w1,w4],[w27,w2,w5,w0,w10,w1,w4],[w13,w2,w5,w0,w3,w10,w1,w4],[w2,w5,w0,w3,w99,w1,w4],[w115,w2,w5,w0,w3,w1,w4],[w2,w78,w5,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_10 : LevelN true s35_T 8 s35_d_8_10 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 918 [6144516639004316932,3340301889870054491,6148565739639226368,85010962216705885,23930892137595141,6603172010292947797,6072080853332876574,1947724397029642331,987936532318585269,18009995366553247147,7710583699554757872,50434537431356848,12790041913558053599,410249140414385653,17319438792819662731,409963196975180567,12790059505453919099,1460384614992836022,6071613455342629956,15842331616687917892,4919413255722782132,5202466004055049280,16430333501903859742,22606557709921633,132100069952344069,16612486780133356880,5803783535996194897,6054250037691737349,85010962064932869,3122407435768496389,1107074254808147205,361788828624008888,5772297165925057797,990146907092003669,580785592664284587,5838077993881503060,13050026223484601013,6127910195423456002,1678886878330448,361701040284042213,3653311230087857493,382894115338924843,12817292062333911813,13236083763871432711,733534814657447687,914436333058923272,117021057944891595,9707143857434853886,6775813780429889032,11239853938675528682,13100419085227376096,4157354253171539897,12725798191936830459,11239732307308515263,13439498117147536131,12803764159898976258,17274622567329673218,2033524910338055040,3653413821150342019,9347370781522325992,15820496442879580955,3316910119366433755,17305935369269862279,9259406353041371264,6345295174654327552,9835870953585250128,7740384333541189659,36037595930601608,14665615636030730347,14319401429352803275,4646315334830687931,9430782870668423232,13474993340658224048,2162487447594721467,136999215043412664,14844882554194914142,506384511240519803,121626876923742730,842396385683375807,12924773950653849438,17356648590733421362,18378619172348481599,4010668940]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_11 : List (List Nat) := [[w494,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w3,w150,w1,w4],[w27,w52,w2,w5,w0,w1,w4],[w2,w5,w32,w0,w59,w3,w1,w4],[w2,w5,w0,w59,w3,w1,w4],[w178,w2,w5,w32,w0,w3,w1,w4],[w2,w5,w0,w3,w495,w1,w4],[w13,w2,w5,w32,w0,w3,w4],[w171,w13,w2,w5,w0,w3,w1,w4],[w2,w308,w5,w0,w3,w1,w4],[w26,w13,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w3,w309,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_11 : LevelN true s35_T 8 s35_d_8_11 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 884 [8864214397643579504,13596380126298112768,5845637938251090700,3690914530797172192,194419142177239776,13847161663971390135,67555025286923016,372396168854207232,12878667657960030901,3653319467941935665,9226327569260557099,14678108633463523328,13486940273497649848,12682184073460368315,12682324197261377969,15851505187144342273,2162486350865555611,13465934388440709802,13815272816150298553,13813307184343910847,13384617552139368127,3110729837060498226,9476544356630627811,3180469466282795699,12819552629740909339,13960522990823256498,16370218659297833528,9638230009065761570,8876086763066630850,2158139023229138155,14087261692744621824,1959712677744001570,2171724045901047787,13439340473672188459,12838685737796951822,14750638645663439649,5497807462414888116,2531904948193640994,1956858163281113795,8246972441460584987,4058113946382644002,16191781730514907618,154461807815899936,4646311830136817582,3315544350456547248,4051049686607372315,11574399341151925939,14103880611501158400,1954054138148472504,12804210825818241806,3594349590262899133,12804265140194326654,15789087160090607025,2382160260592971291,2486572131830999843,12804210992466737007,2027206221905406754,2369092156597676800,84990904279120699,3108130385153892623,2500257466314533676,2459725069668199211,4807513105371357739,8249234576848988971,196517305351582130,1955039611740925995,12883475595072840491,3310429258667647675,12754720880004763409,12847727548891800242,13025750092745679586,2460307634677492514,16083113718915473963,14070053935871279617,17127683885277846657,14029308959810237104,2029746989997081265,3119904877471469099,17780738789274202818,3107732997049098541,18304599243454800562,12700286386735079168,12727220298482320391,3128642206573464065,11541439427920273003,13478342170933985440,2829931]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8_12 : List (List Nat) := [[w115,w13,w2,w5,w0,w3,w1,w4],[w2,w496,w5,w0,w3,w1,w4],[w28,w52,w2,w0,w3,w1,w4],[w52,w2,w5,w0,w82,w3,w1,w4],[w2,w5,w0,w82,w3,w1,w4],[w52,w2,w5,w133,w0,w3,w1,w4],[w2,w5,w133,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_8_12 : LevelN true s35_T 8 s35_d_8_12 := levelStep_fast (nl := 309) (nx := s35_x_7) (decHints s35_P 557 [2158105773259827848,3110756931854343216,12804491225503742088,9417783649905683201,7722416081073799211,3098740493009824526,17316305581165951006,16086862300160712796,3458787534853309762,121773799447310496,13478342170934026267,2724434082239896800,6774064879109457359,553943153366126370,16135851869535829902,10028961403991230018,18305081560546501088,13310021361714863361,7712046989885440486,17294010645517208366,576464602823418925,724915714386687664,17428977838266013150,12803764158301146784,12804219791891085985,12694239982152169149,9230956205543847606,4818693361567728527,724801032325180920,1006466920948465771,11830380453628836779,1004547967858459359,363119557739479263,17906359397470699525,7755471928482605984,121776103344955243,13465496780429965839,13527582895570125234,10141180580091120491,17777966883824732347,17293879608969030560,9223617287943124013,16155256891952366560,12689923841870136663,12804218220202074545,3135033663465305789,3317019232998262456,3094820903897456439,217020162705851184,8878759615734695291,3459617736270106693,12728016993438053637,11753042300167723777,4376570011192113971,593967949050414011,901102174405384]) s35_cfg s35_l_7 s35_n_7 rfl (by decide +kernel)
def s35_d_8 : List (List Nat) := (((s35_d_8_0 ++ (s35_d_8_1 ++ s35_d_8_2)) ++ (s35_d_8_3 ++ (s35_d_8_4 ++ s35_d_8_5))) ++ ((s35_d_8_6 ++ (s35_d_8_7 ++ s35_d_8_8)) ++ ((s35_d_8_9 ++ s35_d_8_10) ++ (s35_d_8_11 ++ s35_d_8_12))))
theorem s35_l_8 : LevelN true s35_T 8 s35_d_8 := (LevelN_append (LevelN_append (LevelN_append s35_l_8_0 (LevelN_append s35_l_8_1 s35_l_8_2)) (LevelN_append s35_l_8_3 (LevelN_append s35_l_8_4 s35_l_8_5))) (LevelN_append (LevelN_append s35_l_8_6 (LevelN_append s35_l_8_7 s35_l_8_8)) (LevelN_append (LevelN_append s35_l_8_9 s35_l_8_10) (LevelN_append s35_l_8_11 s35_l_8_12))))
def s35_x_8 := toC16 s35_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_n_8 : 138 = s35_d_8.length := by decide +kernel
def s35_d_9_0 : List (List Nat) := [[w68,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w9,w3,w1,w4],[w35,w2,w5,w0,w3,w1,w4],[w29,w2,w5,w0,w3,w1,w4],[w2,w5,w0,w3,w7,w1,w4],[w33,w2,w5,w0,w3,w1,w4],[w39,w2,w5,w0,w3,w1,w4],[w20,w2,w5,w0,w3,w1,w4],[w2,w0,w3,w6,w1,w4],[w19,w2,w0,w3,w1,w4],[w2,w5,w0,w3,w10,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_0 : LevelN true s35_T 9 s35_d_9_0 := levelStep_fast (nl := 138) (nx := s35_x_8) (decHints s35_P 934 [9184945717980410343,1979185214803376754,14662796502515020215,8444159649501838263,16262768602257809694,134838793729998897,2159160118434980024,13904712458202191744,5906278438775354639,3744510491340274959,12759807237221478583,1436999553910772727,4545206517948683249,3175232642664567489,14552211557715269495,3215603062475267628,3220106653164241375,6877830265993575724,3178182903063356381,13403239350145724187,14677264105395502011,15721852084397223115,12690563975562178739,1691979594373999627,12895959762196739959,16570743529156355959,13508489343923616695,10265180709785692091,17429339532786136033,13424987037327360033,144712351935897072,17658544852538715659,4053002167424364819,11779014981268214399,3166579919202530552,12734969630354944795,1114384823490490556,8682183059752571132,8122123112515022959,9158667048622043403,1891274285283537282,17511106628966101259,2157294384598690563,9241173138145479632,17344260125421205547,1664027414386958365,16921419352967696887,18171876939608025713,16116783625024878338,16071008540608670688,1004793158958783456,16905123979045705150,18180757019896571121,13780905580619079532,12687166863817317881,17650145781747448489,11178761226460792959,17346934185079538143,836468433620762909,12317377939106697695,9184941594906164090,8194149608863004537,8986875313653151515,12081653083691804603,16869940938665027498,12822287028996484627,2164842866171465506,1016424961228715498,9003231647561250743,17845279265992374479,13524786555971401492,12804222687152750001,8630013373249911739,1581855551001977271,16266386187007144209,13110676774145080757,17559305284964823310,5112327586339295013,12804216544903230831,12807306864513364411,3743950829510179761,17799065958149456375,1972322519530286374,6896683828994055007,12885448856159379899,18239369570248668641,9726274172680281955,10055154742282876079,6854103423436633711,9166227666548055971,12831282742511057084,16865553629742759871,3439897687696054005,2161651657404824243,12669454860327582513,4970477922552892664,15920382291376987775,13668911613010367279,4572266601099934385,12817721536133132762,15172373096669753786,13456105745199260081,16265518276555747809,2209025646745729712,17341143283704983664,5808513202488012928,12695381201087883856,5787953311742222087,6854102323924939151,16112732643907874471,12293508797124555793,9345206850026383199,13525455232980021275,14684920199258095547,13813967085725531035,4267513]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9_1 : List (List Nat) := [[w27,w2,w5,w0,w3,w1,w4],[w2,w5,w32,w0,w3,w1,w4],[w13,w2,w5,w0,w3,w1,w4],[w52,w2,w5,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_9_1 : LevelN true s35_T 9 s35_d_9_1 := levelStep_fast (nl := 138) (nx := s35_x_8) (decHints s35_P 333 [554066745321255024,16896100561055772895,1946033043903510001,13816128569861631787,2207616278998006204,702490871174464176,16876670189926262021,13380915018006060801,12946344108156895167,18428648388105546546,12820206567628173597,1287919522688139193,4115717436022169398,18203337622159946895,3882587428271129492,3331431410957939579,4242875432758147999,10804622100879159178,2002918601219840795,1982573103294389195,18222054139011620670,17365228810377803624,12876051724422141739,16140042045282640311,1987760592445308049,14635515490485386011,9163451735782136603,17316327304635065589,14784136482853362432,17489695827921043405,7934100033816701932,17354935557570829275,17328579785721409570,3672705149537648925,10306645497060722608,12820089674577983219,13596856268830653361,4542495048968417713,361943536906730155,13440414652397469349,12892147302973421025,1042000545]) s35_cfg s35_l_8 s35_n_8 rfl (by decide +kernel)
def s35_d_9 : List (List Nat) := (s35_d_9_0 ++ s35_d_9_1)
theorem s35_l_9 : LevelN true s35_T 9 s35_d_9 := (LevelN_append s35_l_9_0 s35_l_9_1)
def s35_x_9 := toC16 s35_d_9
theorem s35_n_9 : 15 = s35_d_9.length := rfl
def s35_d_10 : List (List Nat) := [[w2,w5,w0,w3,w1,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_10 : LevelN true s35_T 10 s35_d_10 := levelStep_fast (nl := 15) (nx := s35_x_9) (decHints s35_P 45 [5978052571301879419,17415908009498853882,16696285546760026960,11763368116572901621,14636341739492850975,13597470880293829307,235]) s35_cfg s35_l_9 s35_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 11 := lowSearch s35_B s35_l_10 (by decide +kernel)

def T_raw : Nat := 393766931115933776
def wit : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [2, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [12, 13]⟩, ⟨.not, [14]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 16]⟩, ⟨.and, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s35_T) (V := 13) (p0 := 4) (p1 := 5) (p2 := 21) (p3 := 23) (by decide +kernel) (by decide +kernel) s35_B (by change LowN true s35_R s35_T 11; exact s35_L) h hlt

end PEqualNP.Outside.V_meta_129265__k13

theorem PEqualNP.Outside.V_meta_129265__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (393766931115933776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (393766931115933776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129265__k13.upper, PEqualNP.Outside.V_meta_129265__k13.lower⟩
