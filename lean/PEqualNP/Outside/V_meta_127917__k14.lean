import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_127917__k14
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
    | p :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb p then some hs else
      match hs' with
      | h :: hs2 => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some (bif Nat.blt h n1 then hs' else p :: hs2) else none
      | [] => none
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
    | cons p hs1 =>
      dsimp only at hbr
      cases hp : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb p
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hbr
        cases hs1 with
        | nil => cases hbr
        | cons h hs2 =>
          dsimp only at hbr
          cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
          · rw [hi] at hbr; cases hbr
          · exact hint_sound ht hn ho4 nk sub hi
      · exact hint_sound ht hn ho4 nk sub hp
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
      | x :: y :: z :: r => rdK tab n r (get16D tab (Nat.add 585 (Nat.add (Nat.mul 16 (Nat.add (Nat.mul 16 x) y)) z)) :: acc)
      | _ => (acc.reverse, [])
def decH (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List Nat := (rdK tab n (unpack16 ws) []).1
def goS (tab : List (List Nat)) : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, m :: bs, acc => match rdK tab m bs [] with | (st, r) => goS tab n r (st :: acc)
def decS (tab : List (List Nat)) (n : Nat) (ws : List Nat) : List (List Nat) := goS tab n (unpack16 ws) []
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
def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]]
def s0_P_2 : List (List Nat) := []
def s0_d_2 : List (List Nat) := decS s0_W 1 [258]
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s0_P_2 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 13599952493558414524
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(85,3,[1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,16,32,128]
def s1_QM : List Nat := [1,2,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 4681 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12442509728149187756
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32,128]
def s2_QM : List Nat := [1,2,16,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 4369 65535 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_2 : List (List Nat) := []
def s2_d_2 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_2 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1934888513964743386
def s3_R : List Nat := [0,1,2,3]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (255,4,[1,0,2],false) := mkSlice (w := 0) s3_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_1 : SliceProp true s3_R s3_T (61680,3,[3,0,1],true) := mkSlice (w := 4) s3_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_s_2 : SliceProp true s3_R s3_T (13056,3,[0,2],false) := mkSlice (w := 8) s3_B s0_B s0_L (by decide +kernel)
def s3_Z : List SliceD := [(255,4,[1,0,2],false),(61680,3,[3,0,1],true),(13056,3,[0,2],false)]
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := by
  intro s hs
  unfold s3_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s3_s_2
  exact absurd hs (by simp)
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(0,[(3,0,2)])]
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16,64,128,512,2048,4096]
def s3_QM : List Nat := [1,4,32,256,1024,8192,16384,32768]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a0,0x5050505050505050,0x3030303030303030]]
def s3_P_4 : List (List Nat) := [[0,3]]
def s3_d_4 : List (List Nat) := decS s3_W 3 [0x1064213055213045,2]
set_option maxHeartbeats 0 in
theorem s3_l_4 : LevelN true s3_T 4 s3_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_4 3 [16]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide +kernel)
def s3_x_4 := toC16 s3_d_4
theorem s3_n_4 : 3 = s3_d_4.length := by decide +kernel
def s3_P_5 : List (List Nat) := [[0,4,1,5,6,2]]
def s3_d_5 : List (List Nat) := decS s3_W 1 [135940]
set_option maxHeartbeats 0 in
theorem s3_l_5 : LevelN true s3_T 5 s3_d_5 := levelStep_fast (nl := 3) (nx := s3_x_4) (decH s3_P_5 8 [88093200]) s3_cfg s3_l_4 s3_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 6 := lowSearch s3_B s3_l_5 (by decide +kernel)

def s4_T : Nat := 2170205185142300190
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (85,3,[1,2],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
def s4_Z : List SliceD := [(85,3,[1,2],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,4,8,16]
def s4_QM : List Nat := [1,32,64,128]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 4369 65535 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s4_P_3 : List (List Nat) := [[0]]
def s4_d_3 : List (List Nat) := decS s4_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_3 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 863578405709024252
def s5_R : List Nat := [0,1,2,3]
def s5_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_1 : SliceProp true s5_R s5_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s5_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_s_2 : SliceProp true s5_R s5_T (8738,3,[2,3],false) := mkSlice (w := 1) s5_B s0_B s0_L (by decide +kernel)
def s5_Z : List SliceD := [(21845,4,[1,2,3],false),(3855,4,[0,1,3],false),(8738,3,[2,3],false)]
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := by
  intro s hs
  unfold s5_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s5_s_2
  exact absurd hs (by simp)
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,3,4,5,6,7,8,9,11],[0,1,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,8,16,32,64,128,256,512,2048]
def s5_QM : List Nat := [1,2,1024,4096,8192,16384,32768]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 3 3 127 9 7 128 72624976668147841 9223372036854775807 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s5_P_5 : List (List Nat) := [[2,1,0]]
def s5_d_5 : List (List Nat) := decS s5_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s5_l_5 : LevelN true s5_T 5 s5_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_5 6 [1052704]) s5_cfg (LevelN_nil true s5_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 6 := lowSearch s5_B s5_l_5 (by decide +kernel)

def s6_T : Nat := 3327647950551526958
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,32]
def s6_QM : List Nat := [1,16,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s6_P_2 : List (List Nat) := []
def s6_d_2 : List (List Nat) := decS s6_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_2 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 9849522676848167088
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s7_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
def s7_Z : List SliceD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_1
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [16,32,128,2048,32768]
def s7_QM : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0x8888888888888888,0xf000f000f000f0]]
def s7_P_3 : List (List Nat) := []
def s7_d_3 : List (List Nat) := decS s7_W 2 [69612937284]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
theorem s7_n_3 : 2 = s7_d_3.length := by decide +kernel
def s7_P_4 : List (List Nat) := [[2,0,1,3]]
def s7_d_4 : List (List Nat) := decS s7_W 1 [73780]
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 2) (nx := s7_x_3) (decH s7_P_4 4 [12816]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 274713916566665946
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (1431655765,6,[2,1,4,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (858993459,6,[3,0,4,2],false) := mkSlice (w := 0) s8_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_2 : SliceProp true s8_R s8_T (2863311530,5,[4,3,2,1],true) := mkSlice (w := 1) s8_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_3 : SliceProp true s8_R s8_T (5570645,4,[1,2,4],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_4 : SliceProp true s8_R s8_T (1431633920,3,[3,2,1],true) := mkSlice (w := 16) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_5 : SliceProp true s8_R s8_T (2863267840,3,[3,2,1],true) := mkSlice (w := 17) s8_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_6 : SliceProp true s8_R s8_T (251662080,3,[0,4,1],false) := mkSlice (w := 8) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_7 : SliceProp true s8_R s8_T (2694881440,3,[1,3,4],false) := mkSlice (w := 5) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_8 : SliceProp true s8_R s8_T (202116108,3,[0,4,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_9 : SliceProp true s8_R s8_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) s8_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_10 : SliceProp true s8_R s8_T (285217024,3,[2,4],false) := mkSlice (w := 8) s8_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_11 : SliceProp true s8_R s8_T (51,3,[0,2],false) := mkSlice (w := 0) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(1431655765,6,[2,1,4,3],false),(858993459,6,[3,0,4,2],false),(2863311530,5,[4,3,2,1],true),(5570645,4,[1,2,4],false),(1431633920,3,[3,2,1],true),(2863267840,3,[3,2,1],true),(251662080,3,[0,4,1],false),(2694881440,3,[1,3,4],false),(202116108,3,[0,4,3],false),(1145324612,3,[2,4,3],false),(285217024,3,[2,4],false),(51,3,[0,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_11
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(10,[]),(8,[]),(2,[]),(5,[]),(9,[]),(3,[]),(0,[(0,0,2)]),(11,[]),(0,[]),(7,[]),(0,[(3,1,2)]),(4,[]),(2,[(0,0,1)]),(0,[(3,0,2)]),(6,[]),(2,[(2,2,3)])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,6,7,9,11,12,13,14,15,16,17,18,19,22,23,24,25],[0,2,5,8,10,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,64,128,512,2048,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def s8_QM : List Nat := [1,4,32,256,1024,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 17 17 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xffff0000ffff0000,0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffffaaaaffffaaaa,0x3333222233332222,0x3030303030303030,0xfffff0f0fffff0f0,0xff000000ff000000,0xff00aa00ff00aa,0xf0f0a0a0f0f0a0a,0xfcfcfcfcfcfcfcfc,0x3333303033333030,0xff000000ff00,0xf000f000f000f0],[0xff00f000ff00f0,0xf0f00000f0f0,0xaaaa0000aaaa,0xfafafafafafafafa,0xff0faa0aff0faa0a,0xcfcf8a8acfcf8a8a,0xf000f050f000f050,0xfc00fc00fc00fc,0xfcfc0000fcfc,0xf0f0a0a0f0f0a0a0,0xfcccfcdcfcccfcdc,0xc0c0d0d0c0c0d0d0,0xfafa0000fafa,0xffff5050ffff5050,0xfc00fc00fc00fc00,0xff00f000ff00f000],[0x3333000033330000,0xf0f00000f0f00000,0x5050505050505050,0xfff0fff0fff0fff0,0xff33ff22ff33ff22,0x33002200330022,0xffff00aaffff00aa,0x3030202030302020,0x3330333033303330,0xfff00000fff0,0xffff00f0ffff00f0,0xcc00ff00cc00ff00,0xff00aa00ff00aa00,0xffccffccffccffcc,0xffff3030ffff3030,0x3300330033003300],[0xf000f000f000f000,0xf000f000f000f00,0xf0f00000f0f0000,0xff330022ff330022,0xc8c8fafac8c8fafa,0xcfcfcececfcfcece,0xff00ff00ff00ff0,0x3333003033330030,0xf0ff0f00f0ff0f0,0xff33ff30ff33ff30,0x3330303033303030,0xee00ee00ee00ee00,0xee00ee00ee00ee,0x3232323232323232,0xdcdcdcdcdcdcdcdc,0xcccc8888cccc8888],[0xf5f5f0f0f5f5f0f0,0xa0a0f0f0a0a0f0f0,0xfffffcfcfffffcfc,52982716575792,0xbbbbaaaabbbbaaaa,0xf3f3f0f0f3f3f0f0,0xc0c0f0f0c0c0f0f0,0xff33ff00ff33ff00,0xfaaafaaafaaafaaa,0xfcccfcccfcccfccc,0xfafaaaaafafaaaaa,0xccccc0c0ccccc0c0,0xccccfcfcccccfcfc,0xafafaaaaafafaaaa,0xffaaaaaaffaaaaaa,0xfff0f0f0fff0f0f0],[0xf0f0f000f0f0f0,0xccccffccccccffcc,0xf0f0fff0f0f0fff0,0xf0f000f0f0f000f0,0xaaffaaaaaaffaaaa,0xf0fff0f0f0fff0f0,0xf000f0f0f000f0f0,0xeeeeeeeeeeeeeeee,0xffaaffaaffaaffaa,0x5500550055005500,0x5555000055550000,0xffffccccffffcccc,0xffffff00ffffff00,0xff000000ff0000]]
def s8_P_3 : List (List Nat) := []
def s8_d_3 : List (List Nat) := decS s8_W 3 [0xa04b9090645ab064,20625]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 3 = s8_d_3.length := by decide +kernel
def s8_P_4 : List (List Nat) := [[18,19,17,8,16,1]]
def s8_d_4 : List (List Nat) := decS s8_W 16 [0x510c92195130c965,0x55ba06595132a629,0x951b9306550906ca,0x9530906295509066,0x955b909025306295,0x1d92291950902291,0x90d925da0229195,0x511a01955131a055]
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 3) (nx := s8_x_3) (decH s8_P_4 12 [18774644240932]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
theorem s8_n_4 : 16 = s8_d_4.length := by decide +kernel
def s8_P_5 : List (List Nat) := [[8,4,10,1,16,13,27,17,23,24,25,30,18,19,20,21],[22,26,14,28,29,2,6,31,32,5]]
def s8_d_5 : List (List Nat) := decS s8_W 57 [0x32473a61339243a6,0x13392461302bb461,0xc92464a1324764a,0x5302f955102e9513,0x5130c92651302ea6,0x6510271965130676,0x613026296513022a,0x651302a6651306ea,0x651306ca651ba306,0x6513062955130669,0xfa5530659553090,0x1b302553020b5513,0x90269551b930265,0x6510279551304955,0x300a2596530900a2,0x9022965130cb265,0x2919653022959653,0x2195102291951302,0xd926502195955090,0x195510d921965130,0x475130499955da02,0x4951024e9f9615a0,0x44976102b4751304,0x24db581247796813,0x3024fb51304eb510,0x6a04495102449796,0x4497951304497961,0x41c510c30449610,19]
set_option maxHeartbeats 0 in
theorem s8_l_5 : LevelN true s8_T 5 s8_d_5 := levelStep_fast (nl := 16) (nx := s8_x_4) (decH s8_P_5 126 [0x39742d9323042042,0x1690159490470397,0x190914921087920,0x1910591050095869,0x303897910102302,0x9031530131028893,0xb9a9260990199960,0xe910130365029316,0xb91a902f9292903,4724655420736002]) s8_cfg s8_l_4 s8_n_4 rfl (by decide +kernel)
def s8_x_5 := toC16 s8_d_5
theorem s8_n_5 : 57 = s8_d_5.length := by decide +kernel
def s8_P_6 : List (List Nat) := [[8,10,1,4,2,3,5,6,16,12,61,15,14,11,25,43],[53,59,63,17,18,20,21,7,23,24,27,28,30,35,36,37],[38,39,40,41,44,45,46,47,49,50,51,52,9,54,58,60],[62,64,65,67,68,69,70,71,19,22,26,29,31,32,33,34],[42,48,13,55,56,57,66,72,73]]
def s8_d_6_0 : List (List Nat) := decS s8_W 44 [0x4610243c5102c245,0x13a9024771339a92,0x130244c613a92476,0x8a24713a90247a7,0xc246130243a613a9,0x49a64a1302461305,0x47713249a7613392,0x465130246651302,0x242961300a24613,0x102419513b024513,0x5513027651339026,0x65513026651306c,0x269651aa3026513,0x3028968513026513,0x30229651300a2651,0x5302595530902551,0x551302196513b025,0x2996513025510219,0x9961302799613390,0x4613028999681302,0x76130248c6137c02,1259780]
set_option maxHeartbeats 0 in
theorem s8_l_6_0 : LevelN true s8_T 6 s8_d_6_0 := levelStep_fast (nl := 57) (nx := s8_x_5) (decH s8_P_6 437 [0x6212141302525205,0x986282826424a912,0xb10214212503025b,0x43009421406472f,0xb9a9350930930202,0x5093030242425251,0x129303430d9c9103,0x428d948624261c94,0x5040208420c84212,0x9549523024050402,0x2294e91515030204,0x9139102021041531,0x1030252520733913,0x10a01f9010101010,0x81a0101c15901210,0x2c591250105022a0,0x4c13c2503a501a10,0x5a51304a1036c5c0,0x12028a104957a6a0,0x7c12aa020219a020,0x103ba101026904a2,0x591030303030ca30,0xc1e9eada15313020,0xfa135a3a10302108,0xcda696a0392b1b0b,0x3ea7a03b79020fa9,0xac1250501054b00b,0x4b7901b5020503b2,0x2a1790cc30bc125,0x250105022b51305,0x5b3030606020206,72340181461705475,36818916882]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_1 : List (List Nat) := decS s8_W 53 [0x133924614b339046,0x5a02461339248968,0x24e9615a0245139,0x1302461024e95139,0x4f961339024f979c,0x2465b13024771302,0xb7613024ac65b130,0x47713047a7613046,0x7896813247681302,0xc02461302bc51324,0xc02451302dc4613c,0x13fc0251022b451e,0xaa07b2461300d045,0x130240b61304fa51,0x248b6961b130246,0x246968130246971,0x248961310d025109,0x20d468308a246130,0x4968130244978130,0x4958130449613024,0x246830248961304,0x2479716a0245816a,0x4795810247968130,0x24613030d246102,0x40d530249b896813,0x246150d30251302,5350528747921619]
set_option maxHeartbeats 0 in
theorem s8_l_6_1 : LevelN true s8_T 6 s8_d_6_1 := levelStep_fast (nl := 57) (nx := s8_x_5) (decH s8_P_6 309 [72340172855050754,0x8910401040404141,0x1041421028907020,0x32101960410f926b,0x404100a30316b010,0x3062304193032040,0xb040401960204292,0x8b99080120401067,0x2019401050404804,0x2907077b07020121,0x9a30204108a209b,0x4019b0204dc30aa3,0x3030101690202020,0x2103191009ab1404,0x40406bb01099103,0xc46ebdbcb3031399,0x4105bba36101030e,0x32103cb100914030,0xbb12108b1301db07,0x40406030ca2303eb,0x1ab0421031910102,72356390634979589,7]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6_2 : List (List Nat) := decS s8_W 6 [0x390d024613080d45,0x2b0d5130a0d2461,0xd24613c0d024613,4877]
set_option maxHeartbeats 0 in
theorem s8_l_6_2 : LevelN true s8_T 6 s8_d_6_2 := levelStep_fast (nl := 57) (nx := s8_x_5) (decH s8_P_6 16 [0x202020105070107]) s8_cfg s8_l_5 s8_n_5 rfl (by decide +kernel)
def s8_d_6 : List (List Nat) := ((s8_d_6_0 ++ s8_d_6_1) ++ s8_d_6_2)
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := (LevelN_append (LevelN_append s8_l_6_0 s8_l_6_1) s8_l_6_2)
def s8_x_6 := toC16 s8_d_6
theorem s8_n_6 : 103 = s8_d_6.length := by decide +kernel
def s8_P_7 : List (List Nat) := [[8,1,3,4,10,9,6,2,0,15,60,12,101,68,73,19],[20,21,23,24,28,29,30,37,38,42,43,44,45,48,49,53],[54,55,56,57,61,62,63,74,75,76,77,78,86,90,91,92],[94,95,108,109,17,18,22,25,26,27,31,32,33,34,35,36],[39,40,41,46,47,50,51,52,58,59,64,65,66,67,69,70],[5,71,72,79,80,81,82,83,11,84,85,87,88,89,93,7],[96,97,98,99,100,102,103,104,105,106,107,110,111,112,113,114],[115,116,117,118,119]]
def s8_d_7_0 : List (List Nat) := decS s8_W 19 [0x3a90246130e0d246,0xd30246130249a61,0x302461302401d61f,0x6130299551302551,0x133902461302411d,0x614b302461302476,0x21d130246130246b,0x1307b246130247a6,0x130246961aa30246,318916790]
set_option maxHeartbeats 0 in
theorem s8_l_7_0 : LevelN true s8_T 7 s8_d_7_0 := levelStep_fast (nl := 103) (nx := s8_x_6) (decH s8_P_7 334 [84648862452621601,0x7969415252520301,0xa941619931db2189,0xfb2136eb20210243,0xb97525200c202121,0x12121364309731c9,0x1010101616030616,0x9405252525252520,0x3c430102c1c2820d,0x16c215c2060604c2,0xa0a09c8c27cf9e90,0xc5a4a0bc2ac3a2a1,0x18a7a06a5ecdc2c,0x10200dfc06a2aa9a,0x1e941241241b9694,0xca4010ba1919807a,0xd30d120d10d0da7,0x70d1060d50d49404,0x90d80d0101981272,0x9d91c97897910597,0xb0b09faea19808af,72340175941862065,0x594901203131ea01,0xd0dc0db0d050a0d2,0x1d6fa07991f0de0d,0xa13b010811d0650,0xd101009403b21d18,0x5b74b1a1041d1031,82489159063216]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7_1 : List (List Nat) := decS s8_W 8 [0x681302461308a246,0x6130249b61302489,0x31d1302461309024,0x302441d613024596,1]
set_option maxHeartbeats 0 in
theorem s8_l_7_1 : LevelN true s8_T 7 s8_d_7_1 := levelStep_fast (nl := 103) (nx := s8_x_6) (decH s8_P_7 152 [0x61da97050151d020,0xa3294042948b7b07,0xbca4024142419a2,0x1d81d0494871d01b,0x3938b05b4b1da1d9,0x1d1e1d014d1dc1d0,0x1323231397b302df,0x9301310905912d70,0x32930329370709b3,0x39300902bda7aa3a,0xab049b05022d2ab0,0xb52d42d4a06532d6,0x2d0862d060101016,0x2d0592d15a0682d7,16888538]) s8_cfg s8_l_6 s8_n_6 rfl (by decide +kernel)
def s8_d_7 : List (List Nat) := (s8_d_7_0 ++ s8_d_7_1)
theorem s8_l_7 : LevelN true s8_T 7 s8_d_7 := (LevelN_append s8_l_7_0 s8_l_7_1)
def s8_x_7 := toC16 s8_d_7
theorem s8_n_7 : 27 = s8_d_7.length := by decide +kernel
def s8_P_8 : List (List Nat) := [[9,0,17,18,19,20,21,22,23,24,25,26,27,28,29,30],[31,32,33,34,35,36,37,38,39,40,41,42,43]]
def s8_d_8 : List (List Nat) := decS s8_W 1 [1245765]
set_option maxHeartbeats 0 in
theorem s8_l_8 : LevelN true s8_T 8 s8_d_8 := levelStep_fast (nl := 27) (nx := s8_x_7) (decH s8_P_8 31 [0x9119098765430120,0x9998979695949392,0xa1a0af9e9d9c9b9a,930]) s8_cfg s8_l_7 s8_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 9 := lowSearch s8_B s8_l_8 (by decide +kernel)

def s9_T : Nat := 3379440136552328934
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (15,3,[0,1],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (34952,3,[2,3],false) := mkSlice (w := 3) s9_B s0_B s0_L (by decide +kernel)
def s9_Z : List SliceD := [(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(15,3,[0,1],false),(34952,3,[2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_3
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(3,[]),(1,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,5,6,7,9,10,11,13],[0,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,32,64,128,512,1024,2048,8192]
def s9_QM : List Nat := [1,8,16,256,4096,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc,0xff0cff0cff0cff0c,0xf0fcf0fcf0fcf0fc,0xa0a0a0a0a0a0a0a,0xaa00aa00aa00aa,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00]]
def s9_P_4 : List (List Nat) := []
def s9_d_4 : List (List Nat) := decS s9_W 2 [0x731055621045]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_4 0 []) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 2 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[0,2,1,3,4,5]]
def s9_d_5 : List (List Nat) := decS s9_W 8 [0x9042310095231085,0x421044231045211,0x310542310553129]
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 2) (nx := s9_x_4) (decH s9_P_5 48 [0x1010131010121010,72690981724495888,0x1035010101010101]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
theorem s9_n_5 : 8 = s9_d_5.length := by decide +kernel
def s9_P_6 : List (List Nat) := [[2,0,4,5,6,7,8,9,10,11]]
def s9_d_6 : List (List Nat) := decS s9_W 1 [143620]
set_option maxHeartbeats 0 in
theorem s9_l_6 : LevelN true s9_T 6 s9_d_6 := levelStep_fast (nl := 8) (nx := s9_x_5) (decH s9_P_6 18 [0x8071650413012010,265]) s9_cfg s9_l_5 s9_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 7 := lowSearch s9_B s9_l_6 (by decide +kernel)

def s10_T : Nat := 10995706271387654296
def s10_R : List Nat := [0,1,2]
def s10_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (240,3,[0,1],true) := mkSlice (w := 4) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(240,3,[0,1],true)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [8,16,128]
def s10_QM : List Nat := [1,2,4,32,64]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 31 3 5 32 1057 32767 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s10_P_3 : List (List Nat) := [[0]]
def s10_d_3 : List (List Nat) := decS s10_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_3 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 434041037028460038
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (15,3,[0,1],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(15,3,[0,1],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4]
def s11_QM : List Nat := [1,8,16,32,64,128]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 63 2 6 64 65 4095 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s11_P_3 : List (List Nat) := [[0]]
def s11_d_3 : List (List Nat) := decS s11_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_3 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 16922533817218558680
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s12_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (61680,4,[0,3,1],true) := mkSlice (w := 4) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (255,3,[1,2,0],false) := mkSlice (w := 0) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(13107,4,[0,3,2],false),(61680,4,[0,3,1],true),(255,3,[1,2,0],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_2
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(3,0,2)])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[3,4,6,7,9,11,13,14,15],[0,1,2,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,16,64,128,512,2048,8192,16384,32768]
def s12_QM : List Nat := [1,2,4,32,256,1024,4096]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0x3322332233223322,0xf050f050f050f050,0x5050505050505050,0xffaaffaaffaaffaa,0xaa00aa00aa00aa]]
def s12_P_3 : List (List Nat) := []
def s12_d_3 : List (List Nat) := decS s12_W 2 [90735456324]
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_3 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
theorem s12_n_3 : 2 = s12_d_3.length := by decide +kernel
def s12_P_4 : List (List Nat) := [[2,3,4,5]]
def s12_d_4 : List (List Nat) := decS s12_W 3 [0x3208571320512064,1]
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 2) (nx := s12_x_3) (decH s12_P_4 5 [197136]) s12_cfg s12_l_3 s12_n_3 rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
theorem s12_n_4 : 3 = s12_d_4.length := by decide +kernel
def s12_P_5 : List (List Nat) := [[0,2,4,1,5,6]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [78340]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decH s12_P_5 8 [273953296]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 1880844493789993498
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (51,3,[0,2],false) := mkSlice (w := 0) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(51,3,[0,2],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16]
def s13_QM : List Nat := [1,4,32,64,128]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 31 3 5 32 1057 32767 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s13_P_3 : List (List Nat) := [[0]]
def s13_d_3 : List (List Nat) := decS s13_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_3 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 7957419012188434030
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (240,3,[0,1],false) := mkSlice (w := 4) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(240,3,[0,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,8,32,64]
def s14_QM : List Nat := [1,16,128]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 4681 32767 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s14_P_3 : List (List Nat) := [[0]]
def s14_d_3 : List (List Nat) := decS s14_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_3 1 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 242012181596196044
def s15_R : List Nat := [0,1,2,3,4]
def s15_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,17,21),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (16711935,7,[1,4,0,2],false) := mkSlice (w := 0) s15_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (1431655765,6,[1,2,4,3],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (4294901760,6,[2,3,1,0],true) := mkSlice (w := 16) s15_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (2852170240,4,[1,2,4],false) := mkSlice (w := 9) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (168430090,4,[1,4,3],false) := mkSlice (w := 1) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (1347440720,3,[1,4,3],false) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (13369344,3,[0,2],false) := mkSlice (w := 18) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_7 : SliceProp true s15_R s15_T (327685,3,[1,4],false) := mkSlice (w := 0) s15_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_8 : SliceProp true s15_R s15_T (83887360,3,[1,4],false) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(16711935,7,[1,4,0,2],false),(1431655765,6,[1,2,4,3],false),(4294901760,6,[2,3,1,0],true),(2852170240,4,[1,2,4],false),(168430090,4,[1,4,3],false),(1347440720,3,[1,4,3],false),(13369344,3,[0,2],false),(327685,3,[1,4],false),(83887360,3,[1,4],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_8
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(2,0,2)]),(3,[]),(2,[(1,0,3)]),(0,[(0,1,2)]),(2,[]),(0,[(2,0,3)]),(8,[]),(1,[(0,0,2)]),(0,[(0,1,3)]),(0,[(2,1,3)]),(1,[(3,0,2)]),(1,[(3,1,2)]),(4,[]),(7,[]),(5,[]),(2,[(2,0,3),(2,2,4)]),(2,[(2,0,3)]),(6,[]),(0,[(2,1,2)]),(2,[(1,0,3),(3,1,4)]),(2,[(3,0,2)])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,6,7,10,11,14,15,16,17,19,20,22,24,25],[0,1,4,5,8,9,12,13,18,21,23,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,65536,131072,524288,1048576,4194304,16777216,33554432]
def s15_QM : List Nat := [1,2,16,32,256,512,4096,8192,262144,2097152,8388608,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 23 23 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xffff0000ffff0000,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xf0f00000f0f0000,0xf0f00000f0f00000,0xc0c0c0c0c0c0c0c,0xfa00fa00fa00fa,0xcccc0000cccc0000,0x3333000033330000,0xc0c0ccccc0c0cccc,0xfafafafafafafafa,0x5050505050505050,0x5555000055550000,0xff000000ff0000],[0xc0ccccc0c0ccccc,0xf3f30000f3f30000,0x4444444444444444,0xaaaa0000aaaa0000,0x8888cccc8888cccc,0xc0c0c0c0c0c0c0c0,0xc0c00000c0c0000,0xfcfcccccfcfccccc,0x4f4f44444f4f4444,0xff050000ff050000,0x7373000073730000,0x4040cccc4040cccc,0xc8c8ccccc8c8cccc,0xff05ff00ff05ff00,0xbbbb0000bbbb0000,0x8c8c8c8c8c8c8c8c],[0xafaf0000afaf0000,0x3f3f00003f3f0000,0x5454545454545454,0xfc00fc00fc00fc,0xf3f3f0f0f3f3f0f0,0xafafaaaaafafaaaa,0x505000005050000,0xaa000000aa0000,0x55000000550000,0xeeeeeeeeeeeeeeee,0xfcfcfcfcfcfcfcfc,0x3030303030303030]]
def s15_P_5 : List (List Nat) := [[8,21,16,14,3,19,22]]
def s15_d_5 : List (List Nat) := decS s15_W 11 [0x41092860312f956,0x2501258504121986,0x2a6034121a600a41,0x9256389125503412,0x12550313a2563612,74]
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_5 16 [0x1026520104030210]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
theorem s15_n_5 : 11 = s15_d_5.length := by decide +kernel
def s15_P_6 : List (List Nat) := [[19,8,14,16,22,18,30,31,3,24,25,26,4,23,13,27],[21,28,17,15,29,32,33,20,5]]
def s15_d_6 : List (List Nat) := decS s15_W 41 [0x312995603415a26,0x4121970339410927,0x1285033912560339,0x417a26034126a604,0x9197034109249703,0x7603124956034124,0x9603412b960341a9,0x6034159760341b95,0x5031c9256034128a,0xd960412aa503419a,0x2603894127703412,0x5760361276038941,0x4126041276960312,0x1279603e942503ba,0x3612550342795034,0x50361279603e9625,0x6034129257036279,0x6031ca2560341292,0x603125d9603125da,0x504169ea50312925,4286970]
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 11) (nx := s15_x_5) (decH s15_P_6 261 [0x259249308202020,0x1213190120902102,0x7909269139291012,0x9319921890329119,94861160307827482,94895555159991075,0x2020202020202021,0x2101010101202020,0x212343030301080,0x3030301010360304,0x2101010301010360,0x1017034214101010,0x2141010102101010,0x2303030212730304,0x2c90350102032323,0x6030339323102d91,0xe901030212170303,284754177]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
theorem s15_n_6 : 41 = s15_d_6.length := by decide +kernel
def s15_P_7 : List (List Nat) := [[8,19,14,6,0,11,3,7,16,52,13,15,42,24,25,26],[27,18,31,32,33,34,20,37,39,45,46,47,23,2,4,28],[29,30,5,35,36,38,40,41,43,44,22,9,48,12,49,50],[51,10,53,54,55,56,57,58,59,60,61,62,63]]
def s15_d_7 : List (List Nat) := decS s15_W 18 [0x34129960340b126,0x341249603394126,0x5034125960341a95,0x260341c926034159,0x2b60341276031b41,0x1960341092603412,0x6125034612603412,0x5031255034125603,266857]
set_option maxHeartbeats 0 in
theorem s15_l_7 : LevelN true s15_T 7 s15_d_7 := levelStep_fast (nl := 41) (nx := s15_x_6) (decH s15_P_7 270 [0x24643a2162012164,0x5a590202064a4921,0x10292026a0579069,0x899902028a0897a0,0xc910349a40b929a9,0x123462146aa21230,0xd9e9124d92ba1232,0xf929101ca0107203,0x151710da12141010,0xbfa139871020ea,0x11b101e921c90721,0x1010102a71a810a0,0x910199592b121010,0x1a9694b103b10123,74873973398765856,0xb1038b2100930303,0x13980200930bbab9,0x19790192105dbcb,0x930511a81f9035b9,0x9351c10cfbeb190,88994484361400601,3479195115781]) s15_cfg s15_l_6 s15_n_6 rfl (by decide +kernel)
def s15_x_7 := toC16 s15_d_7
theorem s15_n_7 : 18 = s15_d_7.length := by decide +kernel
def s15_P_8 : List (List Nat) := [[1,6,0,23,24,25,26,27,28,29,30,31,32,33,34,35],[36,37,38,39,40]]
def s15_d_8 : List (List Nat) := decS s15_W 1 [213285]
set_option maxHeartbeats 0 in
theorem s15_l_8 : LevelN true s15_T 8 s15_d_8 := levelStep_fast (nl := 18) (nx := s15_x_7) (decH s15_P_8 27 [0x2919098172065432,0x1897906915904939,194029977]) s15_cfg s15_l_7 s15_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T : Nat := 465566715463730806
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_1 : SliceProp true s16_R s16_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s16_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_s_2 : SliceProp true s16_R s16_T (15,3,[0,1],false) := mkSlice (w := 0) s16_B s0_B s0_L (by decide +kernel)
def s16_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(15,3,[0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_2
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,16,32,64,512,1024]
def s16_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s16_P_4 : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := decS s16_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_4 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
def s16_x_4 := toC16 s16_d_4
theorem s16_n_4 : 1 = s16_d_4.length := by decide +kernel
def s16_P_5 : List (List Nat) := [[0,3,1,2]]
def s16_d_5 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_l_5 : LevelN true s16_T 5 s16_d_5 := levelStep_fast (nl := 1) (nx := s16_x_4) (decH s16_P_5 4 [12816]) s16_cfg s16_l_4 s16_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T : Nat := 9404222468949967490
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (170,3,[1,2],true) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(170,3,[1,2],true)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,128]
def s17_QM : List Nat := [1,4,8,16,32,64]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 2 6 64 65 4095 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s17_P_3 : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := decS s17_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s17_P_3 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12144704658644576394
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(13107,4,[0,2,3],false)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,3,7,11,13,15],[0,2,4,5,6,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,8,128,2048,8192,32768]
def s18_QM : List Nat := [1,4,16,32,64,256,512,1024,4096,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s18_P_4 : List (List Nat) := [[0]]
def s18_d_4 : List (List Nat) := decS s18_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_4 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 16918030148870662856
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048,8192,16384,32768]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s19_P_3 : List (List Nat) := []
def s19_d_3 : List (List Nat) := decS s19_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_3 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 9852337469565601978
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := fun _ h => by cases h
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,128,2048,32768]
def s20_QM : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s20_P_3 : List (List Nat) := []
def s20_d_3 : List (List Nat) := decS s20_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 4485090715960753726
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (85,3,[1,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(85,3,[1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32]
def s21_QM : List Nat := [1,64,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 7 5 3 8 4681 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s21_P_3 : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := decS s21_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 16909542717966173058
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (4278255360,6,[1,2,4,0],true) := mkSlice (w := 8) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (16711935,5,[0,4,1,2],false) := mkSlice (w := 0) s22_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (858993459,4,[0,4,3,2],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s22_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_5 : SliceProp true s22_R s22_T (252645135,4,[0,4,3,1],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_6 : SliceProp true s22_R s22_T (21845,4,[3,1,2],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_7 : SliceProp true s22_R s22_T (2852170240,4,[1,2,4],true) := mkSlice (w := 9) s22_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_8 : SliceProp true s22_R s22_T (1426085120,4,[4,1,2],true) := mkSlice (w := 8) s22_B s21_B s21_L (by decide +kernel)
def s22_Z : List SliceD := [(4278255360,6,[1,2,4,0],true),(16711935,5,[0,4,1,2],false),(3435973836,4,[0,2,3,4],false),(858993459,4,[0,4,3,2],false),(4042322160,4,[0,1,3,4],false),(252645135,4,[0,4,3,1],false),(21845,4,[3,1,2],false),(2852170240,4,[1,2,4],true),(1426085120,4,[4,1,2],true)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_8
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(6,[]),(7,[]),(0,[(0,0,1)]),(0,[(3,0,1)]),(4,[]),(5,[]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(1,0,2)]),(0,[(1,1,2)]),(8,[]),(1,[]),(0,[(0,0,1),(1,2,4)]),(0,[(0,0,1),(1,0,1)]),(3,[]),(2,[]),(1,[(3,1,3)]),(1,[(3,1,2)])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,7,8,9,14,15,17,19,21,23,25,27,29,30,31],[0,2,3,4,5,6,10,11,12,13,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,128,256,512,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s22_QM : List Nat := [1,4,8,16,32,64,1024,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 19 19 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0x5500550055005500,0xfcfcfcfcfcfcfcfc,0xffffccccffffcccc,0xfffff0f0fffff0f0,0xffffc0c0ffffc0c0,0xc0c0c0c0c0c0c0c,0x3030303030303030,0xfcfc0000fcfc,0xf0f00000f0f0,0xcccc0000cccc],[0xffff0c0cffff0c0c,0xffff3030ffff3030]]
def s22_P_4 : List (List Nat) := []
def s22_d_4 : List (List Nat) := decS s22_W 4 [0x4951750651932065,653992989776]
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_4 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 4 = s22_d_4.length := by decide +kernel
def s22_P_5 : List (List Nat) := [[16,1,20,15,22,19,11,2,21,13,14,17,18]]
def s22_d_5 : List (List Nat) := decS s22_W 15 [0x9617320661325066,0x613206396132062,0x5051943205191432,0x1425068143506147,0x1432061432049609,0x4320614202959679,0x3206143039696891,2436]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 4) (nx := s22_x_4) (decH s22_P_5 28 [0x321950976762215,0x3439298041041803]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 15 = s22_d_5.length := by decide +kernel
def s22_P_6 : List (List Nat) := [[1,15,16,5,2,6,12,19,20,21,22,25,26,27,7,30],[32,9,33,10,3,23,24,28,29,8,31,4,18,17]]
def s22_d_6 : List (List Nat) := decS s22_W 9 [0x2061432506132065,0x396143202961473,0x2069681432061432,0x2059609143206143,323]
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 15) (nx := s22_x_5) (decH s22_P_6 125 [0x517b910401909874,0x913929510d9c9164,0x5912293185942054,0xa0f916143104e930,0x2624520406931090,0x239079232192a01a,0x3101893250992089,0x349013a791026415,0x2105a930a9231099,93074441331793]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
def s22_x_6 := toC16 s22_d_6
theorem s22_n_6 : 9 = s22_d_6.length := by decide +kernel
def s22_P_7 : List (List Nat) := [[1,2,0,19,20,21,22,23,24,25,26,27]]
def s22_d_7 : List (List Nat) := decS s22_W 1 [1323525]
set_option maxHeartbeats 0 in
theorem s22_l_7 : LevelN true s22_T 7 s22_d_7 := levelStep_fast (nl := 9) (nx := s22_x_6) (decH s22_P_7 24 [0x2765403210101010,2375536478592]) s22_cfg s22_l_6 s22_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 8 := lowSearch s22_B s22_l_7 (by decide +kernel)

def s23_T : Nat := 170576438676554334
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (13107,4,[0,3,2],false) := mkSlice (w := 0) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (255,4,[1,0,2],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s23_B s6_B s6_L (by decide +kernel)
def s23_Z : List SliceD := [(13107,4,[0,3,2],false),(255,4,[1,0,2],false),(3855,3,[0,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(1,[]),(0,[]),(1,[(1,0,2)])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,6,9],[0,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,64,512]
def s23_QM : List Nat := [1,32,128,256,1024,2048,4096,8192,16384,32768]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xcccccccccccccccc,0xa0a0a0a0a0a0a0a,0xfc00fc00fc00fc,0xfafafafafafafafa]]
def s23_P_3 : List (List Nat) := []
def s23_d_3 : List (List Nat) := decS s23_W 2 [214853300308]
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_3 0 []) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
theorem s23_n_3 : 2 = s23_d_3.length := by decide +kernel
def s23_P_4 : List (List Nat) := [[4,0,2,3,5]]
def s23_d_4 : List (List Nat) := decS s23_W 3 [0x3204124055172405,1]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 2) (nx := s23_x_3) (decH s23_P_4 6 [4399120]) s23_cfg s23_l_3 s23_n_3 rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
theorem s23_n_4 : 3 = s23_d_4.length := by decide +kernel
def s23_P_5 : List (List Nat) := [[2,1,0,4,5,6]]
def s23_d_5 : List (List Nat) := decS s23_W 1 [74756]
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 3) (nx := s23_x_4) (decH s23_P_5 8 [352404256]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 6 := lowSearch s23_B s23_l_5 (by decide +kernel)

def s24_T : Nat := 4348542719062778
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (3435973836,6,[2,0,4,3],false) := mkSlice (w := 2) s24_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (2863311530,4,[3,4,2,1],true) := mkSlice (w := 1) s24_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (50529027,3,[0,4,3],false) := mkSlice (w := 0) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (65280,3,[2,0,1],false) := mkSlice (w := 8) s24_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (1114129,3,[2,4],false) := mkSlice (w := 0) s24_B s0_B s0_L (by decide +kernel)
def s24_Z : List SliceD := [(3435973836,6,[2,0,4,3],false),(2863311530,4,[3,4,2,1],true),(50529027,3,[0,4,3],false),(65280,3,[2,0,1],false),(1114129,3,[2,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_4
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(0,[(1,0,1)]),(4,[]),(0,[(2,0,1)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(1,[]),(0,[(2,0,2),(1,1,2)]),(0,[(1,1,2),(0,3,4)]),(0,[(0,0,2),(1,3,4)]),(3,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,9,12,13,14,16,17,18,19],[0,2,8,10,11,15,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,512,4096,8192,16384,65536,131072,262144,524288]
def s24_QM : List Nat := [1,4,256,1024,2048,32768,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 16 16 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffffaaaaffffaaaa,0x8888888888888888,0xf0f00000f0f0000,0xfafafafafafafafa,0xcc00cc00cc00cc00,0xfffff0f0fffff0f0,0xfafa0000fafa,0xf0f0a0a0f0f0a0a,0xffff8888ffff8888,0xcccc0000cccc,0xf0f00000f0f0],[0xaaaa0000aaaa,0xfff0ff00fff0ff00,0xffffcc00ffffcc00,0xcccc8888cccc8888,0xff00aa00ff00aa00,0xf0fff0f0f0fff0f0,0xf0f00000f0f00000,0x5050505050505050,0xff00aa00ff00aa,0xfff0fff0fff0fff0,0xff000000ff0000,0xff008800ff0088,0x8f8f88888f8f8888,0x33ff22aa33ff22aa,0xff50ff50ff50ff50,0xffff5050ffff5050],[0xf0f0a0a0f0f0a0a0,0xf5f5f0f0f5f5f0f0,0xaafaaafaaafaaafa,0xfafaaaaafafaaaaa,0xafafaaaaafafaaaa,0xf0f0f000f0f0f00,0xaaffaaaaaaffaaaa,0x5555000055550000,0xf000f000f000f0,0xffffff00ffffff00]]
def s24_P_3 : List (List Nat) := []
def s24_d_3 : List (List Nat) := decS s24_W 2 [676376895165076]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_3 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 2 = s24_d_3.length := by decide +kernel
def s24_P_4 : List (List Nat) := [[3,17,15,1,16]]
def s24_d_4 : List (List Nat) := decS s24_W 13 [0x5490142a54902815,0x6395021629502867,0x89834502143a5021,0xa599521423472950,0x395021a939550214,0xc9109450b913]
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 2) (nx := s24_x_3) (decH s24_P_4 14 [565157886693443]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 13 = s24_d_4.length := by decide +kernel
def s24_P_5 : List (List Nat) := [[3,15,11,5,1,18,16,19,20,22,23,24,26,27,28,17],[21,25,12,13,14]]
def s24_d_5 : List (List Nat) := decS s24_W 37 [0x1650281654902145,0x1467619021466502,0x283476028d934602,0x5a1345021342960,0x234e9766a021346,0x50134f9502134396,0xa955021595502109,0x3696195021365021,0x339650217a365021,0x13f9550b91355021,0x6979619021379650,0x2145028a13460213,0x1094600a10945990,0x4596010941a51902,0xa13502139a519021,0x213ba5089134502a,0x213da502134ca60,46732102]
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 13) (nx := s24_x_4) (decH s24_P_5 123 [0x7254602690430306,0x9045027902082030,0x1030211927031950,72340756979843368,0x3999039203010301,0x10101492020a9049,0x1010140102910102,0x1212101590101010,0x5912121409b94]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
def s24_x_5 := toC16 s24_d_5
theorem s24_n_5 : 37 = s24_d_5.length := by decide +kernel
def s24_P_6 : List (List Nat) := [[3,15,1,11,5,8,17,18,19,20,21,22,26,29,30,32],[33,38,39,42,43,44,45,7,9,10,16,2,23,24,25,4],[27,28,31,34,35,36,37,6,40,41,46,47,48,49,50,51],[52]]
def s24_d_6 : List (List Nat) := decS s24_W 17 [0xe960281346021465,0x2135502134602134,0x2134ea6021379550,0x6021459502109450,0x602134fa600a2134,0x619021346021d934,0x4602134760213469,584122632962579]
set_option maxHeartbeats 0 in
theorem s24_l_6 : LevelN true s24_T 6 s24_d_6 := levelStep_fast (nl := 37) (nx := s24_x_5) (decH s24_P_6 236 [0x30303600982761a0,0x3043a31291902a04,0x9206a030315a34a0,0x3240401030304703,0x109a5949408a307a,0x3ca01ba3aa796910,0x14998910ea040da1,0xa90b4901302fa104,0x1d925904c901b92,0x421b01010141a901,0x102b130e92101010,0x103b12101e911920,0x95b9303089695812,81119837863154205,0x1212f929979f9252,0xa09151010a014b3,90354571349670185,83229749248285458,116993]) s24_cfg s24_l_5 s24_n_5 rfl (by decide +kernel)
def s24_x_6 := toC16 s24_d_6
theorem s24_n_6 : 17 = s24_d_6.length := by decide +kernel
def s24_P_7 : List (List Nat) := [[0,3,16,17,18,19,20,21,22,23,24,25,26,27,28,29],[30,31,32]]
def s24_d_7 : List (List Nat) := decS s24_W 1 [136005]
set_option maxHeartbeats 0 in
theorem s24_l_7 : LevelN true s24_T 7 s24_d_7 := levelStep_fast (nl := 17) (nx := s24_x_6) (decH s24_P_7 21 [0x9119090876543120,0x998979695949392]) s24_cfg s24_l_6 s24_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 8 := lowSearch s24_B s24_l_7 (by decide +kernel)

def s25_T : Nat := 791507411356352460
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,18,22),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (1431655765,6,[2,1,3,4],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (983055,4,[0,1,4],false) := mkSlice (w := 0) s25_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (84215045,4,[1,3,4],false) := mkSlice (w := 0) s25_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (1347440720,4,[1,3,4],false) := mkSlice (w := 4) s25_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (3435921408,3,[0,2,3],false) := mkSlice (w := 18) s25_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (538976288,3,[3,4],false) := mkSlice (w := 5) s25_B s0_B s0_L (by decide +kernel)
def s25_Z : List SliceD := [(1431655765,6,[2,1,3,4],false),(983055,4,[0,1,4],false),(84215045,4,[1,3,4],false),(1347440720,4,[1,3,4],false),(3435921408,3,[0,2,3],false),(538976288,3,[3,4],false)]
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
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(3,[]),(2,[]),(0,[(1,1,2)]),(0,[(2,1,2)]),(5,[]),(0,[(3,2,3)]),(1,[(3,0,2)]),(4,[]),(1,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,14,15,16,17,19,20,21,22,23,25,27],[0,1,4,5,18,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def s25_QM : List Nat := [1,2,16,32,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 10 10 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xffff0000ffff0000,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xffccffccffccffcc,0x5555000055550000,0xff000000ff0000,0xf0f00000f0f0000,0xf0f00000f0f00000,0x5544554455445544,0xf0c0f0c0f0c0f0c,0xff00cc00ff00cc,0xff33ff00ff33ff00,0xfafafafafafafafa,0xcc00cc00cc00cc],[0xffffccccffffcccc,0x3333000033330000,0xffffff00ffffff00]]
def s25_P_5 : List (List Nat) := [[8,5,7,9,3,2]]
def s25_d_5 : List (List Nat) := decS s25_W 10 [0x6760109465051265,0x1329505121950124,0x9605237505138505,0x7604912436012433,5176]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_5 37 [0x1012021250102401,0x3130103010101010,4112]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 10 = s25_d_5.length := by decide +kernel
def s25_P_6 : List (List Nat) := [[5,8,9,3,2,10,11,12,15,16,19,6,7,13,14,4],[17,18,1]]
def s25_d_6 : List (List Nat) := decS s25_W 11 [0x4360124650159245,0x1236950512350512,0x1243896790124360,0x3601438501094350,20080961847588]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 10) (nx := s25_x_5) (decH s25_P_6 120 [0x1396504020402020,0x4932101021010307,0x690201092085925,0x210101031010202,0x4101028910107912,0x1912809940202126,0x1201212010131312,0x9217292120102912,135568]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 11 = s25_d_6.length := by decide +kernel
def s25_P_7 : List (List Nat) := [[5,9,0,10,11,12,13,14,15,16,17,18,19,20]]
def s25_d_7 : List (List Nat) := decS s25_W 1 [74805]
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 11) (nx := s25_x_6) (decH s25_P_7 20 [0x191098017650432,19655633153]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 16909544908399494528
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3435973836,6,[0,2,3,4],false) := mkSlice (w := 2) s26_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_1 : SliceProp true s26_R s26_T (4278255360,6,[0,4,2,1],true) := mkSlice (w := 8) s26_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_2 : SliceProp true s26_R s26_T (65535,5,[1,2,3,0],false) := mkSlice (w := 0) s26_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_3 : SliceProp true s26_R s26_T (4042322160,4,[0,1,3,4],false) := mkSlice (w := 4) s26_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_4 : SliceProp true s26_R s26_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) s26_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_s_5 : SliceProp true s26_R s26_T (1426085120,3,[4,2,1],true) := mkSlice (w := 8) s26_B s6_B s6_L (by decide +kernel)
def s26_Z : List SliceD := [(3435973836,6,[0,2,3,4],false),(4278255360,6,[0,4,2,1],true),(65535,5,[1,2,3,0],false),(4042322160,4,[0,1,3,4],false),(50529027,4,[0,4,3],false),(1426085120,3,[4,2,1],true)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_5
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(4,[]),(2,[]),(5,[]),(2,[(2,2,3)]),(1,[(1,0,1)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(1,[(0,2,3)]),(1,[(1,1,2)]),(0,[(3,0,2)]),(3,[]),(1,[(0,2,3),(1,0,2)]),(1,[(3,0,2)]),(1,[(3,0,1)]),(4,[(3,0,2)]),(0,[(2,0,3),(2,2,4)]),(1,[(0,2,3),(1,1,2)]),(2,[(0,0,1)]),(1,[(3,0,2),(0,2,3)])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[7,8,10,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,3,4,5,6,9,11,12,13,16,18,20,22,24,26,28])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [128,256,1024,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def s26_QM : List Nat := [1,2,4,8,16,32,64,512,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 22 22 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xffff0000ffff0000,0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xcccccccccccccccc,0xff00ff00ff00ff00,0xc0c0c0c0c0c0c0c0,0x5500550055005500,0xfffff0f0fffff0f0,0x5555505055555050,0xfafafafafafafafa,0xaaaa0000aaaa,0xffffaaaaffffaaaa,0xfafa0000fafa,0x500050005000500,0xff005500ff005500,0xf500f500f500f500],[0xffff0a0affff0a0a,93458488382720,0xa0a0a0a0a0a0a0a]]
def s26_P_3 : List (List Nat) := []
def s26_d_3 : List (List Nat) := decS s26_W 1 [22628]
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_3 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
theorem s26_n_3 : 1 = s26_d_3.length := by decide +kernel
def s26_P_4 : List (List Nat) := [[22,21,17]]
def s26_d_4 : List (List Nat) := decS s26_W 8 [0x9504513950095165,0x2386570516505164,0x5745119505925150,17688]
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 1) (nx := s26_x_3) (decH s26_P_4 5 [8193]) s26_cfg s26_l_3 s26_n_3 rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
theorem s26_n_4 : 8 = s26_d_4.length := by decide +kernel
def s26_P_5 : List (List Nat) := [[3,13,17,22,12,5,25,28,14,23,24,10,26,27,19,29],[15,16,18,20]]
def s26_d_5 : List (List Nat) := decS s26_W 16 [0x6040951500923166,0x1606923150423139,0x9602316496790423,0x6529023166023168,0x4251670231660251,0x2511960592315290,0x7045157423119604,4338054]
set_option maxHeartbeats 0 in
theorem s26_l_5 : LevelN true s26_T 5 s26_d_5 := levelStep_fast (nl := 8) (nx := s26_x_4) (decH s26_P_5 54 [0x5090918010380423,0x6319229891924791,0x9019949501426395,0x6917a9659707492,1765344657]) s26_cfg s26_l_4 s26_n_4 rfl (by decide +kernel)
def s26_x_5 := toC16 s26_d_5
theorem s26_n_5 : 16 = s26_d_5.length := by decide +kernel
def s26_P_6 : List (List Nat) := [[3,5,13,4,12,10,17,6,2,22,23,29,30,31,7,32],[34,35,36,11,24,25,26,27,28,8,33,9,20,37]]
def s26_d_6 : List (List Nat) := decS s26_W 7 [0x423199604092316,0x9629042316023165,0x2316042515042311,1796]
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 16) (nx := s26_x_5) (decH s26_P_6 109 [0x2380242190098020,0x1013d9c9152041b9,0x914f917e9164510,0x2959749639472916,0x415920200a69313,0x892a793131a15102,0x5079693a39519013,0xa2189349a9025990,0xa92020429904]) s26_cfg s26_l_5 s26_n_5 rfl (by decide +kernel)
def s26_x_6 := toC16 s26_d_6
theorem s26_n_6 : 7 = s26_d_6.length := by decide +kernel
def s26_P_7 : List (List Nat) := [[1,0,3,4,22,23,24,25,26,27,28]]
def s26_d_7 : List (List Nat) := decS s26_W 1 [271125]
set_option maxHeartbeats 0 in
theorem s26_l_7 : LevelN true s26_T 7 s26_d_7 := levelStep_fast (nl := 7) (nx := s26_x_6) (decH s26_P_7 16 [0x1920091873605421,3]) s26_cfg s26_l_6 s26_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 8 := lowSearch s26_B s26_l_7 (by decide +kernel)

def s27_T : Nat := 215613122155512574
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(13107,3,[0,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,512]
def s27_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s27_P_3 : List (List Nat) := [[0]]
def s27_d_3 : List (List Nat) := decS s27_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_3 1 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 264027556895392682
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s28_B s6_B s6_L (by decide +kernel)
def s28_Z : List SliceD := [(13107,3,[0,3,2],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,32,128,256,512]
def s28_QM : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P_3 : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := decS s28_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_3 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 2871898602615802
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (252645135,4,[0,1,4,3],false) := mkSlice (w := 0) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s29_B s6_B s6_L (by decide +kernel)
def s29_Z : List SliceD := [(858993459,4,[0,2,3,4],false),(252645135,4,[0,1,4,3],false),(13369548,3,[0,2,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(2,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,3,4,5,6,7,8,9,12,13,17,19],[0,2,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,8,16,32,64,128,256,512,4096,8192,131072,524288]
def s29_QM : List Nat := [1,4,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 3 3 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s29_P_5 : List (List Nat) := [[2,0,1]]
def s29_d_5 : List (List Nat) := decS s29_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_5 4 [513]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def stop_T : Nat := 24056434165349564
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,6,14),(4,6,22),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,9,[2,4,1,0,5],false) := mkSlice (w := 0) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1085102592571150095,9,[3,1,4,0,5],false) := mkSlice (w := 0) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (14757395258967641292,8,[5,3,4,2,0],true) := mkSlice (w := 2) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,3,1,4,5],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (281470681808895,8,[3,2,0,5,1],false) := mkSlice (w := 0) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (17361641481138401520,8,[4,5,0,1,3],true) := mkSlice (w := 4) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[1,0,2,5,3],false) := mkSlice (w := 16) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (361700864190383365,7,[1,5,3,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (1431655765,7,[1,2,3,4],false) := mkSlice (w := 0) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (13889313184910721216,6,[3,4,0,5],false) := mkSlice (w := 6) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (1085102592318504960,6,[4,0,1,3],true) := mkSlice (w := 32) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (4222189076152335,6,[1,4,5,0],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (1095216660735,6,[0,2,5,1],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (17361641477096079360,6,[4,0,1,3],true) := mkSlice (w := 36) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12249977906276641280,6,[1,2,5,4],false) := mkSlice (w := 9) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (67555025218437360,5,[5,0,1,4],true) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (14757170082422194176,4,[3,5,0,2],true) := mkSlice (w := 18) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (11574427654092267680,4,[4,5,1,3],true) := mkSlice (w := 5) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (14699973487531969536,4,[4,5,0,2],true) := mkSlice (w := 10) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (13889313181676863488,4,[3,4,0],false) := mkSlice (w := 38) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (1426085120,3,[1,2,4],false) := mkSlice (w := 8) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2852170240,3,[1,2,4],false) := mkSlice (w := 9) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (14355223815585792,3,[2,5,0],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (211930866303168,3,[3,0,5],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (2863267840,3,[1,2,3],false) := mkSlice (w := 17) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1431633920,3,[1,2,3],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (9570295239278626,3,[2,5,4],false) := mkSlice (w := 1) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (54044020174749888,3,[4,0,5],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (4222124651642880,3,[1,5,0],false) := mkSlice (w := 16) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (1077952576,3,[3,4],false) := mkSlice (w := 6) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (289360691284934656,3,[3,4],false) := mkSlice (w := 34) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (85,3,[1,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (10995116280320,3,[1,5],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (42949672970,3,[1,5],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (21474836485,3,[1,5],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(71777214294589695,9,[2,4,1,0,5],false),(1085102592571150095,9,[3,1,4,0,5],false),(14757395258967641292,8,[5,3,4,2,0],true),(12297829382473034410,8,[2,3,1,4,5],false),(281470681808895,8,[3,2,0,5,1],false),(17361641481138401520,8,[4,5,0,1,3],true),(18446462603027742720,6,[1,0,2,5,3],false),(361700864190383365,7,[1,5,3,4],false),(1431655765,7,[1,2,3,4],false),(13889313184910721216,6,[3,4,0,5],false),(1085102592318504960,6,[4,0,1,3],true),(4222189076152335,6,[1,4,5,0],false),(1095216660735,6,[0,2,5,1],false),(17361641477096079360,6,[4,0,1,3],true),(12249977906276641280,6,[1,2,5,4],false),(67555025218437360,5,[5,0,1,4],true),(14757170082422194176,4,[3,5,0,2],true),(11574427654092267680,4,[4,5,1,3],true),(14699973487531969536,4,[4,5,0,2],true),(13889313181676863488,4,[3,4,0],false),(1426085120,3,[1,2,4],false),(2852170240,3,[1,2,4],false),(14355223815585792,3,[2,5,0],false),(211930866303168,3,[3,0,5],false),(2863267840,3,[1,2,3],false),(1431633920,3,[1,2,3],false),(9570295239278626,3,[2,5,4],false),(54044020174749888,3,[4,0,5],false),(4222124651642880,3,[1,5,0],false),(1077952576,3,[3,4],false),(289360691284934656,3,[3,4],false),(85,3,[1,2],false),(10995116280320,3,[1,5],false),(42949672970,3,[1,5],false),(21474836485,3,[1,5],false)]
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(0,[(0,2,3)]),(0,[(1,0,3)]),(13,[]),(0,[(2,3,4)]),(1,[(3,1,4)]),(4,[]),(1,[(3,0,1)]),(2,[]),(8,[(2,0,3)]),(0,[(3,1,2)]),(12,[]),(0,[(1,2,3)]),(0,[(1,2,3),(3,1,5)]),(0,[(1,2,3),(3,4,5)]),(0,[(1,0,4)]),(0,[(3,2,3)]),(0,[(2,2,3)]),(30,[]),(0,[(3,0,2)]),(0,[(2,2,4)]),(14,[(2,0,2)]),(0,[(3,0,3)]),(0,[(3,1,3)]),(0,[(0,3,4)]),(0,[(1,0,2)]),(34,[]),(0,[(1,2,4)]),(0,[(1,1,3)]),(0,[(1,1,2)]),(1,[(1,0,1)]),(1,[(1,1,2)]),(1,[(3,1,2)]),(0,[(1,3,4)]),(0,[(2,3,4),(2,2,5)]),(1,[]),(0,[(3,3,4),(2,2,5)]),(0,[(3,3,4),(1,0,5)]),(5,[]),(0,[(3,3,4)]),(0,[(3,0,2),(1,1,5)]),(0,[(1,1,4)]),(0,[(0,2,4)]),(0,[(3,2,4)]),(0,[(3,0,4)]),(11,[]),(0,[(2,2,4),(1,1,2)]),(0,[(2,0,4),(1,1,2)]),(0,[(3,1,4)]),(0,[(1,1,2),(3,4,5)]),(0,[(2,2,4),(3,1,2)]),(19,[]),(0,[(1,2,4),(3,3,5)]),(0,[(2,0,4),(1,2,4)]),(0,[(2,2,4),(1,1,5)]),(1,[(3,1,4),(1,2,5)]),(0,[(1,0,1)]),(1,[(0,1,4)]),(1,[(3,0,4)]),(1,[(0,2,4)]),(1,[(3,2,4)]),(8,[(0,1,2)]),(8,[(0,1,3)]),(0,[(3,0,4),(2,2,5)]),(1,[(0,2,4),(1,1,5)]),(1,[(0,2,4),(2,1,5)]),(0,[(3,1,4),(2,2,5)]),(0,[(3,1,4),(1,0,5)]),(2,[(1,1,4)]),(6,[]),(7,[]),(3,[(1,2,3)]),(8,[]),(0,[(1,1,2),(0,3,5)]),(8,[(2,0,2)]),(2,[(1,2,4)]),(7,[(2,0,2)]),(4,[(0,2,4)]),(4,[(3,0,4)]),(14,[]),(1,[(3,0,2),(2,1,5)]),(2,[(3,1,2)]),(0,[(1,2,3),(1,0,4)]),(0,[(2,0,4)]),(2,[(3,0,3)]),(0,[(1,0,4),(1,2,3),(3,1,6)]),(0,[(1,0,4),(1,2,3),(3,4,6)]),(0,[(0,3,4),(2,2,3)]),(0,[(2,2,3),(1,0,4)]),(4,[(3,2,4)]),(3,[(2,2,3)]),(3,[(1,0,4)]),(3,[(2,0,4)]),(0,[(1,1,2),(3,3,5)]),(0,[(2,2,3),(1,4,5)]),(0,[(1,0,4),(2,2,3),(1,4,6)]),(0,[(2,2,3),(1,4,5),(3,1,6)]),(0,[(2,2,3),(1,0,4),(3,5,6)]),(0,[(2,2,3),(1,0,4),(3,1,6)]),(0,[(1,0,4),(0,1,5)]),(3,[(1,3,4)]),(0,[(0,3,4),(2,2,5)]),(0,[(3,1,2),(1,0,2)]),(4,[(1,1,4)]),(3,[(1,0,2)]),(5,[(1,2,4)]),(0,[(1,0,2),(3,4,5)]),(3,[(1,0,2),(3,4,5)]),(3,[(3,0,2)]),(3,[(3,0,2),(1,3,5)]),(0,[(3,0,2),(1,4,5)]),(3,[(3,0,2),(1,4,5)]),(0,[(3,1,2),(3,0,2)]),(4,[(3,1,4)]),(4,[(1,3,4)]),(4,[(3,3,4)]),(4,[(2,1,3)]),(4,[(1,0,2)]),(0,[(1,2,4),(3,1,5)]),(0,[(1,0,4),(0,2,5)]),(1,[(1,0,3),(0,4,5)]),(7,[(2,1,3)]),(8,[(2,1,2)]),(8,[(2,1,3)]),(5,[(1,0,2)]),(0,[(3,0,2),(1,1,2)]),(3,[(2,2,4)]),(22,[]),(3,[(0,1,3)]),(14,[(1,0,2)]),(2,[(2,2,4)]),(26,[]),(5,[(2,0,2)]),(3,[(1,2,4)]),(0,[(0,3,4),(1,0,5)]),(0,[(0,3,4),(1,2,5)]),(1,[(1,1,2),(3,0,5)]),(1,[(3,3,4)]),(5,[(0,1,2)]),(0,[(0,3,4),(1,0,4),(3,3,6)]),(5,[(0,1,2),(1,0,4)]),(3,[(0,2,4)]),(0,[(2,3,4),(1,1,5)]),(0,[(2,3,4),(1,2,5)]),(21,[]),(0,[(2,3,4),(1,0,4)]),(1,[(0,1,2)]),(1,[(2,1,2)]),(0,[(2,3,4),(1,0,4),(3,3,6)]),(28,[]),(2,[(1,1,2)]),(33,[]),(0,[(3,1,2),(1,0,2),(3,4,6)]),(5,[(1,0,4)]),(5,[(2,0,4)]),(0,[(1,0,2),(3,1,5)]),(16,[]),(0,[(1,1,2),(3,0,2),(1,4,6)]),(0,[(3,1,2),(3,0,2),(1,4,6)]),(0,[(1,1,2),(1,0,4)]),(2,[(3,0,3),(2,1,2)]),(2,[(3,0,3),(1,1,2)]),(0,[(1,2,4),(0,3,5)]),(0,[(3,2,4),(1,0,5)]),(0,[(3,1,2),(1,2,4)]),(0,[(2,0,4),(3,1,2)]),(0,[(0,2,4),(1,0,5)]),(0,[(2,2,4),(1,0,4)]),(0,[(2,2,4),(2,0,4)]),(1,[(3,0,1),(2,4,5)]),(0,[(1,0,4),(0,3,5)]),(1,[(3,2,4),(3,0,1)]),(4,[(1,1,3),(3,2,5)]),(0,[(1,0,4),(3,3,5)]),(1,[(0,1,2),(2,4,5)]),(1,[(3,2,4),(0,1,2)]),(1,[(1,1,2),(3,3,5)]),(0,[(1,0,4),(1,1,2),(3,4,6)]),(4,[(3,3,4),(1,1,3)]),(0,[(1,1,2),(1,4,5)]),(0,[(3,1,2),(3,4,5)]),(25,[]),(13,[(3,0,2)]),(0,[(3,1,2),(1,4,5)]),(1,[(2,1,2),(3,3,4)]),(1,[(2,1,2),(3,0,4)]),(1,[(2,1,2),(3,2,4)]),(0,[(1,0,4),(1,2,4),(3,3,6)]),(0,[(1,2,4),(1,0,4)]),(0,[(1,0,4),(1,2,4),(3,1,6)]),(0,[(2,0,4),(1,2,4),(3,1,6)]),(1,[(1,0,2)]),(10,[(1,0,3)]),(1,[(3,0,2)]),(13,[(2,0,3),(2,2,4)]),(1,[(0,1,4),(1,0,2)]),(1,[(3,0,2),(0,1,4)]),(1,[(3,2,4),(1,0,2)]),(1,[(3,2,4),(3,0,2)]),(1,[(3,0,4),(2,1,5)]),(10,[(3,0,3)]),(10,[(0,0,3)]),(1,[(3,2,4),(2,1,5)]),(1,[(3,2,4),(1,0,5)]),(1,[(3,2,4),(0,1,5)]),(1,[(3,2,4),(3,0,5)]),(0,[(1,0,4),(3,3,5),(2,2,6)]),(0,[(1,0,4),(3,3,5),(1,4,6)]),(8,[(2,1,2),(1,3,4)]),(0,[(1,0,4),(3,1,5),(2,2,6)]),(0,[(1,0,4),(3,1,5),(1,3,6)]),(0,[(0,2,3),(1,1,5)]),(7,[(2,0,3)]),(0,[(1,0,4),(1,1,2),(3,3,6)]),(0,[(0,3,4),(2,2,3),(1,0,4)]),(0,[(0,3,4),(1,0,4),(2,2,3),(2,6,7)]),(3,[(1,0,4),(0,1,5)]),(3,[(1,0,4),(0,3,5)]),(3,[(1,0,4),(3,3,5)]),(0,[(2,2,3),(0,3,4),(1,0,4),(3,1,7)]),(10,[]),(5,[(3,0,3),(0,1,2),(1,2,4)]),(5,[(0,1,2),(1,2,4)]),(0,[(2,3,4),(1,0,4),(0,2,6)]),(0,[(0,3,4),(1,0,4),(0,2,6)]),(3,[(1,0,4),(0,2,5)]),(3,[(1,0,4),(3,2,5)]),(0,[(0,3,4),(1,0,4)]),(0,[(0,3,4),(1,0,4),(3,1,6)]),(5,[(3,0,3),(1,2,4)]),(4,[(1,1,4),(3,3,5)]),(5,[(2,0,4),(1,2,4)]),(5,[(1,2,4),(3,0,5)]),(4,[(3,1,4),(1,3,5)]),(18,[]),(31,[]),(15,[]),(4,[(1,1,3),(3,0,5)]),(8,[(2,1,3),(1,2,4)]),(5,[(3,0,3),(0,1,2),(1,0,2)]),(5,[(0,1,2),(1,0,2)]),(5,[(3,0,3),(1,0,2)]),(5,[(1,0,2),(3,4,5)]),(5,[(2,0,2),(2,3,5)]),(23,[]),(5,[(2,0,2),(1,4,5)]),(0,[(0,3,4),(1,0,4),(3,3,6),(2,2,7)]),(5,[(0,1,2),(2,0,4),(2,3,6)]),(5,[(0,1,2),(2,0,4)]),(0,[(2,3,4),(1,0,4),(3,1,6)]),(1,[(2,1,2),(2,4,5)]),(2,[(2,1,2)]),(5,[(3,0,3),(1,0,4)]),(5,[(2,0,4),(2,3,5)]),(1,[(3,2,4),(3,0,1),(1,5,6)]),(9,[]),(0,[(1,0,4),(3,3,5),(3,2,5)]),(4,[(1,1,3)]),(4,[(3,0,4),(1,1,3)]),(0,[(3,1,2),(1,0,4)]),(5,[(3,0,3)]),(0,[(1,0,4),(3,3,5),(3,1,2),(2,5,7)]),(20,[]),(2,[(3,0,3),(3,1,2)]),(10,[(2,0,3),(2,2,4)]),(1,[(3,0,2),(2,1,5),(2,4,6)]),(1,[(3,0,2),(2,4,5),(2,1,6)]),(10,[(0,0,3),(2,2,4)]),(1,[(3,2,4),(3,0,5),(2,1,6)]),(0,[(1,0,4),(3,3,5),(2,2,6),(1,1,7)]),(1,[(3,0,2),(2,4,5)]),(10,[(2,0,3)]),(0,[(1,0,4),(3,1,5)]),(10,[(0,0,3),(1,1,4)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,0,4),(3,1,5),(3,3,6)]),(29,[]),(24,[]),(15,[(0,0,1)]),(32,[]),(5,[(0,1,2),(2,0,4),(1,2,4)]),(5,[(0,1,2),(1,2,4),(3,0,6)]),(17,[]),(5,[(3,0,3),(1,2,4),(3,0,6)]),(10,[(3,0,2)]),(5,[(0,1,2),(1,0,2),(3,4,6)]),(14,[(1,1,2),(3,3,4)]),(0,[(0,3,4),(1,0,4),(3,1,6),(3,2,6)]),(5,[(3,0,3),(0,1,2),(3,2,5)]),(5,[(3,0,3),(0,1,2)]),(0,[(0,3,4),(1,0,4),(3,3,6),(2,2,7),(1,1,8)]),(0,[(1,0,4),(0,3,4),(3,2,5)]),(0,[(0,3,4),(1,0,4),(3,1,6),(3,3,7)]),(0,[(2,3,4),(1,0,4),(3,1,6),(3,2,6)]),(15,[(3,0,1)]),(0,[(2,3,4),(1,0,4),(3,2,6)]),(0,[(1,0,4),(3,1,5),(3,1,2),(2,5,7)]),(14,[(1,1,2)]),(0,[(1,0,4),(3,1,5),(3,2,5)]),(27,[]),(9,[(1,0,1)]),(15,[(2,2,3)]),(5,[(3,0,3),(3,2,5)]),(5,[(3,0,3),(3,4,5)]),(0,[(1,0,4),(3,1,2),(2,5,6)]),(5,[(3,0,3),(0,1,2),(1,2,4),(3,0,7)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[2,3,4,5,7,10,11,12,13,14,15,18,19,20,21,22,23,26,27,32,33,36,37,40,41,42,44,45,46,48,50,52,54],[0,1,6,8,9,16,17,24,25,28,29,30,31,34,35,38,39,43,47,49,51,53,55,56,57,58,59,60,61,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,16,32,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,67108864,134217728,4294967296,8589934592,68719476736,137438953472,1099511627776,2199023255552,4398046511104,17592186044416,35184372088832,70368744177664,281474976710656,1125899906842624,4503599627370496,18014398509481984]
def stop_QM : List Nat := [1,2,64,256,512,65536,131072,16777216,33554432,268435456,536870912,1073741824,2147483648,17179869184,34359738368,274877906944,549755813888,8796093022208,140737488355328,562949953421312,2251799813685248,9007199254740992,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 307 307 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xcccccccccccccccc,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xfffffffff0f0f0f0,0xcccc0000cccc,0xaaaaaaaa00000000,0xffff0000f0f0,0xff00ff00f000f0,0xcc00cc00cc00cc,0xffaaffaaffaaffaa,2863311530,4042322160,3435973836],[0xff000000ff0000,0xffff3333f0f03030,0xffffff00ffffff00,0xffff0000f0f00000,0xffffaaaaffffaaaa,0xcccc0000cccc0000,0xffffccccffffcccc,0xc0c0c0c0c0c0c0c,0xcc00cccccc00cccc,0xff00ffccff00ffcc,0x4444444444444444,0xcccc0000cccc0c0c,0xffaa0000ffaa,0xffff00ccffff00cc,0x5555555550505050,876173328588],[0xcccc0c0ccccc,0xffffffff0c0c0c0c,0xfcfcfcfcfcfcfcfc,0xffffffffcccccccc,0x3333333330303030,75058848482372,0xff33ff33f030f030,0xccccccccc0c0c0c0,0xffffffffffff0000,0xffffffff0000cccc,0xffff00000000,0xcccccccc00000000,0xcc00cc00cc0ccc0c,0xffaaffaaff00ff00,4244438268,0xff00cc00ff00cc],[0xaaaaaaaaa0a0a0a0,0xff00ffffff00fff0,0xff00aa00ff00aa,0x8888cccc8888cccc,0xcccc8888cccc8888,0xff000000f0,0x5555000055550000,0xcc88cc88cc88cc88,0xff00fffff000f0f0,0xffffffffff00ff00,0xffccffccffccffcc,0xff00ff00f000f000,0x44444444cccccccc,0x3333000033330000,0xff55ff00ff55ff00,0xcccc0000c0c0],[0xaaaaeeeeaaaaeeee,0xcccccccccccc,0x8888888888888888,0xff00ff00000000,93823560601680,0xffff333300000000,0xaa00aa00aa00aa,0xffffffff00cc00cc,0xcccccc00cccccc0c,0x55555555f0f0f0f0,0xffff0c0cffff0c0c,0xffff0000ffffcccc,0x5555555500000000,0xff000000ff0f0000,0xffff4444ffff4444,0xffcc0000ffcc],[0xcccccc00cccccc00,0xfcfcfcfcf0f0f0f0,52428,0xaaaa0000aaaa,0xf0f0f0f00000000,0xfffff0f0fffff0f0,0xffff0055f0f00050,0xffff00ffffff00f0,0xffff000000000000,0xcc88cc88cc8ccc8c,0x55005500500050,0xff0aff0aff0aff0a,4294954188,0xffccff00ffccff00,0xcccc0000cccccccc,0xffff0000ff00],[0xfcfc0000fcfc,0xff00ffaaff00ffaa,0xcccccccc44444444,4294901760,0xcccccccccccc0000,0xffffaaaaf0f0a0a0,0xccffff00ccf0fc,0x3333ffff3030f0f0,75058915853380,0xfafafafaf0f0f0f0,0xcccc8888cccc8c8c,0x888888888c8c8c8c,0xffffff33fffff030,0xffffff00f0f0f000,0xffffaaaaffff0000,0xa0a0a0a0a0a0a0a],[0xff00ff00ff0000,0xcc00cc00cccccccc,0xfff0fff0fff0fff0,0xf0f00000f0f0000,0xffff0055ffff0050,0xcccc0044cccc0044,0xcc00cc44cc00cc44,0xff004400ff0044,0x55554444ffffcccc,0xffaaffaaf0a0f0a0,0xff00ff44ff00ff44,0xffffff33f0f0f030,0x5555555500004444,0xffffff33fff0ff30,0xffff8888ffff8888,0xff44ff44ff44ff44],[0xffffffff44444444,0xaaaaeeee0000cccc,0x888800008888,0xffffccccfcfccccc,0xcccc00000000,0xf0f0fcfcf0f0fcfc,0xffff0000cccc,0xcccccccc0000cccc,0xff00ff00ffccffcc,0xffffcc88ffffcc8c,0xffffbbbbf0f0b0b0,0xffffbbbbfafababa,0xffffcc00ffffcc0c,0xff00ff55ff00ff50,0xcc00cccccc00ccc0,0xff330000ff330000],[0xaaaaaaaa00008888,876174115020,0xf0f0fffff0f0f0f0,0xffccff00ffccff0c,0xaaaaffffaaaafafa,0xc0c0c0c0cccccccc,0xaaaa2222aaaa2222,0xcccc4444cccc4444,0xaaaa0000aaaa0000,0x88888888cccccccc,0xff00ffffff00ff00,0x5555444455554444,0xcccccccccc00cc00,0xeeeeeeeeeeeeeeee,0xffffffffaaaaaaaa,0xffaaaaaaff0f0000],[0xffaa0000f0a0,0xff00ff55f000f050,0xff440000ff44,0xbbbbbbbbb0b0b0b0,0xcc00ccccc000c0c0,0x33ff333330f03030,0xcc00000ccc0c0c,0xcccccc00c0cccc,0xeeeeaaaaeeeeaeae,0xffff00ccf0fc00cc,0xffff33330000cccc,0xffffffff50505050,4289396650,4294945450,0xaaaaaaaa00880088,0xffffffffcc00cccc],[0xcc00cc00cc00cccc,0xee00ee00ee00ee,0xff33ff3300000000,0xffffccccffff0000,0xff00f000ff00f0,0xfff00000fff0,0x3377337730703070,0x4400440c4c0c4c,0x3333777730307070,75059050597452,0xffff8888ffff8c8c,0xff550000ff50,0xff005500ff0050,0x33ff333330ff3030,876173328576,0xcc000000cc0c],[0xaaffaaffaafaaafa,75058848517324,0xffaa0000ff00,0xff55ff55ff50ff50,0xffff5555ffff5050,0xffff3333ffff3030,0xffff000000cc,0xfffff3f3f0f0f0f0,0xffccff0000cccc,0xff00ffffcc00cccc,0xff000000ffcc,0x33ff333300000000,3422604492,0xcc00cc00c000c0,0xff00ffccff0cffcc,0xeeee0000eeee],[0xffff00aaffff00aa,0x4444cccc4444cccc,0xff00ff00ffaaffaa,0xffff0000ffffaaaa,0xf5f5f5f5f0f0f0f0,0xffff00ffffff0000,0xffffff00ff00ff00,0xff0cff0cff0cff0c,0xaaaaaaaa0000aaaa,0xffffffffcccc0000,0xf0fff0fff0f0f0f0,0xc0c00000c0c,4294963440,0xff33ff00ff33ff00,0xaaaaaaaa88888888,0x5555555544444444],[0xff00ff00cc00cc,0xf3f3f3f3f0f0f0f0,0xaaaaaaaaffffaaaa,0xff00ff00ffffff00,0x2222222222222222,0xfafafafafafafafa,0x3333333300000000,0x3333ffbb3030f0b0,0xcc880c0ccc8c,0xcccc0044cccc0c4c,0x33ff33bb30f030b0,0xcc00880ccc0c8c,0xcc880000cc8c,0xcc00cc44cc00cc40,0xffffbbbbffffb0b0,0x1111555510105050],[0xffff00ccf0f000c0,0xcc00000fcf0000,0xffff00eeffff00ee,0xeeeeaaaacccc0000,0xffff4444ffffcccc,0xaaffaaaa00ff0000,0xfc00fcfcfc00fcfc,0xffaa0000ffaa0f0a,0xffffffff8888cccc,0x8888cccc8080c0c0,0x7777333370703030,0x444400004c4c0c0c,0xffaa0000ff000000,0xaaeeaaee00cc00cc,0xffffaaaafafaaaaa,0xffffcccc55554444],[0xa8a8a8a8fcfcfcfc,0x5d5d5d5d0c0c0c0c,0xfc00fc00fcfcfcfc,0xfcfc0000fcfcfcfc,0xcff0cff0c0c0c0c,0xc0cffff0c0c0c0c,0xfff3fff3f0f0f0f0,0xff330000f030,0xcc000000cc000c,0xffff00ccffff00c0,0xcc00ccffff00cc,0xf0f0f8f8f0f0f8f8,0xaa00ee00aa00ee,2863329006,0xffffffff00004444,0xffffffff00000c0c],[0xf0f0fcfcf0f0f0f0,4278255564,0xff00ffccf000f0c0,0xff00ff00ff00ffcc,0xffff00ffffff00cc,0x333333ff303030f0,0x8888cccc8888c8c8,0xaa00ff00aa00fa,0xff00ffccff00ffc0,0xcccc0000cccc00cc,0xcccc00cccccc00c0,0xff000000f00000,0xcc00cccccc0ccccc,0xaaaaeeeeaeaeeeee,0xcc00cccc00000000,0xff88ff88ff88ff88],[4008636142,0xcc08cc08cc08cc08,0xff0a0000ff0a,0xa0acece0a0acece,0xffaa3322ffaa3322,0xc0c0ccccc0c0cccc,0xffffffff00ff0000,0xcc44cc44cc44cc44,0xaaccee00aaccee,0xcc00cc88cc00cc88,0xffffffff55550000,0xaaaaffffa0a0f0f0,0xcc88cc88cc00cc00,0xcccc00004444,0xccccaaaaeeee,0xff55ff55ff00ff00],[0x5555dddd0000cccc,0xfc00fc00fc00fc,13369548,0xffffffff0f0f0000,0xffff0f0fffff0000,0xfffff0f0f0f0f0f0,0xff33ff33ff330000,0xccffff00cc00cc,0xaaaa8888aaaa8888,0xff00ff88ff00ff88,0xccccc0c0ccccc0c0,0xffccffccff00ff00,0xaaaaaaaaeeeeeeee,0xffff000033330000,4293984240,0xff0fff0fff00ff00],[0xffff3333ff003300,0xffff0000ff000000,0xcc000000cccc,0xffffffff33330000,0xff000000ff00cc,0xffffff00fff0ff00,876186697932,0x55554400ffffcc8c,0xff000000ffafaaaa,0xff33fffff030f0f0,0xffffff33ff00ffcc,0xffff33fff0f030f0,0xcc44cc00cc44cc04,0x33ff3333cc00cccc,0xc4cccc00c4cccc,0xccccffaaffee],[0x440c4c00440c4c,0x4400440044cccc,0xff00cc88ff00cc88,0x7777333375753030,0x44004444cc00cccc,0xffaacc88ff00cc00,0x44cccc00cccccc,0xaaffaaee00ff00cc,0x55005500f000f000,0x55005500f000f0,0xeeaaeeeecc00cccc,0xcc00cccc44004444,0xcc00cccceeaaeeee,0xfcfc3030fcfcfcfc,0xccccfcfcfcfc,0xfffcff0000fcfc],[0xff000c00ffff0c0c,0x3333ffff000000cc,0xff33ffff0000cccc,0x3300ff003000f0,0xaaaaaaaa00aa0088,0xff00ff33ff000000,0xffffff00ff00cc,0xaaaa6666aaaa6666,0xffff3333cccccccc,0x55445500004444,0xff330000ff30,876375444684,0x88cc88cc88c888c8,0xaaff0000aafa,0xffaaaaaaffafaaaa,0xffffffff0c000c0c],[0xfcf0fcfcf0f0f0f0,0xaaaaaaaa88008888,0xf3fff3f3f0f0f0f0,0xff880000ff88,0x88ff888888ff8888,0xffff0000ffffeeee,0xeeeeeeeeeeee0000,0xeeeeeeee0000eeee,0xff220000ff22,0x22ff222222ff2222,0xff004400ff004400,0xffff00004444,0xbbbbb0b0bbbbb0b0,0x4f4f44444f4f4444,0xbbbbbbbbbbbb0000,0x44444444ffff4444],[0xc4c40000c4c4,0xff0a0000ff0a0000,0xcccc0808cccc0808,0xace0ace0ace0ace,0xcece0a0acece0a0a,0xaff0a0a0aff0a0a,0xfca8fca8fca8fca8,0xf3a2f3a2f3a2f3a2,0xffffcc88ffffcc88,0xcc880000cc88,0x3322ffaa3322ffaa,0xffaacc88ffaacc88,0xcc88ffaacc88ffaa,0xffaaffaacc88cc88,0xffaaffaa33223322,0xffaaf0a0ffaaf0a0],[0xf0a0ffaaf0a0ffaa,0xcccccccc00440044,0xffff0000ffffffaa,0xffaaffaaffaa0000,0xffaaffaa0000ffaa,0xffffcc44ffffcc44,0xcc440000cc44,0xcccc0088cccc0088,0xccee00aaccee00aa,0xff55cc44ff55cc44,0x33bb00aa33bb00aa,0x4400cc004400cc,0x5544ffcc5544ffcc,0xaaee00ccaaee00cc,0xfcfca8a8fcfca8a8,0xf3f3a2a2f3f3a2a2],[0xffffaaaacccc8888,0xffffaaaa33332222,0xcccccccc00004444,0x3300332233003322,0xffcc5544ffcc5544,0xccaaee00ccaaee,0xf8f8fcfcf8f8fcfc,0x8080c0c08080c0c,2290666700,0xcccccccc44440000,0xa8a8fcfca8a8fcfc,0x5d5d0c0c5d5d0c0c,0xaaaaffff8888cccc,0x55550000ddddcccc,0x44004400cc00cc,0x44440000cccc0000],[0x3322332233003300,0xcccc8888cccc0000,0x55445544ffccffcc,0xbbbbaaaa33330000,0xcc00cc00440044,0xcccc000044440000,0xffffccccffff4444,0xcc00cc00cc88cc88,0xff000000ffaa,0xcccc0000cccc8888,0xffccffcc55445544,0xcc00ccaaeeaaee,0xcccc0000eeeeaaaa,0x33330000bbbbaaaa,0xff0000aaffaaaa,0xffff8888ffffcccc],[0x88880000cccc,0xcc44cc44cc00cc00,0xff550000ff00,0xcccc4444cccc0000,0xdddd5555cccc0000,0xaaaa8888ffffcccc,0x7777555533330000,0xaaaaa0a0fffff0f0,0x5f5f55550f0f0000,0xfcfc3030fcfc3030,0xffff00fcffff00fc,0xaaaafefeaaaafefe,0xff00fffcff00fffc,0xffff030300000000,0xffff0000fffffcfc,0xfcfcfcfcfcfc],[0xff0c0000ff0c,0xff000c00ff000c,0xffff00000c0c,0xcff0c0c0cff0c0c,0xffff0c0c0c0c0c0c,0xffff0000ffffffcc,0xffccffccffcc,0xffccffccffcc0000,0xffccffcc0000ffcc,0xffcc0000ffccffcc,0xffffffffffff00cc,0xffffffffff330000,0xffff0000ffff00cc,0xffffff33ffff0000,0xff33f030ff33f030,0xfcf00cc0fcf00cc],[0xfcf0fcf00cc00cc,0xffff00cc00cc00cc,0x3333ffff3300ff00,0xccff00ffcccc0000,0xffffcccc33330000,0xffffffff00ff00cc,0xff00ff3300000000,0xffffccccff00cc00,0xff00cc00ffffcccc,0xffaaff22ffaaff22,0xf000fc00f000fc,4042325244,0xff00ff0cff00ff0c,0xffffffffff00ffcc,0xffffffff000000cc,0xff00ffccff00ff00],[0xff00ff000000cc,0xffffff33ff00ff00,0xffff3333cccc0000,0xfff03330fff03330,0xf0fcfcf0000cccc,0xcccc0000cc00,0xccccffffcc00ff00,0x33ff00ff33330000,0xffcc0000ff00,0x33333030fffff0f0,0xcfcfcccc0f0f0000,0xccffcccc00ff0000,0xaaaaffffaaaaeeee,0xff00ffffff00ffcc,0xffffff00ff33ff00,0xff0000ccffcccc],[0xff330000ff00,0x33ff333300ff0000,0xcccc000ccccc000c,0xcccccccc000c000c,0xffff0000fffffff0,0xcc00cc0ccc00cc0c,0xff00f000fffff0f0,0xcccccccc00000c0c,0xcccccccc0c0c0000,0xfff00ff0f0f0000,0xaaaa0000afaf0000,0xff33ff33ff30ff30,0xcc0ccc0ccc00cc00,0xff0f0000ff00,0xcccc0c0ccccc0000,0xcccccccccccccc00],[0xcccccccc000000cc,0x8800888888008888,0x22aa222222aa2222,0xfcf0fcfcfcf0fcfc,0xc000c0c0c000c0c,0xcccccccc00cc0000,0xffffccccffffcc00,0xcccc00cccccc,0xcc000000cccc0000,0xffffcc00ffffcccc,0xcccc00cccccc0000,0xf0f0fcfcfcfcfcfc,0xc0c0c0c0c0c,0xff00ffccffccffcc,0xcc00cc000000cc,0xcc000000cc00cc],[0xcc00cccccc00cc00,0xff22ff22ff22ff22,0xffff2222ffff2222,0xc4c4c4c4c4c4c4c4,0xffff0a0affff0a0a,0xffaaff00ffaaff00,0xffff5555ffff0000,4291624908,0xf0fcf0fcf0fcf0fc,0xff33ff33ff00ff00,0xffff3333ffff0000,0xccc0ccc0ccc0ccc0,0xff0fff00ff0fff00,0xffffffffffffff00,4294967040,0x3333333333003300],[0xffffcccccccccccc,0x5555555555550000,0x3333333333330000]]
def stop_P_3 : List (List Nat) := []
def stop_d_3 : List (List Nat) := decS stop_W 1 [25850961156]
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_3 0 []) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide +kernel)
def stop_x_3 := toC16 stop_d_3
theorem stop_n_3 : 1 = stop_d_3.length := by decide +kernel
def stop_P_4 : List (List Nat) := [[307]]
def stop_d_4 : List (List Nat) := decS stop_W 7 [0xd0d10858908193a5,0x819589301d819589,0x6365d001d589b2d0,0xefd195604d40d085,1584]
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 1) (nx := stop_x_3) (decH stop_P_4 1 [0]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 7 = stop_d_4.length := by decide +kernel
def stop_P_5 : List (List Nat) := [[236,307,280,308,277,309,310,312,311,306,278,313,279]]
def stop_d_5 : List (List Nat) := decS stop_W 40 [0x90819668b0eb8096,0xa766891083a68933,0x66d0d10876608193,0x3108ba6339fb08ba,0x809663108e9d6d0d,0x563108f9d6610c2d,0x102a83a6d0d10809,0xd80966102a875d66,0x648902193a66100a,0x9308196489d0d102,0xad6385d108ba6b98,0x610d2d8096631081,0x2a8096631082ad6,0xa614d3081976c1d1,0x893081968930819c,0x96893081911d624d,0x8193ad68933b281,0x19766301d8197663,0x340d001d866b2d08,80314947082918246,0xa91012d80966365d,0x2194966104ad8096,0x64893fc21968933b,0xd02196489301d219,0x6404d40d026489b2]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 7) (nx := stop_x_4) (decH stop_P_5 34 [0x4312194009311231,0x2082977862506540,7753785]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 40 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[236,277,280,278,287,298,245,282,19,300,289,279,152,301,308,310],[312,317,323,328,330,334,340,183,307,309,311,313,229,315,318,319],[321,324,326,286,293,329,331,290,332,333,335,336,337,342,343,302],[281,314,316,283,320,284,322,325,327,288,338,209,339,341,294,295],[344,345,346,306,291,292,239,296,303,304,256,27]]
def stop_d_6_0 : List (List Nat) := decS stop_W 60 [0x308e2d56310895d6,0x31086310a5d00d56,0x9663181a7a665ad,0xa9181a7a6a91081a,0x8d6d66310eb00d66,0x96630eb81966310,0x633910f2d6610eb8,0x819776893391087,0xd561083a766339,0x3390ea8797303d10,0xba7976310ea83a76,0x63108ba3a7633908,0x8790966339fb086,0x81956308193a6639,0x866310c2d86303d0,0x6108093a66d0d310,0x9102a8763108e6d6,0x96639102a8097633,0x80975d66398b080,0x3a7741523a75b761,0x48b0eb20978a4152,0x219748915023a76,0x64891023a7489339,0xd102776402193a77,0x74339fb02ba764d0,0x2e9d74d0d3102ba,0x76410c2d20976431,0xd102096643102f9d,0x5d764102a23a74d0,0xad209764102a27,0x876b9310f2d6641,0xb930819776b98931,0x8f6d66310bb00d66,0x96630bb81966310,0xc1d31000d5610bb8,0x8ba9b76310ea89b7,0x6310d2d866310]
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 40) (nx := stop_x_5) (decH stop_P_6 286 [0x2121012132151010,72375357749133617,0x1410f93102010101,0x300a592010101310,0x3530695912022930,0x230102690ac21a0a,0x2032a10202791301,0x3a0503a050797b50,0x123030203a010303,0x205076920202020,0x2a79b1a204a208b2,0x3897014a38972712,0x10101310ab70205a,0x14f9230306a5a302,0x706a389701bb37b3,0xadb817a6592f9cb,0x9cb11adb697a7a23,0x32899b314a8b2a07,0x399010301bb6a5a,0x1010101012109913,0x9239021410101202,0x9a05eb39208a23]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 60 [0x89b0966385d1086,0x80976b93102a8761,0xc1d1080956b9102a,0x93021976310807d6,0x74385d102ba74b98,0xd2d20976431021ad,0x976431022ad76410,0x280974c1d102a20,0x1d7da10280963da1,0x28d1d097631028d,0xc763108e1d6ad761,0x3d10877610c9809b,0xca7614d310877631,0x32c087ca76893108,0x87ca76308197ca76,0x789302819776a910,0x1085a6624d893108,0x1968931028197893,0x6891028096893028,0x313b2877631822d7,0x197763081911d776,0x6617d31086633b28,0x630837d56310827d,0x2847d76310b5d287,0xd73fb1028ba76310,0xf928097631028c5,0x8196631028d5d761,0x6b2d30819663001d,0x281976340d0811d6,0x6365d02196634d30,0xaf1d76302819e5d7,0x63187af1d6631087,0xa28097a910809bc6,0xa91087af1d7a9102,0x80976a9187af1d66,0x44d108097631012d,0x2a8763102a8bc763,0x1012d8096631f5d0,6]
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 40) (nx := stop_x_5) (decH stop_P_6 230 [0x5398aaafb395020,0x91aa4020ba9a03ba,0x81991910ab0a913a,0xc14a9fb219aeb8a0,85640140361568320,0x90313ca190230101,0xa2b910b9ca10103b,0x1593ea131313031d,0x31eada99100bfa10,0x29c921321ea13131,0x2bc130b02b1bfa12,85611892907770145,0x22c1b1c91c213b51,0x3b2027c92b22c01,0x2020293c2022923c,0x119210210cc12029,0x210201012d93190,0x10d9319202011921,336862611]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_2 : List (List Nat) := decS stop_W 60 [0x809bc7644d108096,0x1f5d02a80976102a,0x809761054d280976,0xda10209497610fc2,0x1d497da102094963,0x2d1d0949763102d,0x4978930219749761,0x3021949689310219,0x7497891020949689,0x33b21974976313b2,0xd4976310b5d24976,0xb102ba4976310247,0x49763102c5d4973f,0x2d5d497610f9209,0x6634d30219497631,0x9e5d49763ffd0219,0x9102a20949763021,0x49761054d209497a,0x44a15277610fc209,0x2096644a127a68a,0x7423d10209647ad1,0xfb026432d3da105a,0x974da027909643da,0x102097432d3da021,0xa1028ad097432dda,0x20974da8b020964d,0x6d102096400eda10,0x19776406d127a640,0x930219ca7414d302,0x6a7423d302197748,0x315033d648930219,0x710e16d31502716d,0x21957d7489313b27,0x893021967d748930,0x219748933b219774,0x3122d5a6424d8930,0xa726d893105a6489,0x302197443d893105,0x43d8930219749989,0x197443d891020974,0x21911d74893077d2,297264]
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 40) (nx := stop_x_5) (decH stop_P_6 105 [0x3a91aa4c4ba2dc03,0xb1010105c41045c0,0xc014b0e9131e9104,0x2090609ec6c20206,0x4961409658649323,0x2090602649100946,0x49095b3009b91ca8,0x209131e91fc8da16,0xfa18068c7c81]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_3 : List (List Nat) := decS stop_W 19 [0x30219748933b2196,0x8930219cb7489e0d,0x96420e893021974,0x43fc2197748912a2,0x197764302193ad76,0xb2d02197764301d2,0x96442d102a209764,0xd001d27442d8b020,0x6404d30219764340,0x20974a91012d2097,0x1030e20974a910fc,0x9764104ad209764,0x50240e6442d10fc2,49]
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 40) (nx := stop_x_5) (decH stop_P_6 34 [0x10d86b00d6b4b0b1,0x9015be93496b605b,0xc9c3b02b8c21b7cc,83704040397849]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (((stop_d_6_0 ++ stop_d_6_1) ++ stop_d_6_2) ++ stop_d_6_3)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 stop_l_6_1) stop_l_6_2) stop_l_6_3)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 199 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[236,277,280,278,245,19,298,300,301,287,256,128,237,27,195,219],[183,150,241,182,152,223,132,233,279,239,295,10,272,218,123,226],[227,229,290,124,303,304,232,243,209,80,312,284,273,263,157,254],[299,305,261,217,320,321,323,325,328,330,358,371,235,393,396,397],[404,418,419,439,442,451,454,302,491,497,307,308,311,313,221,316],[317,318,319,324,326,327,329,331,333,335,336,337,339,340,343,345],[347,352,283,356,357,361,362,364,365,366,368,369,370,373,378,244],[379,380,384,385,387,388,389,390,391,394,395,398,399,400,401,402],[403,406,408,249,412,424,293,428,432,433,250,436,437,438,440,441],[444,193,446,455,456,457,460,466,467,469,470,471,475,482,492,493],[496,238,500,501,309,310,216,220,314,315,322,225,292,73,332,334],[338,230,234,341,342,344,346,348,350,353,354,359,360,363,367,372],[242,374,376,246,381,382,383,386,392,62,247,405,407,409,410,411],[413,415,416,417,420,421,422,423,425,426,427,429,430,431,434,435],[251,443,445,447,448,450,452,453,253,265,255,458,459,461,462,463],[464,258,468,472,474,476,477,260,478,479,480,481,483,484,485,486],[487,488,489,494,495,266,267,268,269,270,210,498,504,505,78,222],[281,282,231,349,351,355,240,286,375,377,125,289,248,414,141,296],[449,202,252,257,465,259,213,473,262,490,297,201,154,155,499,274],[275,502,276,503]]
def stop_d_7_0 : List (List Nat) := decS stop_W 27 [0x31027453d3915077,0xd76363d1086649ad,0x310295d743150895,0x1086450d34b50664,0xd643508e2d6650d3,0x302e2d59664302e2,0x277673d310c9274,0x434b501a77673d31,0x981a74315aad01a7,0x4315083d1a76310c,0x10a5d86631081a77,0x81a6631000d1a663,0xa763081a196632c0,0xa91081a663a91081,0x1a096631081a0976,0xa7645ad310276108,1680941479]
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 197 [0x12705cd050493032,0x10d1210d16127320,0x20d1610121010d10,0x31220d1620d10b16,0x12122a1310201010,0x312102a0105b212,0x102032a13432a101,0x5dc5d16b5d131313,0xb1b9b5d1216d5d6d,0x121616161601ab1a,0x10120130d014a14a,0x91b1040d14a14a1b,0x3e5d169131302016,0xe5d0931691b10109,0x1c5d31a931691b1,0xd010792121405123,304]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 35 [0x1a7a74a91021a097,0x21d50250e764a912,0x7d74bad339150743,0x339153c743391508,0x7974339153c774d9,0x2d3915074339503c,0xf2d76310eb864d95,0xd933910874339150,0x83a776339108776,0xa8763391000d6415,0x339108ba7633910e,0x9081966339087966,0xd1086631083a6633,0x976a93910866303,0x6391080966339108,0xc2d87433950cad6,0x7433915275b84315,0x2795b8419a523a7,0x4315023a5b843395,0x152784339dad5027,0x43395027988a4339,0xa778a4315023a88a,68497043]
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 325 [0x212141b01050d213,0x1020210140d01079,0x1d93031051d93030,0xd010303129104905,0x370d60d0106d06f5,99362007027843281,0x90d1363063013161,0x303cbbb06cd03020,0x202cb04904900b30,0x16a116dc92b91f5d,0x1db26d1306a0126d,0xa103017a021a0d6a,0xd01b0d7a1eb36d17,0xb7cddb0602c0d046,0x25a65a065afb060e,0xcc9d0d6bb1060d6,0xdcb0256d046de0d0,0x9f0dd0d0b0d8cda0,0xcc90c966d016dc,0xc90c90104a020c9,0x2036906301d13aa,0xd069c9fb08a0303,0x921d8a11d130303f,0x8ac9aa169aa076d6,0xd0202049c9170d69,0x2495b31d9cd86de0,0xda502531d5b22b29,0x24929e931d510320,0x1d96d86d252da249,0x941d201510da2054,0x2b2492941d22989e,73]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 45 [0xeb2097431502d6d7,0x97643102d6d74150,0x10eb20976430eb21,0x3d7633910231d764,0x1523a7743390a509,0x2841523a7697aa4,0x15023a7848933915,0x9786489339102864,0x41023a7764339021,0xa759763102736d76,0x743150260e741023,0xea279843150270e,0x74339fb502743395,0x2e6d74395027909,0x4391502a20984315,0x20974398b502097,0x3390ea27984ead15,0x79864310ea23a864,0x2ba3a86433902ba,0x9764339fb0276431,0x2193a7643902790,0xd274303d02196643,0x4d0d3102764310c2,0x2e6d764102093a76,0x64339102a2864310,0x20976439102a2098,0x1020975d764398b0,0xe764ead10209764,0x9b934b5074315028,83095995840333]
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 402 [73975211307369729,0x6d034010660d0101,0x10101501016970da,0xb5b3032020b92910,0x6d42035035b2b292,0x22b2492b6d3202b,0x2c6d451d20390d02,0x1020202393035120,0x301305161d4bb51d,0x2b3cbd6d01c6d36,0x20232535034961d,0xda02029301254901,0x295230303b20602,0x302024290149d93,0x6942430a22932293,0xa0d12130db20104,0x6d102eb020271d13,0x606c0d0606b0d03e,0x323b0603b6071dda,0x3030fb303b05030,0x1d2d0d0210210623,0x202e0d0c06062e96,0x6d256d0f6d20acd1,0x92e912e6de9bcd1d,0x1010f6d13e9081de,0x3f0d007d381de90,0x1066d1501091d2e9,0x5107d410201d0210,0x303510311d03417d,0x9a6dda21d3090a0,0x10ccd132da093b31,0x376d017d381de90,0x4040694343490e9,0xa120203201035494,2294050]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 36 [0x150f2d7434b50bb6,0xd76d9b9310874b93,0x93108774b9315083,0x1000d66310bb866b,0xa76b9310ea876b93,0x631089b66b93108b,0x93081966b932c086,0x80976b9a910866b,0x866b91080966b931,0x3150d2d876c1d310,0xb5b84b9315275b84,0x4b93152784315029,0x1d78a4315029b88a,0x893150286b931023,0x7864b989310284b9,0x2746d764b930219,0x97431502f6d7631,0x43102f6d74150bb2,0xb20976430bb21976,0x7415029b0976410b,0xea29b843150207d,0x7643102ba9b86431,26894979794]
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 307 [0x1d10a1d103210492,0x301610131610103a,0x30120b1d132a1030,0xd0627d03031c0dcd,0x27d202d1dc1d0137,0x16a147d990992b91,0x21e1d6a16a013020,0xf1d7a17a1017a030,0xde1d060257d02d01,0xab0b912d060f1dec,0xc1265a065a990601,0x9014a020991c1d61,0x20aa1022d139909,0x32d130301990303,0x99aa169aa0991009,0x12d69169d1d00910,0x7d047d9902c99099,0x490602c99099016,0x510251077d02d049,0x1010ea2015077dea,0x342d0b1d31321010,0x3505101c42d14351,87767485166191877,0xd0141016c1d06101,0x9020b910291069d1,0x10b92e1db910149d,0x1b90602df1d0287d,652224106445]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 44 [0x29b09764385d1027,0x864b93102a286410,0x209664b9102a209,0x664310207d74c1d1,0x152ab6974390e502,0xb743152ab5b7fad3,0x15020bd78a43152a,0xb0974315021bd743,0x6431020bd741502a,0xc02ab76431021bd7,0x9764302ab1976432,0xc15025b864102ab0,0x978a435c15028435,0x5c10ea2845c15020,0x976435c102ba8643,0x15022bd7645c1020,0xa0e76431022bd743,0x431502b0e7643102,0x2d0274315f923c7,0x43102d0f92744a31,0xb507ca743c0e5026,0x7744b3bd50277434,0x502d0e744b50297d,0x7863102860d7434b,0xa310287431504bd2,0x784315083d229864,0x3da1028763102829,0x290986a910282976,6492200]
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 302 [0xdea0dd1b96b957d0,0x10301402ea06b987,0x900912d0ea1097d,0x2d5132d5122d2090,0x2c01dd052d130695,0x45010167d015091d,0x45162d15162d1415,0x91a9102462d12950,0x1410204141420412,0x694141416101010,0x2a950a7d02010094,0xa90202020204920,0x910090091009009,0x24091d1412940d92,0x490491a92014150,92623173133034098,0x120203c202312321,0x6020202010232020,0x6206202020101010,0x4030312320120320,0x636d161616103020,0x4a282d72d123061,0x30202b7d31202012,0x98a10972d1030]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 32 [0xc985a76102829097,0x97631028e1d76310,0xc928097630c9281,0x286b663102f2d661,0xdca74350e0e26630,0x13d1508784315083,0x2878631087ca743,0x786310286c7630a1,0x8931028768931028,0x85a776310200d776,0x978632c028776310,0x6302819776310281,0x2809776a9102877,0x1e6630200df0e661,0x310822d6630200d0,0xd3108663a7d10866,0x98699310ea2886b7,0xd3102876310ea287,0x9869931028ba86c7,26592054183]
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 320 [0x909108a09109c7d3,0x601010982d109106,72459452922466817,81088987397161217,0xd1031016901092d1,0x2910b161610a1d80,0x3a2d030a2d342101,0x123b2d13020e7d31,0x203e2dd2dc2d2dd0,0x3130201363130303,0x13f2d9a303b2d1a9,0x19a4c16f7db1d90d,0x35c1313d03d12020,0x31020163122a2121,0x10abc2d13136c4c1,0x1020202f92101010,0x12f920bb23d1303d,0xd33d13df2d106d2d,73375002511806531,0xc131009069313101,0x8d215a121313135,0xd1615a212108d121,0x61618d618d6c1653,0xa201673d161063d1,0xdb207c1016a02016,0x202123016a93120,0x283d17a1028d17a,60162]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 26 [0xf92876991028097,0x909763fb10287631,0x763103b287610287,0x81911d66e0d31028,0x1976303b28197630,0xd0281976e0d3028,0x87a76a3d31286634,0x96631287a663102,0x65bda91086a91028,0x287a76a3da91286,0xbc76a91287a66a91,0x102a280986310809,0x2809863102a28763,0x7610809bc6638b10,0x2a2809761028096c,0x68b1028097610]
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 395 [0x3030106909020303,0x606060203030090,0x93d0603dd038d17c,0xd17c606060c0d602,0xa08a060683da3d48,0xd101069030090f98,0x90fb090208a1093,0x301616161090090,0x20202016f923d121,0x8d65a6f920123206,0xc9b3d65a0cc968d5,0xf961f91c933d125a,0x43d10f978d216161,0xf962fa2fa2fa02fa,0xdd0f9b3d2f92f912,0xf9088d1201060214,0x30d1010698d10101,0x209a1a8d0101010,0x50d09c138c09a09a,0x199099014a021b0,0x10104ab8d1010101,0x9a1c8d010101040d,0xd8d309a09a09a020,0x303020c3d1301e8d,0x9099093d3d1392d2,0x19c332d13c3d18c9,0x1020322d01d16f8d,0x1030a09303032013,0x919d09d69aa69310,0x99d3d093e3d132c9,0x1991091d3d99aa8c,0x3135c13009013693,0x16929d9c13e3d131,0x93090a10090311d,0x9090a21d090a20a0,0xa3d3139d098aa3d6]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 41 [0x11e0276102809cb7,0x974315021e274315,0x31024976310260d4,0x976310229749864a,0x1022949763da1024,0x76310229094986a9,0x95a4976102290949,0x63102e1d4976310c,0x9497630c9219497,0x666bd31026610c92,0xa102749863026b49,0x498631026c497630,0x9310249768931027,0x749763105a749768,0x3102197498632c02,0x2749763021974976,0x861020974976a910,0x79498699310ea249,0x7d31024976310ea2,0x986993102ba4986c,0x20949763102ba794,0x76310f9249769910,0x790949763fb10249,0x9763103b24976102,0xb2194976e0d31024,0x6e0d302194976303,0x24966340d0219497,6962481]
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 355 [0x30300949d1369313,0x8904045dd093a92,0x1203202010121059,0xdd16103020312320,0x2004df3d12306166,0x3d1030259d312021,0x4d0969d3100914df,0x1031004d10910101,0x1010121010101010,0x2013103161010310,0x79d1324d79313130,0x344d34d120201791,72340379013298881,0x54d34d102021a21,0x4d44d24d10121a21,0x1009013101010106,0x20bc10206a13ac13,0xd189d07a10212301,0x3030690103030274,0xd1bc0606084d0090,0x6060694d06059099,0xa060674d3aa9d1bc,0x94d10301a0903a03,0x1610900900903a10,0x20161a54d121030,0x211a61211a201232,0xa202fa64d101ab9d,0x28dd7dd01a21a121,0x11a0c9d12010601a,16]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 60 [0x27a496631027a497,0x496a910209496631,0x1027a4976a3da912,0x4986a9127a4966a9,0x2a249763102a209,0x7638b10209498631,0x2094976102096c49,0x68b102094976102a,0x31e27610209cb497,0x7431527bd7743150,0x7c275b8431528bd7,0x8431527ca5b84315,0xa526a8430a15275b,0x315276a5b84cc319,0x51e7743141e52774,0x8cc315275b743152,0xbd5277499315275b,0xe7431abd52774319,0x15f925b743150261,0x28c643171e502743,0xa44a315028410d15,0x29788a4315026a88,0x3502792988a43152,0x88a4341d150288a4,0x150288a499d93152,0xa43157c2788a430a,0x52788a431527ca88,0x4315276a88a430a1,0xd288a4993152788a,0x150f9288a4315070,0x778a4315f9278a43,0x152e96a844a152e9,0x7743152bbd774cc3,0x315056d743152cbd,0x2744a3dbd102744a,0xa1527697644a10c9,0x27597644a1027744,0x44a3180d02744a10,0x59698644a3102698,0x4a31507b744a3102,4]
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 312 [0x791079079010101,0x101010cc13079079,0x1079079010101010,0xc313179079079079,0x101030313102031c,0xcc1313ac13009013,0x90093090a100903,0x233a31d9d0914d3a,0xd03009e9d1313693,0x51d9521520404984,0x9dd494152ba15494,0x194179127989ca15,0x21798919412f9d01,0xb5941590ad425921,0x15151072dc515596,0x42190dc13908205,0x5104259096d81508,0x9dca0dc514ba0514,0x590515108150510f,0x596b59410ad59042,0x1295051202dc7292,0x3712700b20b0705,0x3730740329727272,0x313073123232737,0xa91270130513]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 50 [0x3105a7644a3107b7,0x97644a3026b7644a,0x4aa91027644a3021,0x1027644a10209764,0x643102ebd7647ad3,0x6a69843180d026a7,0x1026a59698643102,0xb6a7423d31502743,0x6423d31027431507,0x1026a7643107b6a7,0xd764102096a764a9,0x6d2978464d1502d7,0x43150281e7431505,0x29784391e1502298,0x122976984315074d,0x7431229759698643,0x296984380d027929,0x7929596986430279,0x2843da5027974302,0xb79297432d3da150,0x743fb50229743507,0x2d1d74502792909,0x741502d1d0974315,0x22909741502fbd09,0x8640cd3102748b50,0x290986432d310229,0xa1022909743da102,0x279743da105a64d,0x2843da02196643da,0xd310276432d3da10,0x643da1028ad86432,0x10209643da102097,0x9764307b792974da,1681895458]
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 430 [0x7127270707017070,0x7202627327272732,0x32012a4d07275072,0x7371730132473270,0x4d72027127072b4d,0x274732341732350b,0x2606282050502980,0x8484868602492728,0x940250c4d8387386,0x202080202802081a,0x303c4d8313403823,0x3403050572022928,0x1210294010530530,0x2012328213724242,0x2921292429129204,0x9041422924214724,0x40525214241ad452,0x7327127241292292,0x97097091284732,0x1511909009709709,0x2ad26add19651909,0x46463ad414152627,0x74ad21962d4d4247,0xd074ad482ad15262,0x828383848483215a,0x64241926ad72026,0x7b19f3d72d091095,0x1506ad75ad07d4d4,0xbdd77ad7b1910915,0x10910915107098ad,0x1517b1904d82d109,0x6461414624046010,2529153137364]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_10 : List (List Nat) := decS stop_W 56 [0x21cd764027929097,0x76406d3102764310,0x22909764312297a,0x76406da910274a91,0x2297a764a910284d,0x7643102d1d764a91,0xd1d097641020957d,0x6410209ebd764102,0x2909764102fbd097,0x41d1502097648b02,0x95a76441d1020974,0x2e1d6ad8626d310c,0x3102e1da1e864310,0x9bc8432c02e1d664,0xc9209cb86410c920,0x6699310231d76410,0xe5026b74350b1e6b,0x743502d1e6b743c1,0x50e1e6430a12cd02,0x7431503cd93d7431,0x3d150286310274cd,0xa4313d152780b431,0x27764313d10278a,0x14d315027865cd31,0x27848931502ca84,0x893102ca86414d31,0xca86432c027ca864,0x91027ca864302197,0x76cd430a1502864a,0x5074d7430a17cd02,0xb430a102598430a1,0x276430a10290d80,0x15028cd74e7d30a1,0x8aa430a127598cc3,0x7596986430a12769,0x30a180d027430a12,0x96986430a1026984,0xa1507b7430a1025,74340805650243]
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 357 [0x9d4d409409141074,0x2020120705050240,0xa4d219040270e4d7,0x4d20543421920190,0x72012f4d0720190e,0x2820208020270e4d,0x901920190f4d2740,0xdb7d094501472021,0x8323c4d834832759,0x4145073040940942,0x341731ad469dc7d0,0x947373737473b4d7,0x24098ad414050940,0x7ad4094109393274,0x8080804080292409,0xd7d1405212302810,0xd050190190190840,0xb180808084d0792,0x8944b21213105051,0x2a252913d9dddd90,0x303204203a92290,0x13ba345350203a2d,0x39adba3e7d031402,0x50305d03b2d4315,0xd05d149ad150c2d4,0x4058941e2d4050d2,0x4340405320404089,0x24040404044b040,541214425]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_11 : List (List Nat) := decS stop_W 52 [0xa107b740a1502097,0x276439cd10276430,0xa10209764a90a10,0x6a7430a194d02764,0xd31026a74315074d,0xa8423d31502784e7,0xd310278489315026,0x8648931026a86423,0x276a8643021976a,0xb315051d2764a91,0x150260b16d315027,0xb315033db3d716d3,0xd75976431033d770,0x43acd10278431033,0x5028f1e315276976,0x89315028424d8931,0x7443d89315028499,0x219767d843153b27,0x774353b219774350,0x8931026c764312a2,0x5a7764312a26c74,0x6443d31027848931,0x2197748931021978,0x8489102097748930,0x25a76424d893102,0x284893105a648931,0x8931028649989310,0x648931021976443d,0x9310209748930219,0x22d7748910209648,0x643122d5a7764312,0x21978626d3105a77,0x6410261d77649930,0x19757d864313b277,410370]
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 480 [0x462404640502424,0x2404242450464604,0x4490242450434094,0x73ca04380813403,0xd2037315dca38042,0x25d815d47010325,0x2a350aad52a35847,0x93edd04518901291,0x3532545420aad3d,0x5820843013241291,0x2121950ec2927124,0x3c2192192423948,0x3431951934192195,0x1951934519343534,0x1934314343193193,0xbad125d48b38045,0xd45105d41cad435d,0x1979424df2deadda,0x3f7d434343431935,0x79d313135131fad2,0x1919b14c31313131,0x4c1bd131313130bd,0xdd2bd43479199b19,0x345d20353191514f,0xbd7123bd422bd308,0x5038b0319ec19314,0x99b1934d03d8b51d,0x43bd8b48b45d4791,0xbd196bd5bd519151,0x35d390ed9bd8bd47,0xd141fad442d15104,0x11979199b1944d13,0x9434343193431515,0x1313194343fc1931,0x9199b19ac5c31313,0x363515141ed4bd47,0x1326316c31313132,0x31b92321316c30bd,0x5045d804132a1bd1,0x3dbad19424605050,0x5d7219450ec054d2,14453839317]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_12 : List (List Nat) := decS stop_W 47 [0x19786430219767d8,0x21911d78643077d2,0x786433b219776430,0x197cb864e0d30219,0x76412a2097764302,0x7d02e7410261d759,0x3180d0f92743150f,0xd10276aa431f9274,0x764bcd3102764308,0x102597aa431f9259,0x864310218d74308d,0xf9269764310f9269,0x4310f92596986431,0x92697431f9259697,0xf9228d69766d315f,0xd2743150f97b7315,0x31502ccd743150b5,0xc5d7415070d20974,0x4150f92097431502,0x502cb7431502d5d7,0x7434d350219743fb,0xdcd0974350219e5d,0x41502ecd09741502,0x2097415012d2097,0xfcd1502097444d15,0x20974a4d15020974,0x150fc2097415054d,0x3102764310f97b74,0x664310227d76417d,0x7d3105a76430237d,0xd6643105a27d7641,1680890423]
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 327 [0x424b2cad394ead82,0x12123965d4255bd1,0x33d0154bbdabd6bd,0xc47bddad19064242,0x91242195064d43de,0x55d139128bd3913,0x95193fc4199bd394,0x404040320105891,83039121106637828,72343078640889554,0x5905905940590404,0x9459059059059050,0x42890d9049049402,0x802903c08089429,0xbd45940243c46b02,0x894294245892404c,0xdbd40541402904d9,0x8239239289439292,0xbd47502392150392,0xa9b91a91291a924e,0x2129121291292092,0x240a2092290a2291,0x4041502822905024,0x229894294245892,0x4040fbd82050482,0x30cd153d31a93404,0x373d161063d12512,0x63d1251230cd53d1,121443858]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_13 : List (List Nat) := decS stop_W 38 [0xf95a76431070d5a7,0x764310b5d2764310,0x10247d764310212e,0xcd743fb102ba7643,0x3070d2197643102c,0x196641070d209764,0x993102a28442d302,0x976499102a209864,0xd10209664998b020,0xc2764310222e7442,0x310f9238d864310f,0x2197643102c5d764,0x6410f920976430f9,0xb02cb7643102d5d7,0x79743fb02196643f,0x27909cb764303b2,0x1027643100dd2764,0x643101dd276434d3,0x942e76430232e197,0x43001d2197643021,0x11d764b2d3021976,0xcd30219764340d02,0x764340d0248d7640,0x30219764303b22dd,0x64303dd21976434d]
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 384 [0x2450420628080606,0x4204bc7c2402459,0x2720321738945945,0xd28d405402402027,0x1d3a404248945989,0x57b43a474d83d7b7,0x806068080808080,0x649808038048028,0xd403b430375d0808,0x3ed00d075d83200,0x6864980808080704,0x240284832805030,0x5999d38d40540204,0x424594504606cbd4,0x450340494d93d340,0x141cd40208945909,0x6dbd4a9d48d04054,0xa40462485d460394,0x4143940264ed3903,0x524340433924246,0x3933943943983505,0x7063962392752392,0x2394b214b239104b,0xd258d12cd6239239,0x8dfa062abd165d5e,0xe9fae9265d1bbd26,0x23952b3d01202cd2,0x4242727507272726,0x4394242464143942,0x398b9d78d202039,0x9404504606239105,581]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_14 : List (List Nat) := decS stop_W 50 [0xdd21976433dd2196,0x66430fc219764301,0x219e5d764352e019,0xd86431076d276430,0x7a84d86431027af1,0x4314dd27a7643102,0x27a7643127af1d76,0x3127a84d764358d1,0xc74a910b4d209764,0x2096c74a910209b,0x74a9102a20974a91,0x209cb74a98b10209,0xa91027af1d84a910,0x4d864a958d102764,0xdd27a764a91027a8,0xa9127af1d764a914,0xd764a958d127a764,0x2d209864a9127a84,0x344d102098643101,0xcb8643102a2bc864,0x4d102098643102a2,0x6431f5d02a28643a,0x4d27643a4d102a28,0x4310fc2098643105,0xd09764102dcd0976,0x1012d209764102ec,0xbc86444d10209764,0xa2096c764102a209,0x764fcd1020976412,0x209cb8489102096c,0xf5d02a209864102a,0x64a4d102a2098641,0x9cb764a4d102097,0x41054d2097648b02,0x976410fc209cb86,104927170]
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 460 [0x6b85d4594046b606,0x6462392752392392,0x39255d8050392868,0x3985d39646ed4046,0x397ed41450420392,0x50524ebd4c9d88d,0x408047098d140505,0x7920120247902042,0x402baa8d0102ba0,0x802ca0a4d2494042,0x204904042532ca20,0x8c053050d31295d1,0x5434341931420193,0x245405402cc9c402,0x380392a5d4202404,0x402401b8d405039,0x4790204240847494,0x8d0102ba07921202,0x4940420402ba202c,0xca2020802ca0f4d2,0x8d095d31d8d43142,0x420437c3d150103e,0x464680451f8d4203,0x4303438024592450,0x90a910094069a5d,0x2a7d09a901a98ed4,0x90309d169195d314,0x919d0a043109100,0xea0aea31aed099ed,0x5193fc4e3d52d152,0x1932450434094319,0x75d73434314343fc,0x48092804045129d4,0xd4339432810508,0x404d9d39d3404243,0xcd43189459094503,0x49d30308a5d43803,0xd80980501cd38e9d,251]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_15 : List (List Nat) := decS stop_W 10 [0x2598442d10209cb7,0x76d259766d4310f9,0x84315f9c4d274310,0xf92762e43150f92,0xd31505dd2743172e,0x8d743150f982e766,0x2e0f9273150228d3,17177]
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 199) (nx := stop_x_6) (decH stop_P_7 48 [0x3031000d093cd83,0x2951010405590502,0xd4d9089089045905,0x44cd0290490494c,4]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9) ++ stop_d_7_10) ++ stop_d_7_11) ++ stop_d_7_12) ++ stop_d_7_13) ++ stop_d_7_14) ++ stop_d_7_15)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9) stop_l_7_10) stop_l_7_11) stop_l_7_12) stop_l_7_13) stop_l_7_14) stop_l_7_15)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 649 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[236,277,280,19,245,278,256,128,298,10,27,70,80,237,183,221],[301,132,219,300,73,213,75,124,12,258,92,152,150,272,273,154],[193,155,235,260,91,157,125,82,182,287,123,139,238,234,133,85],[116,106,117,261,114,4,254,104,81,69,231,184,252,218,63,22],[151,195,160,228,115,146,244,131,122,263,173,62,232,227,243,259],[251,108,226,203,181,166,239,76,233,112,111,72,120,275,285,305],[210,230,242,246,303,304,253,165,264,71,16,130,119,162,55,170],[205,212,217,334,127,107,539,595,200,662,663,51,172,174,707,271],[209,204,307,78,169,321,323,215,338,345,346,351,118,416,418,490],[495,137,506,510,229,557,569,250,625,159,639,646,647,648,661,665],[667,668,669,675,676,678,679,100,175,773,186,788,789,52,201,206],[207,935,942,309,90,313,317,318,96,319,326,327,328,329,330,331],[102,339,340,341,342,343,347,349,350,352,353,355,356,357,360,361],[362,110,365,366,368,374,375,376,377,379,381,382,383,384,134,387],[389,171,394,396,399,401,412,413,419,421,241,422,423,424,425,426],[427,428,431,433,435,438,439,454,460,463,477,77,486,488,492,493],[494,497,498,500,502,504,505,511,512,513,514,515,518,519,520,140],[521,522,524,525,526,527,529,554,145,555,556,559,560,561,562,564],[565,567,568,572,573,574,575,576,577,149,578,579,581,582,583,584],[586,612,153,617,156,41,623,626,627,629,635,640,180,645,650,651],[655,660,677,682,684,687,695,701,703,709,712,715,93,725,747,748],[751,752,753,755,756,185,187,787,802,803,807,808,818,821,824,827],[828,829,830,46,834,198,208,860,867,871,880,908,909,910,911,912],[913,276,308,86,87,310,311,312,314,315,316,129,320,322,324,325],[98,89,333,335,99,337,344,348,223,354,358,359,363,364,367,370],[372,373,74,378,380,163,388,391,392,395,397,398,400,402,404,406],[407,408,414,415,417,420,429,430,432,434,436,437,441,443,444,445],[447,448,449,451,452,453,457,458,459,462,465,466,467,468,469,470],[471,472,473,478,479,480,482,483,484,487,489,491,496,499,503,507],[508,509,523,528,530,531,532,533,534,535,536,537,538,540,541,542],[543,544,545,546,547,548,549,550,551,552,143,558,147,563,566,148],[570,571,580,585,587,588,589,590,591,592,593,594,596,597,598,599],[600,601,602,603,604,605,607,608,609,610,611,613,615,616,618,619],[621,103,66,624,628,630,631,632,633,634,636,637,638,113,641,642],[643,644,649,47,652,653,654,656,657,658,670,671,674,168,680,683],[688,691,692,693,694,699,700,702,704,706,710,716,717,718,176,719],[722,723,724,214,177,178,179,729,730,731,732,733,734,735,736,738],[740,741,742,743,744,745,746,749,750,754,757,759,760,762,763,764],[765,766,768,770,771,772,775,776,777,778,779,782,784,786,790,792],[793,794,796,797,798,800,801,804,805,806,809,812,813,814,815,816],[817,820,188,822,823,190,825,191,826,831,832,833,196,197,836,838],[199,202,851,858,859,863,865,866,868,869,870,874,876,877,881,882],[883,890,892,893,901,923,924,934,938,947,948,949,952,954,83,97],[332,336,369,371,385,386,390,121,393,403,405,409,410,35,101,411],[94,440,442,446,450,455,456,461,464,474,475,476,135,481,485,136],[501,290,516,517,225,292,141,249,553,142,144,224,296,606,105,614],[620,622,158,126,65,67,659,161,664,666,672,673,164,167,681,685],[686,689,690,696,697,698,705,708,711,713,714,68,720,721,48,726],[727,79,728,50,737,739,758,761,767,769,774,780,781,783,785,791],[795,799,302,810,811,819,189,265,835,837,839,840,841,842,843,844],[845,846,847,848,849,850,852,853,854,855,856,857,861,862,864,872],[873,875,878,879,884,885,886,887,888,889,891,894,895,896,897,898],[899,900,902,903,904,905,906,907,914,915,916,917,918,919,920,921],[922,925,926,927,928,929,930,931,211,932,933,936,937,939,940,941],[943,944,945,946,950,951,953,955]]
def stop_d_8_0 : List (List Nat) := decS stop_W 15 [0x2a2e7436dd150278,0x453d339150743150,0xc927453d31502298,0x53d150277453d150,0xc79743391509c784,0x35c1509c74339509,0x9c7844a315029c84,0x31502b2e7431507c,0x502743150f929c84,0x64310286d749ad31]
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 176 [0x922a202072010202,0xd002d0293d190203,0xaf90202920a3d082,0x2d082d020720d902,0x19290e0d01909028,0x92993d0929029c9,0x2009c909e0d297c9,0x3d089010ba039719,0x20190a3d0307199,0x2022902039192019,0x2072039039702af9,0xa4297fa740ba0390,0x391901939a3d094f,0x70390f903919390,0x23992e23c2019019,0x6d96d9092e86d923,10207385103]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 14 [0x286d84310286d597,0x4310268d7fa43150,0x50274310268d5976,0x7631027dd64c2e31,0x5e2e0274315d2e02,0x3e7431502f2e7431,0x363d150874315020,0x10274363d1502784,0x363d10259764363d,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 92 [0x3030326b2d92ad92,0x609609108009022a,0x20926060a2e0a2e0,0x969b969210126b09,0x930368b2e8b2e6b,0x93903c03923c0323,0xa1c2e39a6d10ea01,0xe1018a6d12171012,76498]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 15 [0x150dc743150295d7,0x7450d315087450d3,0x150277450d150c92,0x976450d31027450d,0x13e5027450d31025,0x50d3502e2d7450d3,0x50c92843502e2d64,0x3d4315027873d431,0x223e7673d310267,0x431501adc784315]
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 168 [0x2e2329c2e230212a,0x121e2e2121b6d21d,0x9f2e13910c6d1b6d,0x162921ba12121213,0xc6d11a11a11a1ba,0x16b21803e18112d1,0x92123e2113e2b3d2,0x2e39121392f92123,0x313e03e12329121f,0x2d6d101091010121,0x5915161009502015,0xf6d69b9510e6d109,0xf6d8f6de6dd6d181,0x1096902069009698,0x92a0929660f0697,648843661842]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 16 [0xc981a8434b501a6,0xa64315081a784315,0x31521ae978631081,0x1a7864310c921a84,0x521a769843150d4d,0x5986431021a78431,0x15033e27431021a7,0x5d2743150243e743,0x4a915021a743150a,0x1a0974315021a098,267522]
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 240 [0x7d32391e2e3902d,0xe01213901b939b92,0x509c3d0210102133,0x216515102012143e,0x1ab91ad3d151507d,0x3d63eb953ec6da6d,0x3d8e3dd3dc3d181e,0x37d27d8117de3d8e,0x91891767d57d347d,0x9010121212631c,0x2c3d018010d6d101,0x1458917120910101,0x1559517150913093,0x1051010201850095,0x51d3d515109e6d15,0x1215212121212091,0x1611a11a60121212,0x21212121012912a2,0x2199199212121231,0x7319919912139921,109816912273]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 13 [0xc021a764310a5d27,0xa8643021a1976432,0x91021a7643a91021,0x976431021a09864a,0x15053e27641021a0,0x73e743150263e743,0x431508dd27431502,0x29dd74321d150278,274768]
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 201 [0x1811a53e11a11a6,0x873e16911a0760f1,0x69192d1083e1873e,0x17d192d183e120d1,0x811b169181818180,0x6914c010801027d1,0xe037d14c01801010,0x4c10a2d101510193,0x4c14c15c16914c10,0x9185a2d10a3e47d1,0x9919915101502019,0xe57d199151e91691,0x99199a2d1010b5b3,0x99199a2d1b3e0b51,73883992673818257,0x926212121b6d101,72622850489858342,566875587479046]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 15 [0xc9274321d508dd27,0x321d502774321d50,0xdd74321d83e50274,0x5093e274321d5029,0x27431502a3e7431,0x1502add784315b3e,0xc3e7431502add743,0x150f9262d8431502,0xd84339150e4d743,0x7a0d84d9339150a,4405525]
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 126 [0x620906060601939,0x3900960960609102,0x204902860f012b90,0x926d906060602020,0x209409209120626d,0x2021908a20202609,0x20202020f9039420,0x120f921b92a2b923,0xa20f920205202017,0xf902012502]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 15 [0x39150743391503c7,0x8843150eb87452d3,0x91508784d9339150,0x879763391086433,0x784315083a743395,0xd3e5027433919a52,0x84339150271d8431,0x502798433915025b,0x319a5023a843399a,4612323345012]
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 247 [0xf3dc3e7b2d77d02d,0xb997d87d7b2d71b9,0x190b9a7d77db902d,0x1939002d0f3db7d,0xf9087d1c7d019019,0x91004d15d3e1b7d0,0x39519f3d50539103,0x5190f9097d75ba0,0xb91ab9d7d14d0193,0x4d04d0c7d1aace3e,0x4dacb9f7df3ee7d1,0x28d004e18d1a08d2,0xb914e1948d38df3e,0xe24d01903919a7d0,0x190d7d190b91924,0x21920c421923a18d,0xb19258d0c00c281d,0x1908b0c013168d2e,0x52520c5275052192,0x12130101215292eb,0xb58d180d49150313,0x4e80d1c178dc2d18,0x99a32144e9a23213,0x21930d9a29a21921,0x1219321ca278d9a0,0x7268dca219231212,0x1934eca029ca2f0d,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 16 [0x5028410d33915028,0x150eb2e988a43391,0x784d9339152e9843,0x2e97984339152e9,0x431502e93a843395,0x204e74f3e315027,0x9843150eb2784315,0x150eb2843150eb26,0x259764310eb27643,0x4350eb27974310eb,288115266791]
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 224 [0x9152319219388d23,0x18b98d1210101d4,0xe01d4b131a8d11d1,0x2119391231313154,0x9121212317171731,0x998d0890c8928928,0x8d2bb19281d21928,0x8d029a232123231b,0xd2729a2197030da,0x7ca2312127232193,0xdb8d7272192054e,0x19021d29190619f,0x6920602082d082d,73068155718701241,0x9100c190f9029192,0x1907130171013103,0x30960f10103101a0,0xac7d064e10391019,0x84e74e01a60f0101,0x20202019202a019,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 18 [0x1526984150c923a7,0x4d933910284d9339,0x274d93391025986,0x9150231d84324e15,0x94339150793d8433,0x27843391c3d5027,0xbdd15027843390a5,0x502843bdd1502743,0x9150290d80b43391,0x98aa433915278433,0x9150279433915276,0x9864339102786433,18045010549]
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 275 [0x1810151513022902,0x531851018101504d,0x5210205120c8d101,0x94e0190c00c021d0,0x8d10103102130210,0xd8d3a93d0f9025c,0x1210a3d0303a50ba,0x205c981d2042192,0x89522950d8d23a42,0xba02952925258925,0x10ba0404ba895219,0x323030190ba19ba0,0x325023025253030,0x81d0c0535053895,0x81d0508951e8d0bc,0xf8d07b053050c089,0x1d219a4e15020212,0x5211909d42020538,0x4e15085850850850,0x81d01050514d050b,0x39d00929d00a19d0,0x202050202025051,1238407937]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 16 [0x23a770c433950278,0x7431502736d84150,0x95027984315034e2,0xaa4315023a8aa433,0x2d3d84344e15027,0x4354e15027433915,0x9698420d33915028,0x5023a69843395027,0xd284364e15027431,0x574e0274339150cd,0x4339150ea28431]
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 246 [0xa034d00903250320,0xba2912939290229b,0xa72b8d768dca2d7d,0x29d09d20f8d7e8dc,0x3ba2950b60f5049d,0xc0190c039d353190,0x9a29a022d010300,0x9a029a030d9a209a,0xca02ca0101031ca0,0xf0dca20ca0e8dca2,0xc0c4e59d07029ca0,0x5250252120250190,0x32d050530c050502,0x251011910290bc0,0x30d206c525102101,0x9a0707010309a02,0xa02f0d20b2d02321,0x2020f8d70103170c,0x20189208bc60f01,0x9210101901920101,0xd891501210891018,21447017]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 13 [0x23a864339502798,0x74303d1502764315,0x15020984a9391502,0x2843915020974339,0x9102ba86433910ea,0x9764339027976433,0x431023a764339021,0x3d10276310236d66,25648]
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 286 [0x1920d4e30d01030,0xa30d9a69d20230d2,0xd0210279d30d2029,0xd201920201032f0,0xd202ca7ca709d2f,79096723340890783,0x2089d01ae60fd60f,0x2020891520202190,0xfc25020e9992050,0xa0290990a79d05a,0x4e5a08be4e3599e9,0xe999e9f60f99290f,0x98b364e995a1e999,0xde7d190d4918101e,0x9d31d15018210131,0x210183105e90d419,0x140d491050140d10,0x5e40d41a9d41df7d,0x824d0825e0b90311,0xd080a9d30d99d080,0x8d1b81b0308682b9,0xe83b019d10174e80,0xb0c9d8b869381b35,0x70f010b945e01028,0xf0d05e29d01a18d0,0x9b969255e35e015e,0x69cc39d30cc69b96,72515325916938656,0x1a0c9d8b08b170f,6856671337]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 13 [0x10209864a9391027,0x7643910209764339,0x23a5974339027959,0x7ddd433950274310,0xd5023a743150c2d2,0x274315084e274381,0xa4e15027494e3150,0x274339150e3d2843,1135927632]
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 180 [0xb0104c08b28d04c0,0x9028b08b06905c08,0x50509908565e159,0x5a05050538de999,0x9955e0990a08bb9d,0x99e92050510690e9,0x270f9985e5a75e15,0xe999e999e905370f,0x5a3184e995a9948d,0x8be98b169399e98b,0xb92020202020b902,0x924e203b903949d0,0x45e207ca0202321,0x930470f302920202,0x9570f06902919032,0x23892019670f011,0x202190f92030302,845]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 15 [0x2d4e74c4e315027,0x743150edd2784315,0x5024c74d978d1502,0x843150e4e27478d1,0xdc784d9b93150dc,0x43150bbdc74b9315,0xe150274315f4e027,0x7431502fdd784305,0xdc7ca8431502fdd,0x43150215e74315]
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 129 [0x22a12a392a610161,0xa12a0923292a092a,0x291291b917171712,0xb922a0101b91012,0x12010712a10f9012,0xfa072009122a020,0xa1020122a0201902,0x2a0912a770f12a62,0x2a0942a092a89091,0x200923412a092a09,0x101fa12a2fa22a10,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 16 [0x29843150288d25e8,0x50235e743150288d,0x741502f4d60d7431,0x934b5064315045e2,0x8784d9b93150884b,0x43150bb874b93150,0x315089b76b931086,0x50274b9319a52784,0xb9315025b843155e,0x50274319a5029b84,79237329]
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 204 [0x1289f951f9212020,0xd912121212171f92,0x902d2d9232d92f92,0x2b93995ee9dd9d03,0x5e10f9d9d0b939b9,0x39105391044d105a,0x119e9d009119b5e5,0x193995e54d019350,0xb91ab9f9d0190190,0xaf9d54d44d080c5e,0x3ad1a02ad1ad0ad1,0xad0b95ad81ad4ad0,0x9d5e1a8ad7ad1ad6,0x3ad019039190e5e1,0xe0d1991d2192ca3a,0x10da0e0d013129ad,0xd13131502301012,0x80d491da9ad11c18,0x2a50d23219a21f5e,0x1950d729a2192a31,0x329388d32f5e9a02,252466]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 18 [0x31502843165e5027,0xd9b93152e988a4b9,0x2e984b93152e9784,0x1502e99b843150bb,0x26984d9315bb2743,0x9b9310284d9b9315,0x84d9b9310259864d,0x231d84d9315029b,0xb4b93150284b9315,0xbb27743150bb2780,0x8aa4b93152784315,0x1502794b93152769,412563]
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 241 [0xd121014b101d0303,0x6e01d49101daaa,0x3a21712319131313,0x219289aad071991d,0x911937123131291d,0x272a232171731891,0x2891920706e02893,72648040860176599,0x1810571010329029,0x851015181010544d,0x520101020bad1031,0x202a290129a0210,0x302107202902072,0x29303230bad10129,0x9010919201192039,0x19029ba0ba0e0d1,0x7e0d091dca050505,0x505ca070791d050,0x91d21916e153124,0x511952020507ca]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 15 [0x2759864b9310278,0x84315029b784b931,0xbb2698431502746d,0x7643150bb2843150,0x10bb259764310bb2,0x27aa4315029b843,0x85e315027475e315,0xea284315029b6984,0x4315029b84b93150,5192967915894]
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 225 [0x554d026e15091085,0xad0095cad091d050,0xa02010091025251d,0x9107202a1072192,0xdad3531903030ba,0x713010101310391,0x870f10103101a019,0x9d036e1039101930,0xe46e01970f0101af,0xa010319a02a01956,0x9a209a09a29a02a9,0x190e0d07029a050d,0x3031010119019e0d,0x710899a0250d206c,0x7121071014189070,0xa50d03250d02a101,0xa79a720250d20192,0x90291966e50d2029,0x36e71e999e999e92,0x6e29490e9dafc329,244489878]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 13 [0x10ea284c1d315027,0x64b93102ba864b93,0x932c0276431029b7,0x2764b930219764b,0xb9310209864b9a91,0x46d664b910209764,0x764c1d3102763102,0x50d2d27431029b59,1073]
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 249 [0xa01aa70f011905c0,0x50200ad14190d10d,0x3176e90d49182101,0x4140d10140d10502,0x103186e40d492ad1,0x8083adb70f0196e0,0xa6e08086e50d76e0,0xa080192d0da4ad02,0xb08190da069020dd,0x6e8cad1085ad1b81,0x2da169381bda014,0xce90da014c0da6ad,0xb6e150992da06905,0x5057ad099e90e910,0x690e9050e9da050,0xb0c6e15e9992da,0x98ade999e9990e91,0x949019956e00b109,0x9969399e9da0a6e9,0x969b969dae9eadda,0xc0690dad3083069b,0x1c70f0101ad5e05,0xda06905ceadda0da,0xae5e390202a01019,0x6e2a079a02a02a32,9]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 13 [0x5e4d274315095e27,0x43150e4d2784d931,0xed274315e4d277,0x4d9381d150284315,0xed274381d150278,0x1d502a5e74381d50,0x774d9381d5027438,0xb5e150274381d502,0x4150260da0d743]
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 134 [0x21b9120309302303,0x1212121209212291,0x920920922909217,0x1712039190391920,72622850659385872,0x192029034d02072,0x91b910101b903901,0x13912d70f1012913,0xc9091020c9209129,0x2934d0920901297,5086424830022162]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 16 [0x6ba0d7431502c5e7,0x31d5e502ab843502,0xab8431502abe5e84,0x2abf5e8fad431502,0x84319a52ab743150,0x2abe97431502abe9,0x98aa43152ab74315,0x52ab697431502ab6,0xab76431502ab8431,0x43102ab597643102,4628927893544]
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 298 [0x2d9232a2d92b92d9,0x21c941212913923e,0x9142014ebdc14249,0x17c941410943712c,0x930930904fa403fa,0x9fa303bcd6e343,0x92c9fa3093730373,0xecc9dcc9131eb421,0x3bb131312e6eeceb,0x9bb17ec173143437,0xc9dcc9dcf6e10dcc,0x1312c9dcc9131bb7,0x9009bc4fa4040913,0xdcec09431039ec0,0x1717bec091bcec1,0x1dc109009ec71371,0x97b73189ec7b73dc,0x31a0097b0310d6e0,0xe70f41fad4142031,0x4313dc14dc139109,0xe10a39121f910c91,0x10bd4090a0801a07,0x90408101a09f70f4,0xa27e8117e04dc10,0x20099b02009c937e,0x1d29a2199a0099b0,0x231247e9a019219a]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 15 [0x15028435c1502e98,0x35c1502698aa435c,0xc10276435c150284,0x27435c1025976435,0x1ed310264315006e,0xdb5b843150216e76,0x43150226e7431502,0x2db8410d1502db7,0x4315036e278a4315,288115279591]
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 227 [0x908957e0192199a2,0xa1312a1d28928928,0xa203109a09a29a09,0xa1d89029a010a1d9,0x890890899a06c02,0xa890202a1d202031,0xd20202020809a899,0x77e0808080267ea1,0x97e080108087ea1d,0x3069b90303022a02,0x19c9ebc969030a08,0xc95becc9131eb192,0xd1502301313fa312,0x1c47e49e6e11c180,0x32035b11c180d149,0x101d3bb388d323bb,0x1314957e4bf6e14b,0x913131015b14b14b,0x31300959dec59d0,0x94310ec09bc022d,26051040382992]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 15 [0xea2db8431502ed27,0x741502db09743150,0xea2db8643102ed2,0x7643102dbba86431,0x2db1976432c02db,0x6e864102db097643,0x23c66e84315023c5,0x84bad31502743150,0x287d74315023c87d,0x4315023c29843150]
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 281 [0x41fad4e91ae91ae9,0x4201e910205b080f,0xfad4190d0e95bfc3,0xe914891014210189,0x7e0a19950205b499,0x199e94967e0a5b0,0x1ae91ae91ae95b32,0xe91080180f410bd4,0x5be90a5b014810fc,86860860447004941,0xd1280f414201481,0x4987e41414021014,0x20d06917e0101413,0x5b080405b092d05b,0xb69327e3b1808190,0x25b3b1481b81b5b1,0xa199050540499e91,0xe96930a4997e37e0,0x5b010b105b99e95b,0x7171717108905be9,0x7119c901b2d00971,0x21f91016c3e10101,0x1717108901291391,0x1029270c91909717,0x9009c932971f3d09,0x7171716c171890d]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 15 [0x523c743150c923c8,0x74315023c784d931,0x315023c8431523c7,0x974315023c798499,0x2d0c92743102d022,0x2743102d02774310,0x2d027974993102d0,0x28431503ed274310,0xb1502784d934b150,0x43150297d7434]
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 181 [0xc901b2d011909010,0x9101b987d1010119,0x1717171718900910,0x107c90917c900917,0xc19009c997d09015,72547358018701062,0x7a7d06c19019a7e7,0x2682bdd90b7e8680,0x190906061908380f,0x9606c90910858406,0xe19106a081900960,0x91903919208190c7,0x1021021010120203,0x1020202010202020,0x20392020290f9020,41]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 14 [0x276e7434b503ed27,0x434b50c927434b50,0xb502774d934b5027,0x27434b5024c7434,0xb50297d7434b3bd5,0x8452d31c15028434,0x15027452d3150229,0x52d15024c74d952d,0x296e74315086e274,274768]
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 149 [0x1b90390101920390,0x20920b903901390,72401859785854994,0xe0910913912480f1,0x7d091020c91939d7,0x920901020c9e9d0,0x1201b9039f7ee7e0,0x2580f01239b90390,0x2390202039020e7e,0x292029010210f7e,0x7d102f9027022902,0x90101b91029129b,0x3977d101190b919,20517521]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 15 [0x2860d8631c10287,0x88431504bd274315,0x5028297944a31502,0xd027631028297431,0x76310c92874315aa,0x9310287431502f2d,0x3d2784350286b76d,0x4315083d27431508,0x5028794315087ca8,274593]
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 299 [0xd101818181a1b981,0x902611939029023b,0xd939d903bd12012f,0xa90d9392bd19d939,88287730031660329,0xa9039680fd9208e3,0x952290f902b7e197,0xd019503903920202,0x208e020718e0394b,0x1a8d964d72676050,0x92d928e81804bd80,0xac8ac64d1018d98d,0x33e07bd6bd15bd08,0x1a0201901190901,0x8e0100974dc3d0b9,0x901619bd8bd01013,0xea5ed3e10910391f,0x44d04d48e1b91048,0xd181ac101011a1b9,0x6139780f139109ab,0xabd13912129184d1,0x4091454040bbd509,0x43ebbd0945420406,0x91025240c919b5e,0x95009c934118e401,0x21209bbd53558e1,0x5c9515c95d7e2502,0x2724740520740cbd,230510679]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 14 [0x150a6e2763102877,0x200d66310284c743,0xa287631085a66310,0x87631028ba76310e,0x6310287976993102,0x31028197632c0286,0xa910287630281966,457699395171]
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 290 [0x10858dbd01acbd09,0x88e0978e68e194d5,0x4d10a4d54d14dd3d,0xd1ebd01880f10106,0x102cd511cd00cdfb,0x1010101b901a0190,0xa80f980f212bb910,0x22a2bc5ee3e63eb9,0x3cd1a692b288e121,0x1816cd2bb95cd4cd,0x2b86cd86cda4d74d,0x8100ade7d11a1b91,0x8cd7cdb80f94d101,0x1098e10181b911a1,0xacd9cdc80f2adf7d,0x8080b901a080201,0xbcd0809cdd80f7cd,0x1ccd010b901a0801,0xd0808024d802a8e0,0xddcd080acde80f8c,0xd20dac17d20d2b20,0xac2b0ebd10ac2b4a,0xc8eb8e8181a81b2b,0x81b81b08d81b21b0,0x8ac8ac0fbd1018ac,0xe8e8e18d8e1b2bac,0x27d1b2b1bac09ef8,0x202b0cd18bd2b5ad,0x2b5c6ad05c1a37d0,0xcd0139e29e19e010,0x5cd2d2b02b02b011,0x2b49e28d47d5c2b,0x79e69e59e105bd1,863531]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := decS stop_W 17 [0x1028096631028097,0xf928843150cad276,0x15091d2b6e843150,0x74315091dc6e2843,0x1d24ed84d6e31502,0x4315024ed7431509,0xc9284315091d2298,0x5091d2784315091d,0x8499315091d28431,0xe6e274315091d279,0xd9398d1502843150,74323625781124]
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 250 [0x99e194d501a89ee9,0xbe9010858b9e0a9e,0xb8ad7ad38d57de92,0x12cd519bd06bd102,0xbdcd0b4dbcd0b4d0,0x1d9ec9ee9d2d2b02,0x2d2b0aef9eb4de9e,0xd2b48d67de92be9d,0xd19114e02b7bd1b4,0xf80f4039190b91b,0x7e19a7e70ea01bd7,0x19390390f9039fbc,0x105ccd0190190190,0x7119c90095151515,0x9139121f91016101,0x70c9190917171012,0x9c9097c90910292,0x717171271710d90,0x901017119509101,0x90f015715171710,73470573892686224,0xcd1902519019ecd7,0x20151201901920f,0x201020250202521]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := decS stop_W 15 [0xc15028431502f6e7,0x8d315022984a8d31,0x50274315007e274a,0x631c1024974317e1,0x27e743150260d498,0x4a31502498431502,0x4974315022974994,0x315037e276310229,0x150276310c924974,0x6d9310249746bd3]
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 188 [0x292021020392020,0x7022902029202901,0x1909021ae01ae02,0x181812910391019,0x1192290129520dd1,0x950392bd19d900dd,0xfd92350a93922952,0x9522919505039190,0xcd0391dd01950202,0xd9c4d0502020570f,0x8d92ae81801dd808,0x2dd08cc8ccc4d101,0x9019090104dd3dd1,0xae010095dd03ae01,0xae1617dd6dd01014,0x95ae1b9109102105,0xdd181cc101011a1b,4248]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := decS stop_W 15 [0x25ed78435026b497,0x94315025ed743150,0x27497430a1502749,0x9743150247e76310,0x3105a496631024c4,0xba4976310ea24976,0x7699310249763102,0x2c02496631027949,0x9496631021949763,405537]
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 221 [0x458dd1392129139,0xc919094520409454,0xcd10c909102fa240,0x520574009c9094f,0x589dd0096ae099dd,0x98ae7ae1d4d5108,97126531172731613,0x51edd0dddcdd1bdd,0xb910101010101fdd,0xdd1810edb91ab91a,0x16980ed80edadd5,0xd1ed290fd4d10181,0x390f109ae101812e,0x801a0b98014ed3ed,0xed0803ed7a1ed080,0xae04a6ed018087a5,0x804ed4a2ed0808a,0xcc6920d6920d7ed,0x8181b69cc690bdd1,0x1018cc81b0caebae,0x1b69cc8cc8cc0cdd,0xccfaeeae8dae1869,0x69ddd16dd691b]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := decS stop_W 15 [0x10249663a9102497,0x49663102094976a9,0x43150257e7610209,0x1502743150f92498,0x843150277e7467e3,0x205d743150c9205d,0x3150205d784d9315,0xc9274315205d774,0x431b8d0277431b8d,288115686951]
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 229 [0xe1be0be010690690,0x906906901edd012b,0xdd10695c695ce2d6,0xd6905be4be3be102,0x6be1d4d5e969e9e2,0x9e90108588be07be,0x1fdd517dd03dd106,0x97ed0e4d5ed0e4d0,0x9bee969e9e2d6906,0xd69cbebbee4dabe1,0x694dd1e4d69e9e2,0x490f40190ecd191,0x901901901974ecd7,0x121016121d16ed01,0x123103ba31023129,0x21d1370209101390,0x13091391210121d1,0x93717131737123,0x7361610910202132,0x2009209ba0901310,0x910206209060606,0x2a03009609606ba]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := decS stop_W 14 [0x297e7436ed150278,0x743150a7e2743150,0x5230d784315027bd,0x150230d71d84319a,0xe9784315028bd743,0x15b7e0274315230d,0xed78431502c7e743,0x315027ed74315027,0x2e7e7431502d7e74,274768]
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 134 [0x2023038923022a0,0xf1313123b910203,0xc916121312dbe159,0x1213101212dbe159,0x131321b91212c916,0x6359ebe18932ebe3,0x2361020303212c91,0xba30121d121d1310,0x3ba3458932ba3894,0x91020103ba093020,1253675]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := decS stop_W 20 [0x57c278431502f7e7,0x4319a527ca84319a,0x9a527843108e5277,0x4319a5276a8430a1,0x52784319a527b3d8,0x4315275b74cc319a,0x2ac78499319a5278,0x319a521b784319a5,0xed1b8418e3150274,0x28e271d84315028,0x338e150271d84315,0xd8448e3150271d84,0x271d7431502ac71,0x15021b71d74f0d15,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 275 [0x4312421424010b91,0x12413121921fbe42,0x620ceca2b1d72c92,0xa2592ab24594ca62,0x121ce42462c94243,0x3a21313c21921923,0x1612ceca2c1d78ed,0x13aca133a690f1c9,0xe1641c91618ed410,0x603ce5941924ce3c,0xe1ce9ed310cefbe3,0x19ed58d14ce5912c,0xed9ed59ab591c9ad,0x7c19d1d2ca2591ca,0xc91612ca41312aed,0x1ca15910125ce159,0xa1013a6ce159c916,0x921232392493c213,0x1212134921261214,0x92925452452c9292,0x4012923124247474,0x9161eb1612951345,0x229790f51cb1721c,0x1cb4251cb12c9161,79755417110]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := decS stop_W 16 [0x5025b8458e315027,0x431502795b849931,0xad50274319a5f927,0x284319bd5027431d,0xa528c74c8d319a50,0x2843150268e74319,0xbd50274d8d319a50,0x4315d19a5028431a,0x278e743e8d150278,0x3e8d15021b843150,0x410d315022984]
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 257 [0xa020206921071691,0x4907a27a05027a07,0xa6aaed7c80d180d1,0x4a17107a491cc2d7,0xd147024a04a02020,0x4a8a7ceea1cea180,0xceac2d78d4ac2d1c,0x191c491c494a8a41,0x2dbfb2192192ea24,0xcefbdb48c43aea3a,0x9eaeb8ce7ceeaeb8,0x92192bed44e20421,0x407eabedfb8aea21,0x2d5ce1ebbed04373,0x21ca1c2d12912cbf,0x1eb1201591212921,0xeb1cb1201eb9ce12,0x6ce1212121912121,0x1cca1ccb12101a0d,0x2121212120120121,0x137c973192292526,0x6124932302329232,0x3236212134921212,3491491967769]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := decS stop_W 16 [0x50277410d150c927,0xd3150288e8410d1,0x27410d31502ac841,0x5021b7410df0d150,0x8a431502298410d1,0x315278a43150c928,0x78a431502788a4d9,0x31502b278a431527,0x7988a4993150288a,0x150298e78a431502,0x44a31502e9843]
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 252 [0x436296bb3bb6293,0x1890f5323cb32923,0x493161cb316ded12,0x149131f4dace4b31,0x30fed11d12162eed,0x149bce4b315914b1,0x4b16131310164b13,0x4b315914b990f0fd,0x159131f4dcce4931,0x6c915914beed105d,0xecedce131306b161,0x910defce05d51d59,0x94baad105d98d105,0x94b05d1fd4b59ab5,0x1d101d171615905,0x1de1fd0fd42d2020,0x4b4907a6a0207f4d,0xa107a505011d4b49,0xde4b14b101d17127,0xa4b4a11d4b313de2,0xa8a202011da8d174,0xa8a42074bfed11d4,0x21b9144b11d4b404,0x2a90f2a921716901,0x97115d7a9207ace0,7545130]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := decS stop_W 21 [0x92978431502e96a8,0x152b2e929843152e,0x9843502e97929843,0x152e984341d1502e,0x30a1502e98499d93,0xe97843152b2e9784,0x152e97ca843157c2,0x6a8430a152e97843,0x2e97b3d843152e97,0x84cc3152e9784315,0xe9ac784993152e97,0x43152e91b7843152,0xa8e74315070d2e98,0x3150f92e98431502,4610103372148]
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 347 [0x7792132321891932,0x624de27972890f4d,0x61315d2689c92172,0x121731389326eed7,0xfed424237217173,0xbce0192197924742,0x9791312792798907,0x317bb279270fd071,0x74890cce41921742,0x73138931312474bb,0x8921737c91636c91,0x6219c94312dce413,0x7b1d138921312c92,0xfce43a2b1d2c9ece,0xc926219c97231242,0xc1d2fd3a21315d2,0x16161c93ac1d70de,0x41013a1010137c9,0x91615951d412fd41,0x719d1d3a274721c,0x12741312d1d271fd,0x91012c916165de12,0x7c916166de13a075,0xde77923931917101,0x7977913731918901,0xb893ced349ced319,0x4373418902de742b,0xb2dbbb89fb4747ea,0x2192192893dedb0d,0xefbdb4747bb7fbdb,47949]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := decS stop_W 14 [0x502e98431502bbd7,0x4b8e3150274c8d31,0x502e9843152e98c7,0x431502cbd74d8d31,0x60d74315d1502e98,0x310260d597643102,0xd74f0d150260d74,0x8e315027415021b6,0xd8e7431c1528c74c,4396290]
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 131 [0x111d5de3131cbb91,0xf1bb12171013212,0x15919cecb13191b9,0x9219121dedbb1192,0xcb3131b912121211,0x2121201217176de1,0x10106031aa608121,0x261016aa60dd3bd0,0x1612126b23026b26,0x26952d1212916292,4851732769]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := decS stop_W 15 [0x50f8d743e8e15027,0x743f8e15027431c1,0xa3150284309e1502,0x44a396d15028ec44,0x229844a15022978,0xe431502298644a31,0x27744a150c92719,0x44a31502b2844a15,0x1502844a31502698,0x644a31027644a3]
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 272 [0x10c90f1323212103,0x92392a927dea9213,0x92032a923229a923,0x2035229039028dea,0x2a92f9a927272525,0x2a92a908a92a97a9,0xa930a92a9629c8a9,0x323fd232d9303232,0x9229254fd23c2292,0x915d3c5289562922,0x45d235da9225d3c2,0x209dea975725295,0x5150153073c02035,0x90a90ade72a92020,0x131307125d789708,0xea920307176fd5fd,0xa9212321232a92bd,0x212a93029a929c12,0x8208082020229a9,0xe202cde1dd4bd082,0x9c235d54fd0a9dd,0x67fd9c60d9c5fda9,0xee505fde08ede9c,0x51215d90f2032350,10493]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := decS stop_W 19 [0x2b0d844a3102597,0x44a35026b744a315,0x6a698431502b26a8,0x64315026a8431502,0x26a5976431026a7,0x8431502b0d6a8431,0x22978ec4364d1502,0x64d102298464d150,0x829e431502298643,0xd297ec4315056d29,0x3150229794315056,0x8ec31502b2298ec4,0x2298ec315022969,7259185]
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 295 [0x6fde90f0145d29c2,0x203209ca902326b2,82049759151723177,0x5d79703731302535,0x890f9123077c0205,0x7017373189797279,0x23279802713d03d0,0xd792f90f79279203,0x229792aa20279265,0xf8798083509c808,0x8aa03d7905075d0a,0x28295d50585d08aa,0x23213d42d0202320,0x32a92020aa79020,0xf921eea90d9030d9,0xa97a92a902928972,0x12da90a90809ca92,0x303232a90a98010,0x939039a90a932f93,0x9d900d3039a9339d,88134174134997777,0xa92039c4ed922ee3,0x96722ee02a90e1d2,0xcd937a97307a9328,0xa93737a9d9736c36,0x38a983d930808a90,3149104]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := decS stop_W 21 [0xd7d8ec4310229598,0x3150c92843150229,0xb27ec43150278ec4,0x31502d7d7ec31502,0x79ed8439e3150274,0x6d15022979431502,0x396d150229698439,0x229843dbd102297,0x431502298449e315,0x7864310c9229809d,0x5022979430a50229,0xb4315022980b431,0x29794315022990d8,0x522976984cc31502,0x6431022978431]
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 333 [0x72720d97232d9203,0x300d1ee2292023f9,0x3032000d32d200d2,0x3e1d3232301a0f30,0xd59303ba30930e1d,0x2303d93730e1d3e1,0x73036932d6903290,0x6932922926932d69,0x3f9229230f942692,0x53072a0f0203732,0xa973a9171d926762,0xf68d908de868717,0x230202920d9683a,0x20303030202f9027,0x620604fd20aa0aa,0x42f9260626012d08,0x47429268947474f9,0x23ee032450740452,0x3032323050303067,0xd701732c43023d9,0x37373031f903230b,0x72602e1d05703407,0x923d676023d72126,0xd075925d73189078,0x1aa84020aa7b5da5,0xa935d5a94050603,0x6060c4d64d60300a,2509405]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := decS stop_W 16 [0x229743102297598,0x6d3150229843180d,0x9843502b2792984a,0x229698420d315022,0x3102295969864310,0x274350279296984,0x3150269e74359e15,0x298aed4315022984,0x3da1502743da1502,0x79298431507b2974,0x4a91502297643502]
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 259 [0x26b2031c0d2c0d62,0x2b5d6b010309b45d,0x6d9055d9de7060d9,0x30309fd4a0f0260,0x3700dea020f90373,0x7ea0209fd470720,0x2152d71710127101,0x101310131314ee13,0xeea5d101303d5fd0,0x3101231b3d31c5d4,0x5d101313d6fd0101,0x724206c17d5db3db,0x62d5dc5d07076cea,0x1262621232621232,0x213268a921631030,0x61212186262626a9,0x662d662d662d662d,0x9a9295a0f25ee41d,0xe20619d913162d22,0x89dd9606d9065dbd,0xe425ee4202120afd,0xbfd424242afd426e,41948830315106]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := decS stop_W 14 [0x2909743150229098,0x864310248d741502,0xda1027643da10229,0x297643107b297643,0x430279297643105a,0x229864302192976,0x310229a1d8fa6431,0x297643a910229864,0x31022909864a9102,100]
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 416 [0x6215a262296a0f72,0xa22922920a2692,0x3bfd25a2633d6213,0x1cfd2297a0f72921,0x921317ee5a33d612,0x1213133d64919929,0x8a0f8685a33d65a,0x1316831d68686131,0x68a931a98a986826,0x99a0f08a98a96868,0x818129ee8ee6230a,0x6862ae28e1818181,0xa9dfd6bee41daee,0xa0f8fda9ba0faa0f,0xddeecee61318310c,0x75d8cdea9010d962,0x6efd89d606d96d90,0x3110ddde8686d960,0x6843d6868aee6861,0x860d820868626131,0x4efd8eee60d1bee,0xe86862ffd60dc5d4,0x868dfd6861313bed,0x301026131686860d,0x308012d030303030,0x3d9080820fee230,0xa0f2020320323203,0x6206085dfde208d,0x660d060de5d60fe,0x4c24c20253d60106,0x603000eea0f2010,0xde5d1fe6062dd5bd,0x4825253d606e5d60,0x8248fda95fa0fa9,0xb1050315a840602,0x995d50b0ee5a90a0,0xb1cee8ee60300a0a,0x45a6063dd6bd0b10,655128561545213]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := decS stop_W 17 [0x9295976410229097,0xa431022959843027,0x29843150279e298f,0xd792984bed31502,0x489e31502743502b,0x298c7431502298c8,0x4ced310229743152,0x502743ded1502298,0x150b1d229843ded1,0x7fa4350272d29843,0xf8d2974315021cd,0x43150e3d22984315]
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 189 [0xb1b0f0b0fa910e0b,0x312fe5a610b120e0,0xa1990b990b153d61,0xbd10bdee9ee61315,0x8233d65a65a64dd7,0x2d5df1d0212026b2,0x26202b3d03030203,0x1032f90303262323,0x2d921f9208404202,0x2f91721201f920d9,0x2d9262d92d92d9f9,0x902f90a90320d926,0x303030210f9010a,0x3f97303a3073032,0x9219fee232032f92,0xf9232f92d923f92d,9075]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := decS stop_W 16 [0xeed7431502eed298,0x15051d2298431502,0x27843194d0229743,0x4315276970b43150,0xd150269864310277,0x764341d150284341,0xd10259764341d102,0x709d31502b274341,0xd0c92743150b1d2,0x74a6d150c9274318,283687324818]
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 174 [0x2a92d92a9d92a9d9,0x697370d912120d9,0x1710d90d9217a9d9,0x292060d971717127,0xd2b0f2606d90292,0x934ba309292c3506,0x31560597b52c3bc5,0x91aa009059095917,0x60a6aa6096060960,0x7897906c027920c9,0x7902020807920310,0x79080808023fe792,0x202024fe08079080,0x3030606030303030,24842897]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := decS stop_W 14 [0x5969864310c92698,0x3150c97b74310c92,0x2e1d743150c95a74,0x74350c9219743150,0x10c97b74150c9209,0xa764310c925a8643,0x3102e1d764310c95,0x21986432c0c92764,0x430c9219764310c9,6]
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 265 [0x3013009101010313,85578357513662769,0x262613262060601,0xf5d601f5d6020602,0x20262132620f5d60,0x9010a01990137061,0x5fe6131493fe0a62,0x1060606040606060,0x180180103ae02180,0x1801010515dd74d0,0x10d6074d6fe12182,0xd613149080804906,0xb0f8402610d60110,0x30a604b0f840603,0xa7fe6064ae38e01,0x7fe60606060f5d6,0x608249201960604,0x6060490808049062,72944114079142530,0x63b66dd8bd018018,2627198476593]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := decS stop_W 16 [0x299e76410c92097,0x74150c9261d74315,0xc982d284315a9e02,0x43119d0c92743150,0x25d64993150fed7,0xd7431025d5966431,0x25d1b7fa4315025,0x74b9e31526974315,0x125969764d931269,0x499d931526984d93,6913246040104]
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 178 [0x90a309fe4068fe40,0xa67dd9bd010a019,0xfe606131494fe0a6,0x1020229030202305,0x9101209010202090,0x197c06060607020,0x18afe8afe61a094e,0x6b30e6bfe6131613,0x1213232a03131312,0x2101292a021bfe16,0x13b9310913013031,0xb0507c0707910910,0x7907907905085077,0x859c7957908500a0,2547042750032]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := decS stop_W 15 [0x43026b66431026b7,0x1025986310231d66,0x431026b597499d93,0x50231d843026b596,0xfa4315026b849931,0x26b74315026b1b8,0x3d9e5026b7c9e435,0x6b1b7fa435026b74,0x74e9e31502743502,333180142290]
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 194 [0x9c068603089c2068,0xfd868260613189c8,0xabd18181613160d7,0x9b96966b613168dd,0x6dfebad1cfec8d16,0x42d2026dfe40ecfe,0x25b0f5209b042d0,0xd23126b21326b262,0x316b121326b12684,0x40e7a7c502907a01,0x3fd2023f90303020,0x390120f902126120,0x33929323396b0f31,0x2129184d16139139,0x218b0f7b0f323230,0x212984d16129b0f1,0x1391ade101060321,265]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := decS stop_W 17 [0x5b1d27431f9e5027,0xd93150272d84d931,0x50284d931551d274,0xd3150274d9315d1,0x277315021b31d742,0xfd1502784312cd0,0x93d7430fd5027743,0xa150293d8431507c,0x8431c3d507c28430,0x7c28431507c229d,0x1507c290d80b4315,0x4315023cd7843]
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 196 [0x30310109103ab0f1,0x3720b0d303032930,0x2012912912913020,0x916952d102102017,0xe29619090131cb12,0x960962960910ef,0x2090207201020219,0x901297c9091020c9,0x292ffeba09500920,0x923710929000fba,0x8d02af902efe1920,0xc91202020720ba2d,0x119121212c91c942,0xfa40323094524532,0x7589305303093095,0xa2000f8902a23893,0xfa892fa2a1fa2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := decS stop_W 21 [0x7c27843150274cd8,0x3157c27698aa4315,0x27598643107c2784,0x313d15027843107c,0xdca75cd431502784,0xc3d502ca843150d4,0xa80b431502ca8431,0x27ca698aa431527c,0x864315027ca94315,0x27ca5986431027ca,0x430a1502d4d84310,0x278431502d4d6a8,0xa1c3d5028430ae15,0x8431c3d5026a8430,288115268327]
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 365 [0xf353093020352309,0x94545fa404505100,0x5095891354148928,0x95fa404545454208,0x2020952454100f50,0x22922a5252092095,0x300f758e20200f70,0x30950203530400f2,0xf359359353ba309,0x1290ffe092953550,0x9120092371092092,0xf5351212121231c,0x53032309fa505020,0xfa5050510300f531,0xd750900975b1dca5,0xfa509595173157b1,0x15212bb0f4213130,0x505272b1d2c9600f,0x509500f5105400f0,0xf1502009585cb0f1,0xfb1d515cbdfa5700,0x20525a00f900f800,0x8952fa5209525120,0x4ba2020f902af902,0x2020202192a50240,0x90f9020892895020,0x42f93a412c924202,0x9231203a402192f9,0x9279213219792927,0x2194924203a79027,0x2032196215914924,1205654]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := decS stop_W 19 [0xfd27743150272ae8,0x433ae15027843151,0x229d86cd43150278,0xa1502b3d8430a150,0xd80b430a15028430,0xa15028430a150290,0xaa430a152784cc30,0x10278430a1527698,0x430a10275986430a,0x78cd84ae43150278,0x30a1502b28431502,0x5028430a15026984,0x6430a10276430a1]
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 362 [0x33a13a0910161313,0x62163a13a59133a1,0x2922926262622962,0x212659721591192,0x1313149b00f53153,0xa253109162165915,0x13124890b00f4193,0xa0b0d702c00f3a89,0xf4054050703a073,0x4242c550e4242d0,0x4703a89402c43409,0xf404240360e3a89,0xf94240f9020402e0,0x40504040f00f00d0,0x4740274304570e45,0x390e80e731890789,0x60e4040824aa0420,0x4580e49dddbd5405,0xe3a02c0d05242430,0xe23a029b23a2050,0x4ba20920323090e7,0xa23730b0d362f923,0x10f48937f00f3433,0x31307ea037020200,0x94706c3724890701,0x3b0ea0e7313077b8,0x21283242110f420,0xf4212db0f4302aa2,0x40aa8aa310f82210,0x380aa808aa8a0e40,0xf4410f0821eb0f8,593]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := decS stop_W 19 [0x2b0d8430a102597,0xa430a15028430a15,0x278430a15021b8f,0x4315026a85ae4315,0x6a84cc315026a80b,0x5276a698aa431527,0xa8643150276a9431,0x276a59864310276,0x774315051d278431,0x17cd0277431551d2,0x277436ae15027843,0x31502b3d74a6d150,0xb4315074d780b]
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 309 [0xf1d020c0d2c0d282,0x3420aa403202b0e,0x10f2702902027024,0x1200d270b0d20206,0x309302c32952c350,0x3052c359359353ba,0x507972710f505431,0x2c5431305025279,0x90702020792fd8ed,0xc543150202810f07,0x75c1d7c57c504053,0x5d73157c1d027009,0x2a93130589095592,0x10f79542792fb0f1,0x540505272c1d2fa9,0x5aa824050c0f135d,0xc1d5795fa5a10f79,0x20525c10fb10faa4,0x9525c0d052545d20,0x917131706d17100,0x97b297161610929,0xc00f2960090093a,0x3a0096096296091,0x9290302072010202,0xf1c0f06d2930930,0x3043a371e10f09d1,0x4ba3093090454035,356538463635]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_49 : List (List Nat) := decS stop_W 18 [0x33d784315074d77,0x4315033d770b4315,0x276980b31502b278,0xb315276970b3150,0x2759860b4310278,0x4315027ae780b431,0x3150280b31502b27,0x80b315021b70b499,0xb1d27743150b1d27,0x743acd1502784315,0x50290d7420d15027,0x643102790d8cc31]
set_option maxHeartbeats 0 in
theorem stop_l_8_49 : LevelN true stop_T 8 stop_d_8_49 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 271 [0x10f5d00f40c91909,0x90103ee40c909107,0x10f3454535009c90,0x535935934093094e,0x9532a422a592ba53,0x232892593ba09430,0x52020ff10f323593,0x9345359307430953,0x3637317389632910,0x9759589309374559,0xf409303090454055,0x345303593593f10,0x20f50930950550e,0x2c0422c530593593,0x3030935253252065,0xd297a07a07050250,0x2969069769096906,0x6037313030373030,0xb0d229205902960,0x37120f251d720303,0x92903129162917b1,0x30093a0971d10f0,0x530560e03103120f,14014436105]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_50 : List (List Nat) := decS stop_W 18 [0x76984310275990d8,0xc31527697cc31502,0x502784e7d310277c,0x43180d027748ae31,0x15277432fd150278,0x976aa43127749ae3,0x99315278aa431275,0x9843f3d150278aa4,0x275969864310276,0x98431528c7698431,0x52769843153fd276,0xd3152769843f3d1,66]
set_option maxHeartbeats 0 in
theorem stop_l_8_50 : LevelN true stop_T 8 stop_d_8_50 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 242 [0x509533a0313a0093,0x96171374141093,0x59174092c0f15171,0xf4009009451d1009,0x96060960810f5e00,81100046930937344,0xf706009290f90202,0x609606091055d010,0x6060403730202009,0x5906096059145450,0x90590591070e5590,0xd1d7c0505055905,0x170971010915277c,0xe01310313009123,0x13610a5d101303da,0x13db0e0131023013,0x171596b10b5d1013,0x130961715971597b,0x3171759158938915,406064210204951]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_51 : List (List Nat) := decS stop_W 16 [0x27697420d1527697,0x764312769744fd15,0x1527698431275969,0x843aae1502784993,0x2b6d7843150275fd,0x431502739d843150,0x31502784315026c7,0x7b77489315027489,0x79431505a7743150,0x5021978649931502,1073]
set_option maxHeartbeats 0 in
theorem stop_l_8_51 : LevelN true stop_T 8 stop_d_8_51 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 324 [0x5937159159171591,0x591080e559059091,0x9590959059095909,0x1090e55905909590,0x57c0707d1d00959,0x9659419159411905,0x912119c0d1313131,0x9622949241963011,0x6597653262059121,0x5121529b62121252,0x2296296029240563,0x6596589131029229,0x670d600f4153772d,0x40205431910f461d,0xd46470d6596ab4ab,0xe170d61306402070,0x23c0f0416e161da4,0xd670d6596ab61241,0xd220f470d670d670,0x312461d24c0f0461,0xf40619091313161,0x9606091065dfa11,0x42495c0e62ba0096,0xc0e659626ba13149,0x20f4950202495312,0x20205077c0d1d202,0xa262292549242105,0x2320f6262031aa2a,0x2312616d59606213]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_52 : List (List Nat) := decS stop_W 14 [0x5020977435021977,0x26c764310276c841,0x7648931027864310,0x43107b7764893102,0x5a776431025a786,0x7864993102786431,0x432c02770c643102,0x2197764310219786,25648]
set_option maxHeartbeats 0 in
theorem stop_l_8_52 : LevelN true stop_T 8 stop_d_8_52 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 490 [0x6d6212125c0f4942,0x2132aa420f621311,0x41613116d6596261,0x10f29d0e60a12999,0x6515129629131492,0x40e0e65131d0e659,0xd465145456565145,0x6185841656594526,0xd61310485840536d,0x6596d4d94d515126,0xf4172d656131454,0x26d431a10f461d70,0x20f457ae68e40506,0xf46c0f0ab6596ab5,0xd53820f46720f620,0xf0426e161db4e170,0xf68ae78e184187c0,0xf46596aba20f920,0x461d88c0f0461db2,0x131d20fc20f61318,0xd26d613101ef0e6,0x1075dfa310f40097,0x9606060960609609,0x102018585185185c,0x50510e20f1920f65,0x1adda4d5151096ae,0x9510d68418515109,0x520f613149485844,0x30f51515f20fa20f,0x54659610d609a4d0,0x50840c0e6561314,0x5050b20f495aa15,0x30102510511e0d1d,0xa03030359303030,0xaa0800f92d4321e0,0x60aa6bddebd06031,0x48256c0d606aa659,0xf84aa02082449549,0x20f620f6031aab10,0x50130f69c0f6050c,0x6cddfbdaa19d1030,0xaa1314aa11e45960,0x84bc0f4948ac0f26,0xf61313b61900f841,0x330f230f1d20f720,0x31630f530f4430f6,0xb6ddd0cd14cad1aa,25108699044195]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_53 : List (List Nat) := decS stop_W 17 [0x910277fa64310278,0x977643102097864a,0x9931027598641020,0x75980c4310275984,0x1502bae78fa43102,0x2784315c4d27743,0x31502cae7436fd15,0x502747fd31502784,0x315035d27847fd31,0xd780c48fd1502784,0x261d770c4150261,1045]
set_option maxHeartbeats 0 in
theorem stop_l_8_53 : LevelN true stop_T 8 stop_d_8_53 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 269 [0x3503030350913030,0x10f410f40a00f4c4,0xedd1cd06031085dc,0x569b60a6065960a6,0xe465f0e46514540,0x545960a45454540e,0x199599416560a654,0x9495d5510f44950a,0xf6501e820f61314,0x2cd51510a5454573,0x2d0e61316596fdd,0x203030205020502,0x303030331e09b03,0x42051d0945406503,0xd651d091751d0943,0x2060203030202051,0xf90404030403069,0x73230210f9010301,0x2903020320730303,0x2362903f90102023,0x3032932930202290,0x31e21e320597259]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_54 : List (List Nat) := decS stop_W 15 [0x2f7d7431502f7d78,0x84315029fd743150,0x82d2774315082d27,0x7843119d02774315,0x94d027743150272d,0x274315d150278431,0x9d10259764349d10,0x27afd31502ac7434,0x1502eae74315dae0,0x4993180d02743]
set_option maxHeartbeats 0 in
theorem stop_l_8_54 : LevelN true stop_T 8 stop_d_8_54 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 165 [0xc4209ba50952c409,0x2120939cc0f09452,0x90092142c10912c,0x92171091b0d212,0x1209171717171209,0x51071616109123d2,0x91aa620900920901,0x93fd040096096060,0x90207203a1032022,0x2960910610f29600,72622758584475798,0x2606060602902072,0x90201030120106b0,28544139527]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_55 : List (List Nat) := decS stop_W 15 [0x2fae743180d02797,0x31502b2c6d843150,0x2b6d84315020be74,0x3151be027431502b,0xbf92843152be0274,0x99315059d7431502,0x69d64315059d7974,0x8431069d59664310,0x1027986aa4993102,0x64310279d76aa43]
set_option maxHeartbeats 0 in
theorem stop_l_8_55 : LevelN true stop_T 8 stop_d_8_55 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 140 [0xa9fd0408a830f010,0x21617146d0202308,91989618449780752,0x4030b91010101216,0xf407b03403130373,0x197c07ea0fb20830,0x930f61a0ea019ea0,0xb926b30e698930f8,0x790797a790798790,0xe4107a87907907a0,0x4a4840a30f44a041,0xb30f86d94a48404,0x698dc0f6d969]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_56 : List (List Nat) := decS stop_W 15 [0x102598643102d3d7,0x4310279598aa4993,0x5974310279d597aa,0x4315f92743102d3d,0x50274308d15027aa,0x503be2d3d84bcd31,0x434be1502d3d8431,0x102743150218d698,0x3f3d102597643f3d,0xfd69843150218d74,70340651]
set_option maxHeartbeats 0 in
theorem stop_l_8_56 : LevelN true stop_T 8 stop_d_8_56 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 226 [0xf06096908584009,0x27a07a690c30f0c3,0xa7a27a07a07a42d0,0x4a04a051ef1d0104,0xf1d0f1d024a0d30f,0xbd926bd924a024a0,0x96902523a0096926,0x30e30f0e30f06b0,0xc9a4ea022d4022d4,0xe41e8c49a408c40b,0xa7beabce1ddbea51,0xaea027024022d40e,0xfa30f4a414241423,0xf23c204abc32dd30,0x4204092923239b30,0x2942054545fa4045,0x32d3a47405074040,0x1717101354a03029,0x12f30f1018171717,0x30f2123202b0d212,0x717101716c152d1f,369]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_57 : List (List Nat) := decS stop_W 16 [0x1025976420d31027,0xd31502bfd8420d3,0x9845be3150269842,0x279698649931026,0x4993102596986431,0x2698431027959698,0x15026be74315070d,0x69743150f9269843,0x93189d0274315f92,0xbe743189d0279749,0x315028be74315027,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_57 : LevelN true stop_T 8 stop_d_8_57 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 204 [0x169169131698101,0x6c14a1710716921,0xa07a07a101017121,0xa07a07a79003d107,0x104a04a10107a107,0x5d04a04a171e61e0,0xa2107a4a04a04a4c,0x4a07a013d107a07,0xd91e81e0104a04a1,0x279202339104ad5,0x52d1071030318979,0x894724207b89017b,0x1eea7ea8c7143731,0xdb7db8c07b8981e6,0x898c089ea7b23d8c,0xf8c07b7ec0f8c70,0x1e8c7b23d140f004,0xa08aea06a7c091e7,76174423330274318,59906]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_58 : List (List Nat) := decS stop_W 14 [0x2c6d7431509be27,0x15021bc6d74f0d15,0x1502743150abe274,0x4392d1528c74bbe3,0xb6d1b843150cbe27,0x431dbe5027431502,0xebe27315021b39d7,0x743150fbe2743150,0x31507b74315020ce,1177]
set_option maxHeartbeats 0 in
theorem stop_l_8_58 : LevelN true stop_T 8 stop_d_8_58 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 101 [0xb21612621232a1e2,0x1e3131a1e121291c,0x939119121191691a,0x9fb639146d104934,0x219612049212713,0x291212cb2b910101,0x123131321b9121cb,0xd0119010b91010b9,27237]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_59 : List (List Nat) := decS stop_W 14 [0x50ea28431507b797,0x43150ea279849931,0x209764315070d28,0x7643150f92849915,0x5027909743fb1502,0x15027431503b2741,0x743503b21974e0d3,0x5021974e0d350219,0x3150b4d20984340d,4]
set_option maxHeartbeats 0 in
theorem stop_l_8_59 : LevelN true stop_T 8 stop_d_8_59 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 331 [0x20afd190240f1910,0x927907796a897120,0x317340f797a79207,0x317b1e4041407891,0x42042404069d7401,0x3079022a07440f47,0x19790fc0f790790,0x49292540f7903979,0x779099291202056a,0x6ac1e07a0129540f,0x84024107a100ac1e,0x4db343942240f419,0xd0f4dbb1e4304aa3,0xb4aa4db48c424db0,0x2640f40a394aa0f,0x3d8a020205ad4e24,0x1d0f41b1e46ee5a6,0xd8a63d0a5a074041,0x3d8a5a0a2d0f5a63,0x40295a08a4204906,0x40f0a10a10a99012,0x9d240104a0a298a6,0x8a0740bfd5a405a7,0x104929726390740f,0x3949f2d320f63913,0x249a97a901292131,0xf493949394923239,0x1f2d420f613123d0,0xa956da973d149213,0x21b2394924923249,0x2490840f404d0f21,0x429452e940290123,353794058514]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_60 : List (List Nat) := decS stop_W 13 [0x2a27431502a2098,0x7438b15020984315,0x209bc74150b4d209,0x9741502096c74150,0xb150209741502a20,0x7b74150209cb748,0x643107b797649931,0x7d102764310222d7,25658]
set_option maxHeartbeats 0 in
theorem stop_l_8_60 : LevelN true stop_T 8 stop_d_8_60 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 333 [0x7402137462941741,0xd6a0d429ca30674,0x718912412891317a,0x3160724270462914,0xa4213137a0d62961,0x2292483d42492948,0xb4199294a2308a49,0xd0f99e9995425fc5,0x96d0f994925b9915,0xf29199e95b322a1e,0xc498d0f29fcda7d0,0xa371e99929129e9f,0x2d62961299941e9d,0x629172d499d0f297,0x13172d6596515129,0x9ca137a0d6296174,0x9462917e4e199419,0xd613149cfdad0f74,0x95a83d8a427131a0,0x25af4e247283d492,0xe5a4d0d992129921,0x7471cfd41bd0f47e,0x124a175a2983d8a4,0xd0f2979291299929,0x1566d8a29266d6ac,0x7a77952792754929,0x75d010805a66d6a5,72504684732391545,0x8a04efd0808a940f,0xdd0f1018161908a0,0x20f183cd11a11a10,0xcd11a81876d876de,63634997636]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_61 : List (List Nat) := decS stop_W 14 [0x22d5a764b7d31027,0x643a7d105a764310,0xce5a764b7d3105a7,0x626d3105a6643101,0x5a79764993105a7,0x86499310ea286431,0xce102764310ea279,0xa864c7d310276432,0x2ba79864993102b,25649]
set_option maxHeartbeats 0 in
theorem stop_l_8_61 : LevelN true stop_T 8 stop_d_8_61 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 331 [0x2d105cd11a11a11a,0x3cd11a18fd0f1811,0xf18110d0e0f14918,0x18181876d876df20,0x11a1e0f110d184cd,0xe0f18143d14925cd,0x10110d490811a182,0x30f6fe181d1eb91a,0x50208698d1e8d1e0,0x843d797a018a40f0,0x826a87a106a0496a,0x88a104a10db40f81,0x843d844a404843d0,0xd190d1202028a10d,0x5031d791ed7cd90,0x7a797a0798279079,0x9131794979431d79,0x41404190d1340f7,0x9d240413131de1e4,0x4824042ed8cd31d9,0x8440f431d44a4240,0x1303e0f8026841d6,0x8418505151261316,0x5045465969ae98e1,0xb613165613184058,0x9827905024902066,0xd40d140d17907a07,0x9441d797a793ed9c,0x47942d7913179497,0x1d4140d1404e0f40,0x48402c40f48a1314,0xdacd41da9d404a40,0x4f1d441d44a44e]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_62 : List (List Nat) := decS stop_W 13 [0x3021976431070d27,0x986499a910276499,0x9102097649931020,0xcb76442d31027649,0x764310f927643102,0x30219797643fb102,0x5d27641027909764,0x64310261d7643103]
set_option maxHeartbeats 0 in
theorem stop_l_8_62 : LevelN true stop_T 8 stop_d_8_62 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 339 [0x795e0f07908a40f0,0x8680819e40fd40f0,0x1d40f811e7906a80,0xa87a106a049797a0,0x7985d0106a02f1e6,0x40f79526a06a06a0,0xa05050506a49085f,0x526a0504906a00a5,0x56a150f5a050f79,0xcd09901099010b05,0x515e40f05a6a5edb,0x6a5a0a797a01095d,0xc1e02e6a0107a10,0xe5d0796e0f0106a,0x906a002e6a0f1e6a,0x807a0497e0f87981,0x6a85a797a05086a,0xdccd08408084026a,0xaaab40f84940f6e,0x4141e1e40250f340,0x61e41e400aaa8e0f,0xf0a350faa4db71e,0x8405a25e840fb45,0x4eee5a8aaaea8e08,0x44a40419e0f41e1e,0x5a0aae0f5ac40f8a,0xa0a4a0a8a0a12e8a,0x4a350f3b188a63d8,0xb550f812e8a88a10,0x8a3b44a4048a8083,0x40650f5a40b40492,0xf0a10a10a990a4a,0xb408a104a0a6a45,0x5a8a7eddcd05ab9d,0x740f8a5a44a40ffd,0x69750f0303010303,7216385885840]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_63 : List (List Nat) := decS stop_W 13 [0xd31027643103b27,0xd7643077d219764e,0x21948d7643021911,0xd764303b21976430,0xd30219764302192d,0x976430219cb764e0,0x10b1d2764340d021,0x9d664310272d7643,6566153]
set_option maxHeartbeats 0 in
theorem stop_l_8_63 : LevelN true stop_T 8 stop_d_8_63 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 334 [0xaeb8e18181818181,0x961310be0f49686b,0x6131550f49130f64,0xec8e084902020f2d,0x90149ce0f25049ca,0x8496493b49a956da,0x4984982493490490,0xee0f83b81de0f498,0x13230f124969381b,0x3b0f0ffe0f818249,0x50f8c9d8b81b6938,0x128d8e1b81b8b838,0x1f0f86828b13330f,0xf868dfd6861313b,0xf491492613168695,0xaee8e18181818a50,0xf61313b2f0f4986d,0xf3b68f2d6131430,0x2e8a84104a4f0f3f,0x4048a8083ba50f81,0x3d493b4928a3b44a,0xef8e73d84912a927,0x95f0f530fa9249ea,0x6d28a956da973d14,0x79824934914973d5,0xe6a8187a8496f0f8,0xf7926a86a83b8f1,0xa00d7a2797a00d63,0x493b950f850f4926,0xb4917f0f49801240,0xf3b149fae09e03b1,0x96933b4840f408f0,0x3032493b4912d14,0x8069b50f03030301,0xa0830691a6903080,430128]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_64 : List (List Nat) := decS stop_W 15 [0x9d102764310e3d27,0x7a764a3d3126643a,0x27643127a6643102,0xa910209664cfd310,0x9126645bda910274,0x64a91027a764a3da,0xda9102764a9127a6,0x64310b4d209864cf,0x96c864310209bc8,6566146]
set_option maxHeartbeats 0 in
theorem stop_l_8_64 : LevelN true stop_T 8 stop_d_8_64 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 339 [0x803030a30a08303,0xe060690690806908,0x66b60a606060be19,0x60af0f8409f0f840,0x1be29e093e606030,0x659600a600fe606,0xcf0fbf0f069b60a6,0xb05900a6ef0fdf0f,0xb0aab0ab2be39e0a,0x6a07908080ab9ba,0x42e32e22e026a06a,0x690a672e62e052e6,0x53d6e2dd2d0a2d60,0xda49e069069600a,0x5c6905c990da014c,0x6063be59e0602da,0xf4c4069b60a60a6,0xe101f001f40ff,0x4be69e0a3e606031,0xa6065960601fe606,0x1f301f201f069b60,0x9e0ab05906501f40,0xb9bab0aab0ab5be7,0x6a07900e0106a0a,0x4204099e9526a06a,0x914fa404e9994505,0x15fc22e45454695e,0x9569510701f5601f,0x20c50f15e95850e,0x8feda89e599e9505,0x32eda5da0b582e15,0x65f0e65145406512,0x54596545454536d4,1698883156]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_65 : List (List Nat) := decS stop_W 14 [0x2a27643102a2098,0x76438b1020986431,0x10209cb86438b102,0xc76410b4d2097643,0x102096c76410209b,0x209764102a209764,0x6410209cb7648b10,0x92597431070d2597,0x431035d25974310f]
set_option maxHeartbeats 0 in
theorem stop_l_8_65 : LevelN true stop_T 8 stop_d_8_65 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 466 [0x471d636d41c50f41,0xe41c6e405431d50f,0x4603060801f6be99,0xe413471d050f730f,0xe18418901f1a0d52,0xbea9e14b6e171d65,0x1d848a01f0436d67,0x1df40f4e0e613167,0x420a0d6131613147,0x45405240498245a0,0xb458beb9e4d0d0b,0xa4308a4945a150f4,0xf85a8a8262e4d0d4,0x4985a844a4041b01,0xf45028a08a04a08a,0x5d50f79505495c01,0xa7959fe6a5055a82,0x9272e6a56a650f45,0x5b22e4545454199e,0x91d01f995b99e999,0x4e9fce9e01f99499,0xfc5b1310b1f01f0a,0x949111f011f99199,0x999eadda99e96939,0xda582e0b5e50f15e,0x182e99c9ee99932e,0x59941dae9da1310b,0x5211f449586d6199,0x1e311f613149410e,0x142e65454586d650,0x13165969bed9e515,0x1d86d6e50f4172d6,0x1f1652e431f50f47,0x171d75e199419941,0x11f49486d6abee9e,0x613171d20e4611f5,0x5a40b4d0da0d6131,0xd8a62e44a4d0d96d,0x99410b5a85e0b4d0,0xabbef9ed0d990b14,0x20e41711f42fe5a8,0xd8a96d5a44a4d0d1,0x5154983d8a144ad0,0x11f7910e51599599,0x157a1596d5a911f8,0xf50f79502ea11f6a,0x795fa72e6a596d5a,0x7a55a6acbe0ae50b,0xfb0201966d6a5a79,0x9bc0d0202020200a,0xd09b02033a3060f0,854451563077361]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_66 : List (List Nat) := decS stop_W 15 [0xd25974310261d597,0x310272d5974310b1,0xd2597431099d5964,0x3a9d1025974310e3,0x7984993150c4d284,0x503ce2743150c4d2,0xe274315024ce7431,0x50f92b0d8431505c,0x7499315051d28431,0x6ce274993194d02,17173]
set_option maxHeartbeats 0 in
theorem stop_l_8_66 : LevelN true stop_T 8 stop_d_8_66 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 109 [0xf03020331e02302,0x39b02030e690216,0xa0202039b39b0203,0x430107a779027907,0x490604040260f41,0x3403406030692023,0x204040aa260f4ea4,0x7903107029024920,206970684048]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_67 : List (List Nat) := decS stop_W 18 [0x928ce8431507ce27,0x150f929ce843150f,0xe8431ace50f92843,0x95dd2843150f92bc,0xd43150f92843150f,0xd843150f9238d866,0xcce2743150f9228,0xe84dce3150274315,0xdd270c431502ec,0x315082dfce284315,0x29fd840de3150274,0x1501de274315082d,0x4315028cdfd843]
set_option maxHeartbeats 0 in
theorem stop_l_8_67 : LevelN true stop_T 8 stop_d_8_67 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 216 [0x390f903919203f93,0x4390193901903a0,0xa214fb4240241019,0x3a48c42ebdb45943,0x890b11f3a28903a4,0x3a4747db4747fb41,0xa0fbc11f3a7b07b0,0xf4022d403a360f03,0x360f049a43942d11,0x4bc040f8c49a4034,0xa8943a08949a060f,0x250f8c3a460f0433,0xe11f4394ea4bc03a,0xf0404460f04040fb,0x20603030693cb140,0x3203202020302020,0x9100910139750f2,0x152d1391b9101712,0x209017171712129,582876757361154]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_68 : List (List Nat) := decS stop_W 10 [0xc3de74312de528c7,0x34de1528c7431528,0x6d28431528cdfd74,0x15076d27fa431507,0x843150e3d25de843,0x90d84315051d26de,0x507de274315051d2,1073]
set_option maxHeartbeats 0 in
theorem stop_l_8_68 : LevelN true stop_T 8 stop_d_8_68 := levelStep_fast (nl := 649) (nx := stop_x_7) (decH stop_P_8 97 [0x1192121eb1201591,81382695382150587,0x3a02d92d9f92d92,0x39246d23903a0303,0xf323739303b0d170,0x3f9232050160fb50,0x7301717171710895,72638381377914577]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41) ++ stop_d_8_42) ++ stop_d_8_43) ++ stop_d_8_44) ++ stop_d_8_45) ++ stop_d_8_46) ++ stop_d_8_47) ++ stop_d_8_48) ++ stop_d_8_49) ++ stop_d_8_50) ++ stop_d_8_51) ++ stop_d_8_52) ++ stop_d_8_53) ++ stop_d_8_54) ++ stop_d_8_55) ++ stop_d_8_56) ++ stop_d_8_57) ++ stop_d_8_58) ++ stop_d_8_59) ++ stop_d_8_60) ++ stop_d_8_61) ++ stop_d_8_62) ++ stop_d_8_63) ++ stop_d_8_64) ++ stop_d_8_65) ++ stop_d_8_66) ++ stop_d_8_67) ++ stop_d_8_68)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41) stop_l_8_42) stop_l_8_43) stop_l_8_44) stop_l_8_45) stop_l_8_46) stop_l_8_47) stop_l_8_48) stop_l_8_49) stop_l_8_50) stop_l_8_51) stop_l_8_52) stop_l_8_53) stop_l_8_54) stop_l_8_55) stop_l_8_56) stop_l_8_57) stop_l_8_58) stop_l_8_59) stop_l_8_60) stop_l_8_61) stop_l_8_62) stop_l_8_63) stop_l_8_64) stop_l_8_65) stop_l_8_66) stop_l_8_67) stop_l_8_68)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 1072 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[236,277,280,256,73,80,19,221,12,70,10,71,27,9,258,75],[128,16,92,7,213,4,116,39,91,0,183,82,245,11,151,114],[298,154,148,85,278,117,69,104,115,124,127,125,109,132,169,123],[237,106,21,30,155,93,133,131,152,76,42,8,192,46,105,28],[84,261,49,273,72,194,63,90,24,134,147,43,26,285,20,77],[118,22,301,79,193,2,101,157,52,61,78,25,260,174,32,272],[119,150,29,31,60,950,951,957,1011,184,59,18,57,5,113,137],[51,166,58,62,81,66,89,438,33,103,41,808,300,861,862,863],[864,865,866,884,44,894,949,177,171,120,100,1313,312,313,314,340],[95,350,88,352,353,354,355,356,358,359,360,376,23,393,394,398],[399,400,401,403,407,413,414,415,418,427,428,429,439,440,441,442],[443,444,448,454,460,468,476,487,492,493,507,508,510,512,519,520],[524,525,526,530,531,532,533,534,535,536,565,566,102,620,651,655],[656,658,660,666,668,670,673,674,35,688,702,706,707,709,711,716],[718,722,723,734,37,38,746,749,765,766,767,156,793,111,809,810],[811,813,815,822,823,824,851,252,853,890,896,897,898,901,903,904],[905,912,916,921,923,924,929,930,933,961,962,94,987,988,989,990],[994,1045,1057,1075,1076,1079,1094,1095,1097,181,251,165,1108,1109,1110,1112],[1113,1120,1121,1122,1127,1132,1137,1143,1144,1148,1152,1153,1154,1158,1167,1192],[1193,1196,1197,55,1214,1215,1216,1217,1287,67,203,307,309,310,311,212],[315,316,317,319,321,322,323,324,325,14,327,15,83,332,333,334],[335,337,338,339,341,342,346,347,348,351,357,364,365,366,368,369],[370,371,372,373,378,381,382,391,392,395,396,397,402,405,406,408],[410,411,412,416,419,420,421,422,423,424,426,431,432,433,434,437],[445,446,449,451,453,455,457,459,461,463,464,465,466,467,469,470],[471,473,474,475,477,478,480,484,488,489,490,494,499,502,504,506],[509,511,514,515,516,518,521,522,523,527,528,529,537,538,539,540],[541,542,543,546,547,548,549,551,552,553,554,555,556,557,558,559],[561,564,568,569,572,573,575,577,582,583,584,585,586,587,588,589],[590,591,592,593,594,595,596,597,599,601,603,604,608,609,611,612],[613,614,615,621,622,623,624,625,626,627,135,628,629,630,631,632],[634,635,639,640,641,642,645,646,647,648,652,654,661,664,665,228],[671,139,672,675,676,677,678,679,680,681,683,689,690,691,692,693],[695,696,698,699,143,703,705,712,715,36,719,146,720,721,724,725],[726,727,728,729,730,732,735,736,737,738,739,740,742,40,747,757],[758,760,761,762,763,764,769,773,774,775,107,777,778,779,782,783],[785,787,788,790,791,792,795,796,797,798,799,800,801,802,803,804],[805,807,812,126,814,816,817,818,819,820,821,825,827,828,830,832],[833,835,836,837,838,839,841,844,847,848,849,850,852,854,855,856],[857,858,859,860,867,868,869,873,874,875,876,877,879,880,881,885],[886,889,891,892,893,895,899,900,902,908,911,913,914,915,919,920],[922,925,926,927,928,45,932,935,936,937,940,941,943,944,947,948],[172,952,953,954,955,956,958,959,960,963,964,966,967,968,969,970],[972,973,974,975,977,979,980,981,982,983,984,985,47,160,991,992],[993,48,995,996,997,998,999,1002,1003,1005,1007,1008,1009,1010,1012,50],[1016,1017,1018,1019,1020,1021,1024,1025,1026,1027,1030,1031,1032,1033,1034,1035],[1036,1037,1038,1039,1041,1042,1048,1049,1050,1051,1052,1053,1054,1055,1056,1059],[1060,1061,1062,1063,1064,1065,1066,1068,1069,1070,1071,1072,1073,1074,1080,1085],[1086,1087,1088,1089,1091,1092,1093,1098,1099,1100,1101,1102,1105,1106,1111,1115],[1116,1117,1118,1119,1124,1125,1126,1130,1131,1133,1134,1135,1140,1141,1142,1145],[1146,1147,1149,1150,1151,1156,1157,1161,1162,1163,1164,1168,1169,1170,1171,1172],[1173,1174,1175,1176,167,1179,1180,1182,1184,1187,1188,1189,1190,1191,53,1194],[1195,1198,1199,130,1200,1206,1207,1210,1211,168,1218,1220,1221,1222,1223,1227],[1228,1231,1233,1235,1239,1240,138,1241,1242,1243,1244,1245,1247,122,1263,1264],[1273,1274,1275,1276,275,1279,1280,1281,1282,1283,1284,1285,1288,1290,1291,1292],[1293,1304,1305,1306,1307,1308,1333,1334,1335,1336,1337,1338,1339,1340,1341,1342],[1343,1347,1348,1349,200,68,308,318,320,13,326,328,329,17,330,331],[336,343,344,345,349,361,362,363,367,374,375,377,379,380,383,384],[385,386,387,388,389,390,404,409,417,425,430,435,436,447,450,452],[456,458,462,472,479,481,482,483,485,486,491,495,496,497,498,500],[501,503,505,513,517,544,545,550,560,562,563,567,570,571,574,576],[578,579,580,581,598,600,602,605,606,607,610,616,617,618,619,633],[636,637,638,643,644,649,650,653,657,659,662,663,667,669,682,34],[684,685,686,687,694,697,700,701,704,708,710,713,714,717,731,733],[741,743,744,745,748,750,751,752,753,754,755,756,759,768,770,771],[772,776,780,781,784,786,789,794,806,826,829,831,834,840,842,843],[845,846,870,871,872,263,878,882,883,170,887,888,906,907,909,910],[917,918,931,934,938,939,942,945,946,965,971,976,978,74,986,1000],[1001,1004,1006,1013,1014,1015,1022,1023,1028,1029,1040,1043,1044,1046,1047,1058],[1067,1077,1078,205,1081,1082,1083,1084,1090,1096,1103,1104,1107,1114,1123,1128],[1129,1136,1138,1139,1155,1159,1160,1165,1166,186,1177,1178,1181,1183,1185,1186],[163,189,54,1201,1202,1203,1204,1205,1208,1209,1212,1213,1219,164,1224,56],[1225,1226,1229,1230,1232,1234,1236,1237,1238,1246,1248,1249,1250,1251,1252,1253],[1254,1255,1256,1257,1258,1259,1260,1261,1262,1265,1266,1267,1268,1269,1270,1271],[1272,1277,1278,1286,1289,1294,1295,1296,1297,1298,1299,1300,1301,1302,1303,1309],[1310,1311,1312,1314,1315,1316,1317,1318,1319,1320,1321,1322,1323,1324,1325,1326],[1327,1328,1329,1330,1331,1332,64,1344,1345,1346,1350,1351,1352,1353,1354,1355],[1356,1357,1358,1359,1360,1361,1362,1363,1364,1365,1366,1367,65,1368,1369,1370],[1371,1372,1373,1374,1375,1376,1377,1378]]
def stop_d_9_0 : List (List Nat) := decS stop_W 10 [0x315027436dd15027,0xb743391509c7453d,0x5029c298431509cd,0x7843150c929c8431,0x315029c84315029c,0xd74315029c798499,1125450374]
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 273 [0xdda035c0d5c0d294,0x1f58045c0d42942f,0x29411d411d3fd4d3,0x34d095fd04fd0c0,0xd04294305093090a,0x54508050806fd06f,0xac0d293fd40a484,0x4dc0d429444dda03,0xdeb040a40a11d045,0x502911d4547fd11,0xa56950a50429411d,0xd26908fd56139450,0x536924fd69c0d560,0x6926949560d69569,0x39250400a0405c0d,0x3919030400a085fd,0xfd19f90aa9190490,0x5795790b939190a9,0x91982fdb9491910,0xd44d19319a91934d,0x9b91949079b91911,0xa04050805439201,0x45e31f0503905390,0x920afd392a00a040,0x95053954d0508053,0x945758f31f572354,0x1f3cfd2bfd324954,28420416772]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 11 [0x27dd743150268d7,0x97643145d0274315,0x545d02843145d025,0x1545d02a1d8fa431,0x5027438de1502743,0x931502b9d849de31,0x27431502b9d79849,1130615120]
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 211 [0x938258272372490a,0xfd32490a19709721,0x9200e200e23ffd2e,0x781574192092fb21,0x20e10e7490a8141f,0x9bfd3893994520e5,0xa30e310e434efd35,0xacb42934347a30e7,0x4ffdaacacfdaa5ba,0x41f60960dfd60642,0x524626fb06367632,0x2626341f23232764,0x58045441f4294954,0x805080429494541f,0x5a508055a3920450,0x392a035641f05039,0x40e502a508053920,0x57250e62354522d1,0x741f58570e60e123,23156564]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 10 [0x315027450d315027,0xa7431501adc773d4,0x15081a743150f4d1,0x1a84315021ae9843,0x15021a7843150c92,0x1a84315021a69843,20414928130]
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 302 [0x90e0aec0aec80e0a,0x164d091a0e212fb1,0x3171317263141314,0x15841f892c0eb0e1,0x161561a41f941f58,0xe1574d10a4171714,0x574df0e7474e0ed0,0x41f787457874574d,0x6251480e54ec535b,0x31ec2290a454284d,0x2426ec12fb14ec54,0x43490e40e0a290a4,0x4d6594d14ec401e5,0x4d594dc4d429b4da,0x6161621293b29459,0x3b16a13b17b12913,0x425212d4d13b13b1,0xd0e28a0e2394252,0x916249a4d2324252,0xf9194a9f9e4d2624,0xf9161fb2fb12411e,0x9f9850ef9b913b9,0x4919e0ef9a9f964d,0x4d49b4df9ec84df9,0x215d05d12f4d492d,0x1616161641b4ba61,0xb14711b1d911b15b,0xf1352179f4d11b11,317901956000833]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 9 [0x21a84315021aa2d8,0x76431021a7643150,0x15021a8431021a59,0x4315021aa1d8fa43,0x278431c9d50c928,0x3150ade27431c9d5,4]
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 247 [0x2121212153d41f13,0x9919919971399121,0x99e41f1399471991,0x1616161651429991,0x1512122d1fb12129,0x9949941e31e21e12,0x499459b0e998960e,0x4994f41f99399f0e,0xd17a1d2d99c4d499,0x47ad2d7ad2d05de4,0x71e461e7a151ed2d,0x4cb429a1e91e181e,0xa4cac0ecb5b70ecb,0x5d1212fb4cb4cb4a,0x6560960d0d606421,0xd0d6d0d051f6d0d7,0x1f2ec4626fb06564,0x262626264525ec15,0x9323162292382321,0xbab93b932b903923,0xa323b91617b3a27b,0xb93b93b93b93b931,0x3538229ba6123b93,284596264248]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 10 [0x1d50264321d15027,0x2984bde315027432,0xc9262d843150262d,0x43150262d7843150,0xd7984993150262d8,0x9150a0d743150262,73912445072435]
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 208 [0x303251f53535d029,0x535d535d04e94b1e,0x35451f34351f5804,0xf5551f4e94d1ec1e,0x51f0309302034651,0x50804e94325d237,0x239695851f254508,0xf032326928925369,0x3208c1e03803951,0xd1909b51fa51f303,0x1eb1e31910203225,0x9303b919830934ad,0x58a080520201931,0x5c51f0508a023908,0x908052020e1e2103,0xc2940a489f1e4023,0xfc429455d45d00af,0xa48902e40a80470d,0x22e0a21d2912e40,0x21d85d429475d65d,288535234909]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 8 [0x2e98433919a5028,0x843150eb27433915,0x9150284339150c92,0x843391502784d933,0x915028433915024c,697395]
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 344 [0x295c295c295c29da,0xa5da30d298ba5dda,0x42eda0dad51f5cd,0xea26b5d30d152eda,0xd58b291616162e5c,0xe8be51f3963b8b50,0xb293b29082e8b072,0x3b92e4b298b3b293,0x298b6d5d4bc5d121,0x1a2e3b6a26e5d50d,0x303397022e0a1616,0xf5df51f080c0d739,0x92eda39407070408,0x9c2eda0b2eda0c0d,0x3ec0d0f2ee2ed2e3,0xf08582f902040500,0x3e08020da0239061,0xdbc4da45dbc81da1,0x62606dda0c5dda65,0x6d16d18bda21bc60,0x80605daab70dab2,0x1bc161fdabc09009,0xe023eda0daf9ba16,0x98bba8b43e2f9433,0xf5df90904a553e23,0x63eba0da361f261f,0x55df94af944d0e2d,0xb2d5d4ba5dda275d,0x36dda0da03f9b2e4,0x3f9b90b94a046d4b,0xd4a1976d66d56d2,0xe09f9a9f9086d4a7,0xa405083ef919f973,0x20da02461f08582d,0xdda5da400d400d40,0x10100d60616da436,0x496d6c18bda21416,0xfda0493e00dfa06c,0xda4a3eda05da2561]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 10 [0x1502843391502698,0x91502a2d84c0d339,0x276433915028433,0x4339102597643391,0x3950274339502797,0x6d74315023a70c43,70340643]
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 353 [0x69b218b18b12141b,0xd6b3e1661f011b70,0xe4b141b41b4da0e2,0x46d4b06d1011bc2,0x4161011b606160da,0x94c3e1bd904a6d9b,0xb2128b3923922922,0x8b761f3925232d28,0xa0405028b2392152,0x61f08588905d3e2d,0x9994994020239028,0x2e9989298b299942,0x89da8be3e56d101d,0x90298b08b9929029,0x59058b894b6d8942,0x1f8b9976394f3e99,0x24e14e04e8b09996,0x9899985d49949942,0x34e466d16d03e2e9,0x4e894c6d89444e8b,0x74e499464e995905,0xe8b84e0993a61f99,0x7c4cb4cb429a4e94,0xc476d26d0aaf2ecb,0x954b4ecbca04d6d7,0x70d54d5c4e70d452,0xd03e5e5db5d295d5,0xc6db6d2a6d96d070,0x565454070d50d6d,0xd045452904286d6,0xf23032f5d040fc57,0x4d4efc7230327b61,0x32e0a407070405fc,0xe0913e0fca2e62e2,0x64ef3e2c3e93e073,0x73740a070dfc0b4e,0xd640a8d61f74c61f,0x42d74e783e6042]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 10 [0x2a1d8fa433915028,0x3150edd274339150,0x50dc7478d3150274,0x43150c92dc84b931,0x2dc784d931502dc8,0x4315024cdc843150,288115296471]
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 229 [0xda0d0d065040d0d0,0x1c028b0d0d06e2d0,0x45050705e61f050,0x1f08585089e4e2da,0x22d29402023902f6,0xd148e6d071ffb8fb,0x9422d429f4e6fb22,0x1f15e005e09091d2,0x429430e6d0930917,0x7df6d0529485491d,0x271f0845424525e0,0x90204050fb030804,0x105e091da1012021,0xd18371f1313141a9,0x119151ab101514f6,0x6d1909571f471f19,0x931914ab939535ee,0xd198190919f9f4eb,0x90104bb907d19884,0xe0184671f0301921,0x1829012014050815,0x45e18294a98771f5,1212322985]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 9 [0x2f4d843cde15027,0x1502f4d298431c15,0xa50284b931508743,0xb931502e984b9319,0x2784d9b93150284,0x43150bb274b9315]
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 315 [0x1484842948582954,0x21820a141871f258,0x9695971f25155e28,0x926826945e236923,0x50290a48465e5426,0x42940a75e27d17d0,0xea295c485e0a037d,0x9292b47d0c295c29,0xa71f5c2b092b3923,0xa5e5c7b295e2b02b,0x963922b291616161,0xf063b2ba902bb5e0,0x96a293b0c5e2bb71,0xe67d57d79292b3b2,0x5e3b7b2292b63bd5,0xc09f6dbc1616161e,0x957d0c17dbc409b,0x9a9277d0cf5e090c,0x7d87d12b09210960,0x1d09006e09809a99,0xc409060905092099,0x9f916e090161bc0,0x94090239092b0924,0x907df9026e09409f,0xd7947de0d227df90,0x7da7d09a90979267,0x7d79c7de0d04903b,0xdf7de7d2309b920d,0x91909036e098008,0x75e0a11d25e0a46e,0x805807393033970,0x9407070403040408,0x7df5e0c050d5e0c3,0xe66e3956e0c0b7da,552566]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 10 [0x2698aa4b9315028,0xdb93150284b9315,0x102764b93150284c,0x74b9310259764b93,0xb93150284315029b,0xd2743150246d7fa4,70340836]
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 356 [0xc7d0c00d4fa400d4,0x4100d606106100c4,0x96e00d71d02b0c21,0x1f0c04090c0420c0,0xb12141b0c400d2c7,0x96091080d0212b12,0xc1d71f011b70600,0xd7d77d7914d941b4,0x6106100c411b56e,0x924a6e1b5b0411b6,0x2120939239229522,0x4209239212922b29,0x292b299942999499,0xb6e166e99e7d1020,0x9290292b07a00c2b,0x2b0c6e997b0292b9,0xba92b0452b22b91d,0xb9976394d6e2b092,0x7d499499299e71f2,0x76ef7d87d07a0993,0x9890f6e2be6e4399,0x427e7a2b17e007e9,0x499457e47e2b37e0,0xb429993f71f9967e,0x6e08d97d0204ca4c,0x5477ecb5b04aacb8,0x5758545753081f53,0x591de5ea5e285e54,0x6e2a6e96e36e06e0,0x504091d5077e07ec,0x900900900900906,0x181f73740a047040,0x746e6050640a4805,0x82294ecf1e47067e,0x431520a182815251,0x28d18d87e6212fb1,16962]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 10 [0x1d50264381d15027,0x8431c1502a0d8438,0x2a0d843150229a0d,0x15027a0d84d93150,0xb749931502a0d843,0x435c15027431502a,132409020455]
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 268 [0x3281f5fc5fc0294,0xfc5fc04294a7e97e,0xf5381f294fc58045,0x4294c7eb7e70d481,0x541892514d4e570d,0x7e2a9212121581f2,0x23269569681f251d,0x2692692396928925,0x97e87e1312692621,0xa13131409ab8b7e,74609153595229649,0x4919109e7e121fc1,0x8d18db949319f919,0x20919094ac7ea7e2,0x55d191020b92190a,0x19219010979b9198,0x8054085202009a9,0x90a0fc0202390804,0x9858b9881f3781fb,0xa19a81f7981f19a,0x85818e08ef7eebb9,0x848e38e28eeb19a9,0x978e68e58eb9a985,0x8e2087fd5a958581,0x58b8ea8e085898e8,0x48580e8ed8ec8e28,0xe73b81f7a9050640,2841084152]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := decS stop_W 11 [0xdbe984319a502db8,0xa431502db8431502,0x2db8431502db698a,0x7643102db7643150,0x15023c743102db59,0x1502743102d02643,73990746293067]
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 356 [0xbeadbf7eebeaeb5c,0x7b88eeac81fdbead,0x1eaeb295c29eb161,0xedb01ea3923929db,0xd81f6adb16161209,0x19e6a6392db23bdb,0x8e08e6a33b029edb,0xb291617b98e6a291,0x229db66a4b2eb293,0x8eebfaeb00d16161,0xbfa471da8efa6162,0x5eb400de81febfae,0xb2143a610eb4faeb,0x91d9eb4fa2eb0dbe,0xb12101b7d96f81fd,0xbebd9080d021db1d,0xd96148e38ed94911,0xb4d94b141b45bb8e,0x8e5919904d90610e,0x65947bc8e5929db5,0x94091fdb59db5947,0xe13a2029db299949,0xb0295907a0ebdb39,0x249edb595db2db8d,0x59489d8e68e59399,0x94191f99db59f8e4,0xdb59e45907a09949,0x5989e7adb79e069e,0xe78ecaaacb42999e,0x904ca0204cb45be8,0x391f81291f5138d2,0x2e4848d591f491f1,0xec9eb9ea9e138d10,0xef9e38d4294e9ed9,0xe3ae2ae31ae2940a,0x46ae5ae1ae4e944a,0x691f521d521d0295,0x21d042948ae7ae03,0x1e4791f5804521d5,0xe991f5891f2965e0,0xf4294caebaeaae9a,20285708945]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := decS stop_W 9 [0x150288452d315027,0x884315028298431c,0x9315028843150c92,0x284c84315028784d,0x288631028643150,4821781]
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 308 [0xae09eaedae012e29,0x8d09309c91f0be0f,0x4508050804294304,0xf154189515a1d131,0x5150a14512daed91,0x91f6951be10558d1,0x2be561390a5695e,0xd52c2aea9e60d369,0x9560d5692eae6921,0x6960d1268d601516,0x4f91f040521d78d,0xe010d3aeb9e39308,0x190a4d39400a089a,0x13188d0390139039,0x8aae7ae151d13c9e,0x13141a91fae091ab,0xa1417d65d0a1f13,0xbe15121d1098d101,0x92a1f1a1f191193,0xe0b9390a4be48d19,0xeb949319105ba55b,0xe8ae199a4aee9ed9,0xb4d1981909194aba,0x8d10b91927d75db9,0x30a8d19b9190106,0x3101400a04033a1f,0x180be08cae0f2d1,0xdc4d4a1f40b8d101,0x8d58d6bec8d37d85,0x7beb8da8d98d88d7,0xee8dd8d6be9be8be,0xbedbecbebbe8beab,0xef9e395a00cefbee,0x3950805408053c5a,0xd8d03905390400a]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := decS stop_W 9 [0x50c9284315028798,0xd4d931502855d431,0x4c855d4315027855,0x5091d2755d431502,0x274398d15027431,0x1c15024984a8d315,67]
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 210 [0x910400a0455a1f05,0xc6ae0ae392a01ce3,0x539095d3950805c,0x505040219e8d039,72546056407220516,0x611916151216a1f1,0x102fb1219131bc41,0x90104b11a119f919,0x9f91903f91923f91,90125113509388177,0x817a1f51f8d29401,0x9daa1f9a1f18a1f,0xce3ce2ce1f8d2948,0x946ce5cef8d42944,0x948ce7ce03ba1f52,0x94ca1f5804542d42,0x9da1f009ace9ce02,0xce042943009d0930,0x51450805080bce0b,0xd15129ceea1f1541,3437298969]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := decS stop_W 10 [0x9249843150229498,0xd93150249843150c,0x4c49843150274984,0x9863102496431502,0x279498499315024,0x2643150205d74315,70367440]
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 269 [0xd369569fa1f5695,0x613952ace6952ce6,0x229d60151690dce5,0x40542d39d6960d1,0x903ce39308040b1f,0xe149d03901390391,0xf13131418109187c,0xd1059d1010a141b1,0xb1f19119ece15142,0xeb931909d093b1f2,0x919819091988ce4c,0x919105ba5fce0b93,0xd19b91901029d10b,72392140615856233,0xe1de40de4079d101,0x9d59d49d39d19d2d,0x9d2de4de73de79d6,0xde7de6de75de99d8,0xe395a0bdeade9de8,0x53900a04080545c,0xa0545b1f0589d039,0xcde39108056ce392,0x3171499d03905390,0x6b1f186815867131,0x15b9d140a481a9d6,0x15640eefdeededde,0xa45b9d5b9d41616,0x4e942ee1ee35c9d3,18733685917]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := decS stop_W 9 [0x315027436ed15027,0x4319a50230d84dde,0x30d843150230de98,0x150230d843150c92,0x843150230d784d93,0x230d843150230d4c,1275933008]
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 264 [0x23ee6037b1f56454,0x48b1f5854ee42357,0x39b1f6096020640a,0x43072327263a9d6,0xc95c291c91458058,0x5c296161616ab1f1,0x25ee10120d9d15c1,0x621293bc9bb1f1c9,0x1616161291c96161,0xf04012e9d13b13b6,0xd1eedde230804cb1,81101696192761872,0x1616151d13ede131,0x1bcdb1f1bc314616,0x214ee10101bc41bc,0xfb1feb1f19119151,0x102fb12f9a9d1909,0xee30eefde1949319,0x9091983ee199a192,0x19f919f919f91981,0x92190104be9dd9d1,0x140504030c1f0301,0x91c910120f2d1310,0x1512921c1f1c9422,823826]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := decS stop_W 10 [0x27743150230da2d8,0x4315028ed74319a5,0x5025b743150271d7,0x98499319a5028431,0xa502ac84319a5027,0x43f0d19a50284319,4611088851384]
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 328 [90160282357330121,0xe6eeb90120291c91,0xee8ee03d3c1f8c7e,0x5db98cbee1aaee39,0xd1ab9ea47db903da,0xeacee498499a8cd9,0xad1a03dea03df9d,0xc1f5e94951ad1aea,0xd2ce949545c9584,0x1fb9deec92530d53,0xf809e949b950955c,0xc940932ad50956c1,0x92ad42eb94947c1f,0xe9495eec9b9ea09b,0xeeec92adea09ea9a,0x47570fe09c9feeea,0x4988c1f787574749,0x4909e95e11fe52e1,0x73fe2fe1fe7e9cee,0x5c2125c2128a395a,0xc8af9d5a3c239239,0x58a808a098a230d3,0x30dea30d2fe8a08a,0x63962139e0d2e0d2,0xe2aea2a1ea5cea12,0x1f2aea2aeaccbb4f,0x2a1ea6ea30dea29c,0x9239230db5d22a39,0xdccbb2aea2acc23,0x3fe2a02aea3952a3,0x941291c91ea30dea,0xad1ea5fe16ac1f1c,0x930deee1015130d0,0x1b1dc9ea6fe131c,0xeeea1bc1feac9412,0x91c91c9ea7b7fe1f,0x8fecc1f1c941291c,0x1a90dee101ad167b,0xc91eae0dea10fe09]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := decS stop_W 10 [0x31502743e8d15027,0x2988a4315027410d,0x50c92e98431502e9,0x9784d93152e97431,0x43152e977431502e,0x2e98431502b2e98,4821781]
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 436 [0x99fe623a1d550d35,0x4dc1f58550d5a1de,0x9613d72eafe62575,0x646564619e6ab5e0,0x93cfe6abfe313d65,0xa51de96351d63ad0,0xec1f865613d6a096,0x96efe6adfec913d5,0xad82e146c946ffe0,0xad7e957429ec5e14,0xf200f100f000f14,0x937297500f400f30,0x7700f600f4ad347e,0xb2132cfc1f787578,0xf26a212c34c13b23,0x60d231616a23d800,0x9000f32bfe389353,0xd5ad37b312360d16,0x9231617ad50d2c6a,0xa3392310d3296a33,0x213b210100f3cfe6,0xa10d39a36a31216a,0xd36a31617b900f6,0xd1200f3831616121,0xd3636a57d1a00fc5,0x6136aa00f8ad6a51,0x3b3a139a16139a31,0x797b799a36a13b79,0x3f931617b23db00f,0xa933ad09389fe3b9,0x4bd4d3b9119300f3,0x5ad352d38c13a791,0x616799a31a9ad36a,0xcd00fc00fb9839a1,0xf3f00fe00f52d9a8,0xf8c88c110f1a010,0xa67db952dd5db940,0xad6a9a8ce9d1ab96,0x6abad1a52d6a52da,0x16161729131cad1a,0x161291314500f616,0x8a1799ad6ad61616,0xa08a09793928a392,0x2790600f8a808a58,0x2393b2123b21290d,0xfaad8ad7925a239,0x990d7990d23d2121,0x50d6a50d3c8a90d7,0x1263962139792792]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := decS stop_W 10 [0xe9ac8431502e9798,0xf0d1502e98431502,0x27431502e91b843,0x431c1025976431c1,0x2ede743150260d7,0x43f0d1c150284315,0xfa431c15028]
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 301 [0x6a3b6a36a0d1f66a,0xbb410f310f6a36a1,0x92bb16a66a50d6a2,0x90700fbb6a392bb3,0x39239250de5d23a7,0x3a796a7ad50d22a2,0x96a50d6accbb3a79,0x6291c913141d1f1c,0xfe18901516a510f1,0x93921c950dbad10d,0xefe6a16ac92d1f1c,0xf1b1dc96a610f131,0xf131c91c96a7b710,0x10f1291c913143d1,0x1ffe0910afe167b8,0x47a1c9179cad1a90,0x19d58d17a17a1993,0x10f3593893893893,0x4213a1d316137349,0x7caa2caa7c12cbaa,0x1417aa4a10faaca2,0x4a72372494254216,0x5e24942709724093,0xf3249cce1bed7e5,0x9b10f24a3a10f291,0x57494157c10f0920,0x5151514984d1f741,0xd10f1312179b7491,0x85d1f131421a1d13,0x61c60612121b10f2,0x367636d1f609601c,8546]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := decS stop_W 10 [0x21b8431c1502a1d8,0xfde502298431c150,0x2744a31502298431,0x4315026a744a3150,0x22984364d1502298,0xec4315027ec43150,288115302103]
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 303 [0x67d1f2838e10f652,0x1419ca1d13126262,0x16910168d1f1313,0x32121c10f091a901,0x323232321f0d2725,0x20ff10f282528232,0x933d7983120f2ab0,0xad25ab5220f233d7,0x425252ead28fd69d,0xfead2dce2be5425,0xb2fad09320f2ab80,0x3272520f420feada,0x20f720f620f23272,0xa20faba0dab920f8,0x709420920925ab49,0x75ab575358540972,0xd5a092523d5a2545,0xd83d73d63d253d43,0xb239209209254a93,0xf28923820b20f58a,0x20f233d7933d0c20,0xd52699d1f252589d,0xb20ff10f56f0d571,0x25656bd1fad1f569,0x66c030ff20fe20f6,0x62362230f130f623,0x1f2dad62696256c3,0x7465656562dd1fcd,0xf6330f6c60a7574,0x876c7366c7530f43,0x8fd1f5720d5ed1f7,0x757a3d6256575]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := decS stop_W 9 [0x22984396d1502298,0x31502297843150c9,0x9698431502b22984,0xd315022984315022,0x8431502a2d2984c0,0x3102297643150229,100]
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 438 [0xf576950e1f21505,0xb3d31b3d51569002,0x9312730f69630f10,0xd692302c6921e1f6,0x89252022e1f695b3,0x20330f28320f2852,0x9269830f28925249,0x2697984a0bd24924,0x4a5930f4a232694b,0xd79b30fa30f69793,0x92f9219269c30fc3,0x2823b923b928192f,0x20f2092fad09120f,0xd2430fe20f192a9c,0x9d68d24919630fa3,0x1bd492494a5ad492,0xaa0d4a33bd22bd32,0x562620d697927924,0x43d420f79061620d,0x36949530ff20f690,0x20d5692c2691d30f,0x94906ad492e30f69,0x4bd20d69161020d6,0x6213216980d699b0,0xc3df30f79269b518,0x165b11b791b4b132,0xd953d520f79d9796,0x914730f167030f61,0x495b14b7914b1496,0xbd16169b493691bd,0x92321617bd9b6bd5,0x2321f0d3e1f23522,0x4e1f232325232d23,0x40f2320f0d23235,0xb199299212323269,0xd620f259212c32c7,0xf5e1f35321615963,0xd160d127a32c6e1,0x3893532140f36916,0x8bd8932c32c32c89,0xf340f240f3216153,0x69997a997a692440,0xa720f220f597a389,0x130f6959d20f73d7,0x7e1f39bd7a6977a7,0xa697a697a3698e1f,0x7a3540f39d78d697,0x2bd30bd89389640f,0x9740fabd895bd369,0x3940f840fcbdbbd6,191999484943]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := decS stop_W 10 [0xb0d2984310229597,0x4350279297431502,0x229843f0d1502298,0x50229a1d8fa43150,0x77431502291b8431,0x4341d15027431502,42214707239]
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 333 [0x5b42cb2cb242892c,0x2ca83d820f2ca2aa,0x69269269727230f4,0xaa693bdaa25baa5b,0x1f69ebd2dbd7c6bd,0x920f20306953279e,0xf3c40f89369093d,0xbdc40f69303692d4,0xd2a5a0d5854950f,0x2a4bda0d7ad2a25a,0xfbddbdabd8bd27bd,0x985ae1f242392a0d,0xf40fe40f24923826,0x926926922c050f21,0x6f0d60d0d2d0d26,0xdad6502060092092,0x906ce1fbe1f05627,0x50f6790606269026,0x2ebdbbd623c3d631,0x250f1ca0d1c30236,0x258de1f286926925,0x921c450f23350f25,0xe1f69cbd26820623,0x3550f693695fe1fe,0x909c5692c269650f,0x9201721720691c6,0xf21790101690092,0x9a0d9c691750f275,0x34a9a819f9196926,0xb9493197097d3d19,0x1d49a9499a19a94a,0xf5a25a94ad1d9ac,0x58850f5a08585890,0x80b50fa50f950f28,0x830f606574060485,0x578073e1dc50f7a9,169]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := decS stop_W 10 [0x92698431502bc928,0x92d150c92843150c,0xc927643150c92843,0x84310c9259764310,0xc92843150c92b0d,0x3150c92ac80c4315,288116174180]
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 300 [0x610190407e1d040,0x20d50f304904c50f,0x10490498e50f010d,0xd97d964d91d90212,0xfd91026210213210,0xd901d9011b013f50,0x5b850fd9616c1d49,0x61030d9494d976d9,0x2383201cd0cd1d90,0x9239323231f0d24c,0x10d3015901990103,0xf32060f30390390,0x50f5910d35935916,0xf1f3593591617b9,0x3010d59010d30359,0x2360f359260f3238,0xd0e4d30590409959,0xf560f3460f49d88,0x75989a50fd1d5966,0xbd301f1f59359459,0xf3760f00cd30590,0x910da60f59960f86,0xa02020ca040cbca5,0xca7ca5bb50fca9ac,0x301cdaa0caaa204,0x4a02030305937037,0x202062f1f285802,0x8043f1f04b60f08,0x19010dd60fc60f23,0x1f42949290201202,279674490703]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := decS stop_W 11 [0x31526974315025d6,0x259764d9310274d9,0x99d93150284d9310,0x5026b64315026b74,0xac80c4d931502843,0xd93150284d931502,0x4d9315021b8fa4]
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 412 [0x3e3d3ec35e3d490a,0x3070fe3df60f3e3d,0xc52cd52cd52cd5ec,0x6161631270f170fe,0xf06d15f1f4981618,0x6161649d977d1370,0xf5cdd94cd3cd161,0x61c1d4916149d937,0x87d1470f16d14141,0xd1f60f3993434159,0xcd593cd359359d98,0xf389389359470f6,0x161d1d3161670f57,0x6d1351d3770f7343,0x4aa41ca97d1870f2,0xacaaa1070faacbaa,0xaca870f7cdca4cda,0x70f970faa7caa5ba,0xaa4161aa9aaa161a,0x92e60f09395a417,0x5a8098ad5a080985,0x90d010988a0925cd,0x985098ab07cd26cd,0x1b70f0905a509ab0,0x5ab5723549510609,0xf3235ab249545758,0x5ab5ab23970f2570,0x5d70fc70f25ab5ab,0x5aba20f562d35493,0xd5362d497f1f6f1f,0xd49ece3bee7e5a0,0x2d670f362d362d3a,0x70fe70fa0d3a70f6,0x61ab56ab6065646f,0x65638f1f6096864a,0x1651d13080f13163,0x49f1f13131418109,0x611918151ab10151,0x63180f609170f64,0xf098e70fc70f61c6,0x6763646764616280,0xf151d13380f13163,0x4f1d131314098480,0x70f19c10109270f1,0x580f14109f70fd]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := decS stop_W 10 [0x2793d843150231d7,0x8431507c27843150,0x2d4d784315027ca,0x8431c3d502784315,0x150278431502729d,0x6a8430a15027430a,70340647]
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 498 [0x94f1d78757494757,0x1d916e1680f23e14,0x80fb70fd9770f749,0xd18db9f9580f7d96,0x1fbf1f199aaf1f28,0xf19091934d094acf,0x910880f09b939780,74724704724268001,0x80ff909ba019b919,0xfba80f980f3a2197,0x80fba19baebfb3a2,0xba099fdf919c80fb,0x8f93f9b9f9eba93a,0xf919f90919df1ff9,0x24bc00f6ee3aef1f,0x80f4bd80f3aba2eb,0xa090f2f80f3a23ae,0xa7df919bafb2ba23,0x98ff1f09b9093b7d,0x1909f919002f64d0,0xfb2fb290f092190f,0xa0935ef919390f09,0xf797eee0d2f94beb,0xe0dba20c09792d00,0x90f2ba590f79490f,0x92ba2ba890f790f6,0x9190f190919f9ba7,0x10a90f990f4b0b93,0x198102fb9a919319,0x4bb90911e198009,0x980f3a1019b91901,0x9b939aea1290f09,0x17bc90fb90f81d7b,0x43e1f931919a311a,0x38c38c313a09181d,0x839a39a39a31a3ea,0x2f31919a38202f3,0xf91b9091a11a81d3,0xad098402f8cd3193,0x6a1a80f0919502f3,0xb11a17bd90f099a3,0x1a799a31a3093ba4,0x2990f3a2880f4bba,0x5094a2d90fb90f3a,0x9f90f3ae90f792a8,0x3e24b1a0f3a0a0f7,0x2f92192f921924a5,0xae00f8ee3afce5be,0xa0f3a7922a8930f4,0x9232b923a3a0f792,0xa5a0f24a0f3a232b,0x197982094a092093,0x792192602f799cd2,0x4a54ab00f2a25792,0x27a0f6a0f2a4a2a8,0xaa0f9a0f8a0f2357,0x8575454a54a5ba0f,0x1909f909da0fca0f,0xd094a092b9093098,0x90f0920919702ffa,0x94a5092c90f092a,0x5a2ba24bfa0fea0f,0x5a09792f00f799ee,0xa1b0f790b0f5aba2,0xba4b0f3b0f2b0f2b,608777]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := decS stop_W 10 [0x502784315027b3d8,0xd80b43150270b431,0x50290d7431502790,0x2784cc3150278431,0xaa4315277431502b,0x5276974315027698,1073]
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 587 [0x802f3bcdacd19709,0xccd098902f199a19,0xf09a02f09109019,0xfaee15b0f19090e9,0x1981d19010979010,0x6fa6390fb80fba60,0xbaf90f3a02dba61a,0x1909ba602d3aea0f,0xa6ba619760965b0f,0x96f96c02fb02f19b,0x61a6e02fd02ff961,0xf6fa6faa30f3a02d,0xa968b0f7b0f1a6b0,0x3a63a636fa491a36,0xb9636b9ab0f9b0f6,0xd68ba6ba3aba3a36,0xa09ba09f02fba89c,0x2d63e6098636193,0x60a7574746fa26e6,0xfd3d6fab30f602d,0x2dcb0ffa737a97bb,0x4974db0f75787fa0,0xddcd091909f96197,0x98012f09b9093ec,0x1a6d96c80fd3dfcd,0xba76090dd0a0f096,0x1a6ba4b6eb0f1909,0x681d61a609609796,0x757ba6790c0ffb0f,0xe2d6f1d7875e1d74,0xc3d60dd6d90960dd,0x197d909d976096d9,0xf3a01dd3a11dd3a0,0xd3d3a10fa0fba1a0,0xee1eb0f190919719,0x9010c30f3a0110fb,0xf19a919a91491931,0x193a1dd102c0f1c0,0x199a19b9112f193,0x9198009198212f19,0x1976096a96a9190,0x91043d6a0f790616,0x19c1d49bb0f6b0f1,0x4c0f199a1913c0f3,0xad49a919ccd09198,0x191ba0610194909,0xd340d490fd80f19,0xa1930b0f2a0f2dd4,0x940d319312f49191,0x19fac7d192dd36d1,0x40d3fa340d340d49,0xddfa8c494dd3dd1a,0x1949191a19fa2dd5,0x17096c1d49fa191a,0x9119f91f9119d9a9,0xa3d5c0f7986b913b,0x3a91096fcd091868,0x9616d911b791b4b1,0x615b53d7a0f795b7,0x919141c0f1677b0f,0x40d1d97914b1f4d4,0x49d91bd4972d491a,0xd6dd161616164919,0x94412f1a1616797d,0xc1a191a6c0f19d9a,0xd972d7c0f1a8c1a8,0xac0fd91a9c0f8c0f,0xa40d590fe80f1949,0x91b0f3a0f72d40d1,0xa2c0f198b0f1a194,0x7d1972d46d1940d1,0x91a40d1a40d19d9d,0xd99dd8dd1a40d1ad,0x1a191a19d972dadd,25]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := decS stop_W 9 [0x502784392d150278,0x76431502784c0d31,0x4310275976431027,0x50278431502b0d78,0x80c4315027849931,18007206599]
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 500 [0x34c30934a9a33921,0xf9319211a14c512f,0x24a9a39a31a32312,0x11a1bc0f31930938,0x370983a2099a3392,0x931f9319211a19a,0x29a30931a3498cd3,0x3190927921cc0f38,0x591690f993a1dc0f,0xf8a0f3a31d9a39a,0xdd30931617b63d2b,0xd19a39a712f612fb,0x91b913ae7d131d56,0xfc0f3f9ec0f3191b,0xa39a38c31a35938c,0xcdd3a39a39a39a39,0xf34a3831613a31d,0x93a93831611d0f0d,0x99f80f19b92d0f30,0xf4a0f31d5919790f,0xb0f19373d3b0f9a0,0x3ddd812f19fb0f79,0x1905d319a12f912f,0xd1959f7d1931d66d,0xf4d0f33d0f69da8,0x19593592bd331d5d,0x31d38c8dd6dd3dd3,0x31d19fdd31d59edd,0xd598d0f7d0f36d0f,0xfad0f39d0f59190e,0xcb090f19d1d9abd0,0xf5a0f82dca19890f,0xf19aa83d4b0faa0,0x1915daa190c0f7ab,0xd19ca08d1982d76d,0xa19caaaca3bdaa82,0xd1edca9dd7dd4dda,0xed1982d2ed19ca82,0x9730937b12f19ca3,0x93dbaba0f3a0301,0xfd1dcd0f3493191,0x31930319830938dd,0x9239098a09392019,0xcb0f094a5a809850,0x9f9d5a2080982020,0xd5a080985a82aad7,0xcdd230980add795d,0x20219809801ededd,0x24ed00906064a21a,0x12fc12f0509259cd,0x90f901904a86d06d,0x61a0604a21a6f901,0xdfdd623a3d63ed0f,0x194a30b9232b92e,0xf09080090fd0fa9,0x12fe12f1981e0f0e,0x1914a2125ed1909f,0xf33e0f2e0f19493,0x909194a1909a194e,73372253643938177,0xa194a192022f4a19,4]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := decS stop_W 11 [0x21b78fa43150278,0x274349d150274315,0x431024c7afd43150,0x24c8431024c5976,0x315024cac80c4315,0x80d0264315026974,0x432fd15027431]
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 260 [0xf0961a6009d0dba0,0x3091940976090ca0,0xa6f9091906409709,0xcddcd01a06097961,0xed0ed681d490309e,0xa95e0f0980309b93,0x9019709490919809,0x19090da0f0970910,0x3bcdacd19493db0f,0x987e0f199a196e0f,74724780836458896,0x909a91909a981d19,0x28e0f30858495a91,0x9574010485839e0f,0x9578ae0f70749a94,0x759898e0f343993a,0x30159379db8d0343,0xaa4aacb043f2d359,0xaa014aa7ca5b9e0f,0x22f28584070601ca,0x31304222f0306061,72421398975410897,0x1d494498f1d79b74,0x30f3be0f349b747c,0xe0f4e943c0fd50fd,0xd520d64de0fce0fb,0x4235724c0f603520,4613589193229]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := decS stop_W 11 [0x502b284a6d315027,0xd31502b284392d1,0x28431502b2a2d84c,0x2b279849931502b,0x9d64315059d64315,0x76aa431027431506,0x9315028aa4310259,43593]
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 276 [0x96e50f0e30f6064,0xd0430763e1d6ccd,0x804307636700906f,0x120d291314508050,0x92df0d1f0d14c134,0x81212913ee0f1061,0x2d422f134f0d1091,0x522f0316fe0f1019,0x8a09b01029130143,0x804050403c20ce0f,0xa43d0105a795a790,0x405622f04060105,0xbb0d906010f0f02a,0xa792a790cc20de0f,0xf429492902a4bd02,0x490a42f0f1f0f722,0x4f0f3f0fc9737357,0x47475455f0f55f0f,0xed822f373dd3f0f3,0x7596f0f789347ed6,0x474dd4f0faa47f0f,0xf75b749ed8ed922f,0x90d05a9f0f7ca8f0,0xd01000d010af0f,0x5dd5a55a21f0f5a0,0xd90d60e0d06c5a0,0xa5a28ed6edb0d10b,0xd10095a06cfa6c8,0xb5a55a25a85a010b,1449]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := decS stop_W 11 [0x279d7aa431502798,0x8431502d3d743150,0x2698431503fd269,0x3f3d1502743f3d15,0x27420d315026984,0xfd1502698420d315,0x9697643102697434,4395045]
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 366 [0xf2afa2a1fa00dfa,0xdfa6cfa06fa1fabf,0xa22f2afa2afa1061,0xf2a06c96daf0f3a0,0xa02a0fa2a52a22f0,0xa29ed7ed61d3a6c2,0xd92afa52a6cfabb2,0x758b22f57354952a,0xf6f0f7256c49569,0xc22f196972756c8f,0x2f80973749195095,0x319719371d5095d2,0x91971da3e1973749,0xc973737374919fa0,0xd0971dfa9f0f7f0f,0x164719719719fa71,0x616161b11b161616,0xd4b80d4b6c0f161,0x7967c0f171781718,0x35459b15e22f1d91,0xf7235759b5c0f12,0x4f22f58275df0fcf,0xf181717171719b5,0x15b79141499c0f8c,0x9091aedb3e17032f,0xf1aed151415141d,0x41fcd091f50fd9f3,0x7171717171314131,0xd9ff0fef0fc97131,0x5132f8151aedd909,0x1210141741717171,0xfd91414917d9f1d,0xf747d95b232f1ac,0x1f74759ef0f789cf,0xd6dd3cd0cd5bd100,0x7cedbed001f7478d,0xf0f75bdf0f747474,0xcd1cd6bd15b47caf,0xedded5b479dd7dd4,78]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := decS stop_W 11 [0x7969849931502698,0x743189d026431502,0xe315027430ee1502,0x849931502d9d841e,0x2ee27431502d9d79,0x7431502c6d743150,0x2d150284315025fd,4452569]
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 349 [0xa798ab0d279080d0,0x979097909b2b0d8,0x80105b0d51797060,0x80d080d0795a05a,0x795a7901b0101b01,0x91101fadd5cd795a,0x607909b05a0153d7,0xedbedb0d10b0d179,0x910b0d105b0d99bd,0xd0d97d96332fd91d,0xdbb79bb61d279080,0x1d91bd92ad99b261,0x1301f201fd9491d9,73779264357992153,0xba6d80d080d0792a,0x97bd9b2a792a7909,0xdced61dd99b02a0d,0x32f4e949409bd9ee,0x3572494501f401f4,0x94532f58045b3d42,0x93700930632f3044,0x5a04508050804370,0x5a55a03c20401f8a,0x732f03060105a080,0xfbb2a060102a0305,0x102a08050cc20501,0x3434c34c31391534,0xc425421c914c3537,0x942c94c3832f4c34,0x309324c239239233,0x601f24ce93c9ee0f,0xf7374157701f09c9,0x39138a32f4c7c932,0x4ce94cbc0f6397c1,0x21b1dc92801f1317,0x1c9601f3984c1c94,457]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := decS stop_W 10 [0xfd274392d15021b8,0x9c0d315028431501,0x2ac8431502b6d749,0x315021b84c0d3150,0x2743150239d74c0d,0x3ee1502743150cdd,0xaed431502743]
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 249 [0x94c1c9419c291c91,0xf091a90107101d1c,0x5383121534121701,0x210d8cd3734310d3,82068175441705249,0x252828a3c207990d,0x5352821020928a3c,0x545c9582cce9b32f,0x9fe0fcc0f32532d3,0x1fc92532d5cce93c,0x32f1c942291c9190,0x291c91725132d12c,0x1f10109101d78021,0x475a01fc94c91790,0x729787574d32f737,0x7dc0f62123912134,0x3e15341a01f727e9,0x7341a9353831a98d,0x5a91c989a3c93a93,0x8583ce90c9308583,0x40f101574010485,0x347e97e93e32f7a9,11097984]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := decS stop_W 13 [0x7b6431502a2dac8,0xea27431505a64315,0x8649931502843150,0x1502197643150279,0x9150264350219643,0x20964315020974a,0x25a7643107b6415,25649]
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 483 [0x291c91304f32f08,0xf3f3d2901089051,0x3d4e94ec0f060f14,0x41d30a4c01fb01ff,0xe93734fc0f160f35,0x4754541d541dd01f,0x6e104de3e1534147,0xbdd3835383e939eb,0xe01f04d92d37392d,0xa8a020201616f01f,0x9039099010990107,0x8a3c58a2b01f8a03,80797464072849724,0xf90db0d01063d212,0xc03c8a0895a8ae01,0x89598903c8a3c8a3,0xf8a098a88a07b58a,0x8a88a010b0d10111,0x91591599901258a2,0x5989590ccbb211f5,0x42fbb59bb591061d,0x89b6d7abb023a00,0x5bb2c01fbb039039,0xa03a8bd89ccbbcc2,0x892abbf01f3a61d3,0xbb595bb89590cc59,0x89e9142f5352311f,0x589356b12d8242f5,0x912d3736b0d0f323,0x58958958958912de,0xf589e9342f356b72,0x6be9536b7542f442,0xb1d0f260f36b56b5,0xdc6b76b12de93736,0xdca9804edce921e3,0xe9373dca9240f383,0xba9dc78b1de9b1d,0x3bdd090b5095642f,0x2fac59e9842f742f,0xe30b01d3ac509594,0xe090bac14e411f31,0xf3ac30b49e590bd6,0x2d0f093360f59340,0xac01de901d3730b3,0xb311f59ac111f09,0x2fb42fa42f0b70b7,0x2fac01de9d42f3c4,0xf41e30b01df42fe4,0xf3ac30bac24e411,0xb70b01de93730b44,0x460f540f3f3de940,0x11f511ff3d343d0f,0xf99399e94e94e946,0x9252f9989152f052,0x499499340de49945,0x91dec8d499499499,0x4d0f560f17a141de,0xe94e947a41d7a41d,660]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := decS stop_W 15 [0x4310ea27643105a6,0x931027643102ba76,0x1027643102797649,0x1976432c0260c643,0x2764302196643102,0x43102a1d7fa64310,0xa91026643a910276,0x209664310209764,1601]
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 594 [0x41d452f99352f399,0x4752f7652f552f99,0xf660f640f341dc8d,0x1f711f41d37345d0,0x1d01fe9474e94781,0xee6e104d34e19934,0x99bd38933de7be59,0x1f04d373734ddd35,0x92d3161316a11f91,0x52f389852f343993,0xb11f44e134173599,0x3734de9be69ef6e1,0x1316d11fc11fb11f,0x90407a07a03aa316,0x11f89dd8d0990409,0xd6cd089711f7a8a5,0x3073d7a37ae11fed,0x11f8a911fbed6ed0,0x21f0f11f895989c,0x707040221f121f8a,0x3cfed7a8aa52f040,0x321f593594599959,0x2f59bb5945975989,0x8d089c6d7a07a0b5,0x811f7abb611f99de,0x1fced7ed059abd89,0x421f8959d11fbba1,0xd6089474cc521f59,0x74747893621f74fd,0x8951e3a2d721f759,0x95deabe79e17ea2d,0x3a2d6d0f3760f89e,0xce9a2d7a2de98937,0xa6b997a997a6be97,0x597a3c52f7b39bd7,0x9597bfed7ad52f7b,0x6b54e897a36b8978,0xebbe6b7a6b7a6b89,0x60f740f89389e96d,0x11f893736b7d0f38,0xb76be9896b7421ff,0xf52fe52f6b12de96,0x62f262f162f3062f,0x6b8976b562f462f3,0xecbe89e27e6b61e3,0x36b8d0f3960fe97d,0x47412de96b76b37,0x37821f0ed60bbd6,0xf47474921f789747,0x89c21fb21f737a21,0x4707459cbd607474,0xe59409904071e307,0xe98dedbe0590dc37,0xf662f59359840f30,0x309d0f593862f762,0x21f5989962f5937,0x5940759e9059014d,0x4de959e9dc0759e9,0x84edc81e3dce9ca2,0xebedc59a62fdc14d,0x359940f314de99de,0x73dcd62fc62fb62f,0xc7dc5914de62f593,0xb1d24de9dc759e9d,0x2f0b072f99f62f0b,0xac372f272f3ddd17,0x3fed672f572f472f,0x94e0b91e30b5970b,0xb99e5957e47e0bac,0xa40f3ace9adefbe0,0xbbd0fad0f3a60f59,0x59221f121fac3730,0xb70be90b70b521f,0x772f0b01d24de959,0xfaca72f3972f872f,0x4de90b70bc72fb72,0xbaca4e0ba1e30b2,0xbb40f3ace9bde0ce,526188104333104]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := decS stop_W 12 [0x9931025976431026,0x259743102795974,0x7fa431025970c431,0xc4d2743102a1d59,0x27436fd150274315,0x1502b0d84bed3150,0x431502b0d7984993,288115592487]
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 257 [0x98934d1d35989e94,0xcb042020893ce94e,0x1f1ed7cd020cb040,0x8ed0aa083d2aa2d2,0x7070405b0ca7cded,0xaca4cacbca89cc40,0x4ca7ca7ce21fcaa,0xcadbd7c07cd6d202,0x7c4707ccaeed9ed0,0x47caa7f21f2ed60,0xd60ebd604031f7ca,0x31f75b0aa7131f3e,0x1f7aa7331f474742,0xca0204745b531f43,0xf37373735374ca06,0x731f631fd72f7cd0,0x57dd0f603e72f534,0xd40f3034f72f7804,0x5780737082f60930,0xa58a089631f05a04,0x8a93d01090d0708,0xbb831f0103050703,0xbd03a089731f02a0,0x850fb0505405402f,0x8210f5a394878783,0x11f011f39101f5a0,135078398]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := decS stop_W 10 [0x21b8fa499315028,0x4ee4315027499315,0x50f9274315025ee7,0xd28ddd4315027431,0x5035d270c4315035,0x80c4315026ee8431,842769700098]
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 223 [0x90090090279e0d20,0x1c0804050800900,0xa31f8a931f05a04,0xd209c50408503c2,0x9c0090090090279e,0x82f6096056508040,0x37470a579c057351,0x82f87860658282f7,0xd52aafd54482f543,0xdcde51cea9e1e5b2,0x4ab2d682f3582fb2,0x982f7882f4782fa9,0x10f4fe2ab2d4a82f,0xf2a0f0fa94a410f3,0xda94a301f201fbf0,0x1fe21f321f211fb2,0x7401cc4e06a94a83,0x91c73b82f7a91c65,0x654054065063060a,0xc82f08020d76c970,0xf6020d63020d84ed,0x621fc96c90507ed0,0x62070620d060f21f,0x79c0702fd0fd82f0,0]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := decS stop_W 13 [0x61d70c43150261d8,0x4315082d27431502,0xd31502743119d026,0x28c747ee315264c8,0x26431528c643150,0x4d8d3150274ced31,0x1d28fa4315028ee8,0x150b1d27fa43150b,67]
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 300 [0x7070200e0f280260,0x2f230324ed040540,0x20409c59c72c97e8,0x60f09c2c92050520,0xc972720701e0f09b,0x7140709c031f721f,0x2f18f82f9b713131,0xf9b1485ed192f09,0x43e0f2e0f080f1c6,0x49b41b31f1b31f9b,0x4e944e0f3d60f893,0x901c510f5fe2489,0x4305ed09309292f0,0x844941c430723272,0x94493843a93392f3,0x92f518713131714a,0x10f6fe1c2d14a984,0xfe40fd10f18c2d6,0x84a91c2d184a98f4,0x92f8692f592fc2d4,0xc2d801f84a9892f7,0x43a9050f38484a98,0x710f7fe24e94e938,0x6406485843584358,0x504067063060670,0x50508076c9706504,0x6307403040408080,0xddcd180f60150f60,0x21fc96c906c907ec,78328]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_37 : List (List Nat) := decS stop_W 11 [0x72d8fa4315029ee8,0x150272d7fa431502,0xf8d64315099d643,0x2743150e3d274315,0xa431502743a9d150,0x4d0264315051d27f,0x4315d150274319]
set_option maxHeartbeats 0 in
theorem stop_l_9_37 : LevelN true stop_T 9 stop_d_9_37 := levelStep_fast (nl := 1072) (nx := stop_x_8) (decH stop_P_9 262 [0x7992f060706e1d06,0x5070707250f06080,0x451c5457c9a92f53,0xe0f280f051c2c925,0x231f921f7251c075,0x98587c970a0751c5,0x1fa21f7a9857474a,0xfe10f829a9475833,0x65646484294a9350,0x76c976a98e4e6564,0x636746a98b92f568,0xc9676a9450f686c9,0x968431fb21f6a986,0x80708582c9251961,0x858531fc21f78585,0x73e1d7a91c640485,0xd71313171474a91c,0xf1d1d981c92f510f,0x50f10fd14d97d92f,0xd4bcdacd380f1d95,0x9411fd1d911fd11f,0xc31f34d90fd931fd,0x4e946e0f359650f3,0xfe2459c31fa31f59,0xf03e92f59c810f8,0x9c542357247e0f48,4834693]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36) ++ stop_d_9_37)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36) stop_l_9_37)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 392 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[73,7,9,71,80,39,221,256,0,16,4,1,12,36,148,32],[11,18,29,40,31,33,34,8,147,30,21,57,192,42,13,3],[20,497,501,556,58,43,6,84,667,194,59,60,61,49,309,310],[2,311,312,313,314,315,319,320,321,322,325,326,330,331,332,333],[334,335,336,337,338,339,340,341,342,343,344,345,23,350,351,352],[353,354,355,356,357,358,360,361,362,363,364,365,366,367,368,369],[370,371,372,375,376,379,380,381,382,383,386,387,388,389,390,391],[392,394,395,396,397,398,399,401,24,406,407,408,409,410,414,415],[416,417,418,419,420,25,426,427,428,429,430,431,432,433,434,435],[436,437,438,5,442,443,444,445,446,447,448,449,450,455,456,457],[458,459,460,461,462,26,463,467,468,469,470,471,475,476,477,478],[479,480,481,482,483,484,485,486,487,490,491,492,493,503,504,505],[506,507,508,509,510,511,512,513,514,515,516,517,518,521,522,523],[524,525,526,527,528,529,532,533,534,535,538,539,540,541,558,559],[560,561,562,563,564,565,566,567,568,569,570,571,572,575,576,577],[578,579,583,584,585,586,587,28,590,591,592,593,602,603,604,605],[44,609,610,614,615,617,619,620,625,629,630,641,642,643,647,648],[653,654,655,656,657,658,45,662,663,665,666,695,307,308,316,317],[318,323,324,17,327,328,329,346,347,348,349,359,373,374,377,378],[384,385,393,400,402,403,404,405,411,412,413,421,422,423,424,425],[439,440,441,451,452,453,454,464,465,466,472,473,474,488,489,494],[495,496,498,499,500,502,519,520,530,531,536,537,542,543,544,545],[546,547,548,549,550,551,552,553,554,555,557,573,574,580,581,582],[588,589,594,595,596,597,598,599,600,601,606,607,608,611,612,613],[616,618,621,622,623,624,626,627,628,631,632,633,634,635,636,637],[638,639,640,644,645,646,649,650,651,652,659,660,661,664,668,669],[670,671,672,673,674,675,676,677,678,679,680,681,682,683,684,685],[686,687,688,689,690,691,692,693,694,696,697,698]]
def stop_d_10_0 : List (List Nat) := decS stop_W 13 [0x545d0274315029c7,0x1a7431502b9d7431,0x431c9d5027431502,0x91502743150262d7,0xf4d7431502dc7433,0x74b9315027431502,0x1502db7431502a0d,288115296067]
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 392) (nx := stop_x_9) (decH stop_P_10 439 [0x2014dd0093dd380,0x30ab9b8b27b36b5b,0x925232820cbbb7b0,0x37dd206dd215dd20,0x5a7eb3db70737374,0xd320cfb05a4045a4,0xd03232019dd0098d,0xdd838583802c1cad,0x8280ddd81cdd809b,0x7c24896c235c4c3c,0xcbcac389439c208c,0x89404894890ecdcc,0x10d746a35300dfc0,0x353535350197020d,0x194046a46a03505,0x90edfddedd32019,0x40d730d3011ed029,0xd70d30d05060d50d,0x3a0d90d80985b080,0xd0d22ed829c0db0d,0x21d11d001df0de0d,0xd41d31d358309329,0x1d81d29071d61d51,0xa1d04ed803ed8189,0xc016ed085ed32b1d,0xe1dd1d293c1d0093,0xed3202903002df1d,0x2d39314c01098ed7,0x1c1d8039030122d1,0x9949952d42d332d8,0x82d029ed872d62d1,0x5831a2d3994392d,0x499410d2d3c2db2d,0x1e2d09940aed809,0xeeddedced320bed8,0xf2d30190d0802909,0x3033d23d113d03d,0x5fed12801f2d43d1,0x86b01fd1090fd131,88175980263494401,0x93d013943983d73d,73064991690668605,0xfd4fd0493fd2fd32,0xd35c016fd029095,0xde3dd3dc3d3032da,0x4d03024d14d04df3,364339119059]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := decS stop_W 14 [0x50249755d4315027,0x2743150230d7431,0x7431502e974319a5,0x31502297431c1502,0x31502743150c9274,0x24c7431502774d9,0x27431502b274315,0x431502697aa4315]
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 392) (nx := stop_x_9) (decH stop_P_10 688 [0x74d64dd94d961960,0x196194608094d84d,0x80804d94d9080196,0x19fd0098fd7fd320,0x4dd4dc4db4da4d30,0xa4d15d03005df4de,0xbfd5afd02035d25d,0x801dfd009cfd0490,0x94a955d45d308080,0x43095d85d75d65da,0x4a94a90b5da5d3a9,0x42d3c5db0d382320,0x95d5d24945d1953d,0xe20ffd21efd20924,0x6d19f5de5dc5d00,0x910e53585026d16d,0x36c73030e5120e50,0x5d1963d52d37ac0d,0x56d46d36d77a4955,0xa49571986d76d66d,0xdc6db6d19a6d96d7,0x3d412d82047b92d6,0x237292092b4dd3d0,0xdb9e6d7b97b97b95,0x40e2122922947f6,0x37d27d17d07d50e2,0x560e340904848404,0x8a480e70e142e954,0xe9a4b0ea0e04190e,0x2d40d4e94248b0c0,0x36d2e9c4de3d13d2,0xd67d57d247d09209,0xda7d97d87de92977,0xf7de7d29d7dc7db7,0x9b1018128d18d08d,0xd0d3950d10df97c2,0x65dd4d64df3d1d1d,0xe0e109d0e131538d,0x8d147d23946d2f90,0x9139f968d3958d24,0xd39a8d98d88d78df,0xd0a6976921c8db8,0xe20223d62d1e1de,0xde4d74d04d01e28f,0x76970ad8d2156d75,0x69e8d76952376971,0x9209210a09d17f8d,0x29d19d0a21e11e22,0x1e20249d39d138d2,0x71e61e851e041e3,0x1e795991e581e591,0x1e0d1e28ac1eb1ea,0xc2ab12eaa02ef1ee,0x1df0d7960d20d598,0x4d84d14d33d72d1f,0x76d66dd5d25985df,0x69d259d12157d279,0xd597999d5989d79d,0x9dd9dc9db9d591a9,0x11ad0ad791f9d79e,0x2e232520283ad2ad,0x39c97c92032e1092,0x5d94d24d102d01d,0x7c917c973921295d,0xad6ad3975adc94ad,0x2e049042e58ad017,0xa86d2ba0162e0095,0xadba059d48d67d2c,0xadca0badaadbaca9,0xad11d0670270dadc,0x2e2872e273d82d0e,0xd1967676762069d8,0xbd1bdead5230bdfa,0x21206092e2092062,0x360868b2e08ada2e,0x6d2ec2e096365656,0xeaa6f2ee2e161a9a,0x21d061909c202103,0x21a619683d92d01a,0x89d79dd8d58d77d,0xbd19619619619602,0x6066bd5bd1a4bd3]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := decS stop_W 14 [0xd15027431502d9d7,0xd74c0d3150274392,0x64315027431502a2,0x7431025966431026,0x9315027431502b0d,0x1502743150279749,0x27431502ac70c43,0xfa431502743f0d15]
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 392) (nx := stop_x_9) (decH stop_P_10 642 [0x923e049013e520,0xda7da77bd020133e,0x309bd8bd7bd07da7,0x7434343438504347,0xad99d768d243e529,0x3e51529495497199,0x73bbd19abd63e505,0x8531a2d32a31d3ac,0xd7187d72a7a5d193,0x497197aad2573ea9,0x3e509512acbd1495,0xebd1913dbd192a8,0xb3ea3e52101893e5,0x941d3bc730c3e109,0x197d7397b5d19313,0x9394954957197bad,0x1d04950cc701fbd1,0xe5030393db2d0095,0xd70949549e3e58d3,0x5f3e7670b9d78da7,0x495495495495492,0x529509061cd0cd09,0xe24e51506014e04e,0x961ddcdb0344e34,0x54e15d34da3dc2d0,0xdb7de6d0974e64e5,0xdfad04adc9de8d88,0xcd2cd0994e584e3b,0x4eb4e5a4e0904cd3,0xe5e4ed4e6cd5cd0c,0xdeceb07cd4905ef4,0xf6deab3dd2d0ea71,0x5add9df8d98dc7d,0xcd9cd8cdea4bd0bd,0x7cd15e52ccdbcd0a,0x7dcd70135e00925e,0xddcd050e9da8dd7d,0xd43a1c4bb0fcdec,0x4d840484043d4397,0x92996de5d3a25d44,0x98a42445ef9d09d3,0x298bd5bd1bdcad23,0xa5393454339cbd3a,0x129ecd8cd2cd0cd3,0x39fa401dd0dd3929,0x565e12101810455e,0x2c4cb075e1291431,0x454d12981d80d40b,0xe7d29a6df5d0b35d,0x1299bd6bd2bddad1,0x91fcd9cd3cd1cd0b,0x2991d4040404012,0xd296196840840404,0x5e0606ad0ad19db8,0x6292a5e9a42495e8,0x34543acd4cd19619,0xe1fa41b5e0602956,0x5e5e5e02009d5ec5,0xd1b0106e0290490f,0x1ad29dc8d29b6d06,0xddbd1b091b2907ad,0x6d16d2b0090290fb,0xe16e120f7d07d39c,0x392babd39036e26,0xe0392b1490346e05,0x19fcfb0101010956,0x8601e2d04aa1d06,0x8d17d4a6196866e,0x86e76e0602ad39d1,0x6196196296eaa626,0x36563bcd5cd19619,0xa64a06014a0dd156,72340217627336863]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_3 : List (List Nat) := decS stop_W 2 [0x5021b7431502a1d7,1073]
set_option maxHeartbeats 0 in
theorem stop_l_10_3 : LevelN true stop_T 10 stop_d_10_3 := levelStep_fast (nl := 392) (nx := stop_x_9) (decH stop_P_10 87 [0xe6e121d6e01c6e81,0xc02dd109f6e1315,0x960139b1d061900d,0x96060118d27d3961,0x639ccd6cd613961,0xe049017e507e0201,0xd6d26d3b2dd00927,0x3ad49d128d37d4b,0xd101ebd3b4bbbd3b,16861981]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := (((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2) ++ stop_d_10_3)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2) stop_l_10_3)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 43 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[36,1,307,308,309,310,311,312,313,314,315,316,317,318,319,320],[321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336],[337,338,339,340,341,342,343,344,345,346,347,348,349]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [70340646]
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 43) (nx := stop_x_10) (decH stop_P_11 51 [0x9291909817605432,0xa999089796959493,0xa1a0af9e9d9c9b91,0x8a7a6a0105a4a3a2,0xbfaeadaca1baaa9a,62042544]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18422687639544202051
def wit : Circuit := ⟨[⟨.or, [0,3]⟩, ⟨.and, [0,5]⟩, ⟨.or, [7,3]⟩, ⟨.or, [2,5]⟩, ⟨.or, [1,9]⟩, ⟨.and, [8,4]⟩, ⟨.or, [6,4]⟩, ⟨.not, [12]⟩, ⟨.or, [7,13]⟩, ⟨.and, [14,1]⟩, ⟨.or, [15,11]⟩, ⟨.and, [16,9]⟩, ⟨.not, [10]⟩, ⟨.or, [17,18]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 2) (p2 := 6) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127917__k14

theorem PEqualNP.Outside.V_meta_127917__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422687639544202051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422687639544202051 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127917__k14.upper, PEqualNP.Outside.V_meta_127917__k14.lower⟩
