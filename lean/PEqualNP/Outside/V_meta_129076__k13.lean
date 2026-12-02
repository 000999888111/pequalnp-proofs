import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_129076__k13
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
def w1 : Nat := 12297829382473034410
def w2 : Nat := 14757395258967641292
def w3 : Nat := 18446462603027742720
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18374966859414961920
def w6 : Nat := 18446744073692839680
def w7 : Nat := 18085043209519168250
def w8 : Nat := 18446462598732840960
def w9 : Nat := 14468034567615334600
def w10 : Nat := 3617008641903833650
def w11 : Nat := 18085043209502784000
def w12 : Nat := 18446744073456906480
def w13 : Nat := 18446727516357980400
def w14 : Nat := 70369817935872250
def w15 : Nat := 18446650250148948650
def w16 : Nat := 18085043205308416000
def w17 : Nat := 4294901760
def w18 : Nat := 18084767257870336000
def w19 : Nat := 18442521884633399280
def w20 : Nat := 47851476196393130
def w21 : Nat := 18446744072277895850
def w22 : Nat := 2459565876494606882
def w23 : Nat := 14757170082422194176
def w24 : Nat := 18446650248717314730
def w25 : Nat := 275951648832250
def w26 : Nat := 275955859520250
def w27 : Nat := 4210752250
def w28 : Nat := 18446742978476179200
def w29 : Nat := 18229723555195321596
def w30 : Nat := 18446462599591821312
def w31 : Nat := 17216961135462248174
def w32 : Nat := 281470681743360
def w33 : Nat := 13889313184910721216
def w34 : Nat := 225176545447116
def w35 : Nat := 18446462602775101440
def w36 : Nat := 6148820867675914240
def w37 : Nat := 281474959998720
def w38 : Nat := 18084954904991541930
def w39 : Nat := 14699973487531969536
def w40 : Nat := 14757395255531667456
def w41 : Nat := 17361376567555522560
def w42 : Nat := 9838263505978427528
def w43 : Nat := 5787213827046133840
def w44 : Nat := 12249977906276641280
def w45 : Nat := 18446727516610621680
def w46 : Nat := 280379743338240
def w47 : Nat := 4042322160
def w48 : Nat := 281470681805040
def w49 : Nat := 723401728380766730
def w50 : Nat := 3472328296227680304
def w51 : Nat := 12153149036796881064
def w52 : Nat := 18442240478376099840
def w53 : Nat := 18374686483949813760
def w54 : Nat := 3689292520605548544
def w55 : Nat := 18446463672491049210
def w56 : Nat := 18084767257870400250
def w57 : Nat := 14757395258765525184
def w58 : Nat := 3689348814691381296
def w59 : Nat := 3435973836
def w60 : Nat := 17294086455919964160
def w61 : Nat := 18432388630850633676
def w62 : Nat := 4278255360
def w63 : Nat := 3978709505167851520
def w64 : Nat := 18446744069430968570
def w65 : Nat := 18446744073709486080
def w66 : Nat := 14757170082422246604
def w67 : Nat := 264913582878960
def w68 : Nat := 1085102592318504960
def w69 : Nat := 6148914689804861440
def w70 : Nat := 868082074056920076
def w71 : Nat := 12295014589755599520
def w72 : Nat := 3688504376926679856
def w73 : Nat := 18398611856975790080
def w74 : Nat := 14766965554206919918
def w75 : Nat := 1080880403494997760
def w76 : Nat := 70932776479359228
def w77 : Nat := 281406257299440
def w78 : Nat := 18229445395933298688
def w79 : Nat := 278159262022908
def w80 : Nat := 1085086035472220160
def w81 : Nat := 18446687779573189836
def w82 : Nat := 3978648796731473920
def w83 : Nat := 18014673391583296000
def w84 : Nat := 264917625139440
def w85 : Nat := 1085097073453959690
def w86 : Nat := 3689345503271596080
def w87 : Nat := 18085043208171727530
def w88 : Nat := 11574427654092267680
def w89 : Nat := 17940362863843014904
def w90 : Nat := 18446463333172183210
def w91 : Nat := 12288259087233755784
def w92 : Nat := 4919131752989213764
def w93 : Nat := 18446650249896304800
def w94 : Nat := 18446468117765816320
def w95 : Nat := 18085043205308480250
def w96 : Nat := 361976815754936320
def w97 : Nat := 18445336677334449920
def w98 : Nat := 361695349368094720
def w99 : Nat := 18446738554592361210
def w100 : Nat := 3689330050029789730
def w101 : Nat := 6148909172119326800
def w102 : Nat := 16927600444109941482
def w103 : Nat := 18446744072850558156
def w104 : Nat := 18432107379212156928
def w105 : Nat := 281251638476748
def w106 : Nat := 1081144286285725440
def w107 : Nat := 3526372316402430192
def w108 : Nat := 18084767253676032250
def w109 : Nat := 18014674465325120000
def w110 : Nat := 18446744073608952320
def w111 : Nat := 16384250
def w112 : Nat := 18374967954631622400
def w113 : Nat := 18084767253659648000
def w114 : Nat := 18085043209513925290
def w115 : Nat := 18446518892869189632
def w116 : Nat := 18446462603027795148
def w117 : Nat := 14757320200119158920
def w118 : Nat := 1085102592486935050
def w119 : Nat := 14757382013288497344
def w120 : Nat := 18446744070223048752
def w121 : Nat := 6148914691152302160
def w122 : Nat := 3689348813882916864
def w123 : Nat := 17361641477096079360
def w124 : Nat := 16204198715729174752
def w125 : Nat := 18182435037542415444
def w126 : Nat := 11577242446809702570
def w127 : Nat := 48038393173158570
def w128 : Nat := 18158790778715962368
def w129 : Nat := 12297266423929547432
def w130 : Nat := 14754017507706719424
def w131 : Nat := 66992066674950382
def w132 : Nat := 17216698429492559872
def w133 : Nat := 71776119077928960
def w134 : Nat := 3674993371882992384
def w135 : Nat := 17723336826295808240
def w136 : Nat := 18226345803934399728
def w137 : Nat := 18229710309516177648
def w138 : Nat := 4539697694678990592
def w139 : Nat := 14757320199917043840
def w140 : Nat := 18446737480834152960
def w141 : Nat := 361695345173790720
def w142 : Nat := 275955843136000
def w143 : Nat := 18084768327417856250
def w144 : Nat := 17361658038488989680
def w145 : Nat := 18446518895732466210
def w146 : Nat := 18446518896911462448
def w147 : Nat := 275955017382650
def w148 : Nat := 18446650249003641514
def w149 : Nat := 18446462598817054720
def w150 : Nat := 18446462599541293056
def w151 : Nat := 18446727512315719920
def w152 : Nat := 18446650250064734890
def w153 : Nat := 281474976710400
def w154 : Nat := 12297829382478604970
def w155 : Nat := 18084822448200102450
def w156 : Nat := 18432388630837264128
def w157 : Nat := 3689292524041469952
def w158 : Nat := 18085043206150566450
def w159 : Nat := 18446550904607887440
def w160 : Nat := 18446650245854003200
def w161 : Nat := 4294945450
def w162 : Nat := 17361654726817545468
def w163 : Nat := 14974415773995368448
def w164 : Nat := 18446687775278235648
def w165 : Nat := 4294954188
def w166 : Nat := 12297904441321516782
def w167 : Nat := 18446744069414636748
def w168 : Nat := 3689345503322124336
def w169 : Nat := 18446727512315658240
def w170 : Nat := 4294963440
def w171 : Nat := 12297917687000660730
def w172 : Nat := 18446744069414646000
def w173 : Nat := 18446479155831767040
def w174 : Nat := 18446744073709551360
def w175 : Nat := 16711680
def w176 : Nat := 18446462603011031040
def w177 : Nat := 281470681808640
def w178 : Nat := 14757451553103989964
def w179 : Nat := 18446462601596108800
def w180 : Nat := 18398892597507587840
def w181 : Nat := 18379189048490131200
def w182 : Nat := 15914838024376868060
def w183 : Nat := 14916149568230969088
def w184 : Nat := 11719107999768421026
def w185 : Nat := 3038287259199220266
def w186 : Nat := 17870556004450629632
def w187 : Nat := 69806859392385272
def w188 : Nat := 8606510212828919664
def w189 : Nat := 17169109659265855044
def w190 : Nat := 6123863036051346684
def w191 : Nat := 12250540864820128258
def w192 : Nat := 9838826464521914506
def w193 : Nat := 9982380893111093896
def w194 : Nat := 12288221703838402696
def w195 : Nat := 9847833655188818056
def w196 : Nat := 18413248040372076424
def w197 : Nat := 1012762419733073422
def w198 : Nat := 17149969068787297792
def w199 : Nat := 262705969688302
def w200 : Nat := 144680345676153346
def w201 : Nat := 9570295239278626
def w202 : Nat := 18394107449893519172
def w203 : Nat := 2814792717434890
def w204 : Nat := 17207390840222969548
def w205 : Nat := 18082228416801733360
def w206 : Nat := 17364456273855836410
def w207 : Nat := 17721934948970067440
def w208 : Nat := 71776849222369450
def w209 : Nat := 18374967589559402410
def w210 : Nat := 15987159432502824140
def w211 : Nat := 9838338564826909900
def w212 : Nat := 18398892232440938240
def w213 : Nat := 12250071364765024000
def w214 : Nat := 18445899635894321148
def w215 : Nat := 18378344610675883788
def w216 : Nat := 17197820544983690922
def w217 : Nat := 2497847057451721386
def w218 : Nat := 1084258154755919628
def w219 : Nat := 17365019232399323388
def w220 : Nat := 9847833801217706154
def w221 : Nat := 17577817561837401072
def w222 : Nat := 71776995251257548
def w223 : Nat := 18374967735588290508
def w224 : Nat := 14973571339666640844
def w225 : Nat := 18432332555757604044
def w226 : Nat := 17361657973812822000
def w227 : Nat := 12249978636421081770
def w228 : Nat := 14771750482783227084
def w229 : Nat := 18422818335611355050
def w230 : Nat := 6124988953138320640
def w231 : Nat := 12297641735351828480
def w232 : Nat := 187647121205930
def w233 : Nat := 57421771435671756
def w234 : Nat := 18446742978492890880
def w235 : Nat := 280375465148160
def w236 : Nat := 13835269164735971328
def w237 : Nat := 922126094231669964
def w238 : Nat := 17293822573129236480
def w239 : Nat := 3978930267329016370
def w240 : Nat := 14757170937992839368
def w241 : Nat := 18446738554575976960
def w242 : Nat := 18390448219357249280
def w243 : Nat := 14468095276978063560
def w244 : Nat := 360293472026033920
def w245 : Nat := 220765529766650
def w246 : Nat := 14468089754576550650
def w247 : Nat := 14771469219131949306
def w248 : Nat := 18446738554609203962
def w249 : Nat := 18446462602943593210
def w250 : Nat := 14468034567602227200
def w251 : Nat := 289360691365414092
def w252 : Nat := 18084767257853952000
def w253 : Nat := 274882101312000
def w254 : Nat := 1073758208250
def w255 : Nat := 18085042135760960000
def w256 : Nat := 14467813806296320200
def w257 : Nat := 18014398513676352000
def w258 : Nat := 1085097073470802442
def w259 : Nat := 6148909172136169552
def w260 : Nat := 3689330050012946978
def w261 : Nat := 12297923207459700650
def w262 : Nat := 93824986666240
def w263 : Nat := 14757451553959641036
def w264 : Nat := 16557350588160
def w265 : Nat := 18441958926074314496
def w266 : Nat := 18446462599019167744
def w267 : Nat := 18446683364346808520
def w268 : Nat := 18446744072783186120
def w269 : Nat := 3617008645272435450
def w270 : Nat := 18376374234298842880
def w271 : Nat := 71777214294262010
def w272 : Nat := 18446462602943528960
def w273 : Nat := 18376374255773351680
def w274 : Nat := 361700864190055680
def w275 : Nat := 18085043209519104000
def w276 : Nat := 18446462600080261120
def w277 : Nat := 18424225731958603520
def w278 : Nat := 18446650246712992290
def w279 : Nat := 18446743708620619520
def w280 : Nat := 18398892232435367680
def w281 : Nat := 18422818700672433920
def w282 : Nat := 18446727515178967200
def w283 : Nat := 18392700053530672896
def w284 : Nat := 18445899635877805824
def w285 : Nat := 278163506396412
def w286 : Nat := 18433233068652297984
def w287 : Nat := 18446515582257868848
def w288 : Nat := 18389323178443865856
def w289 : Nat := 18446743854649507584
def w290 : Nat := 18446743197519511296
def w291 : Nat := 18432388849880596224
def w292 : Nat := 3689348817318890700
def w293 : Nat := 18446727516408508656
def w294 : Nat := 18446727513174650928
def w295 : Nat := 14467963923993233544
def w296 : Nat := 18379190079282282240
def w297 : Nat := 18446744009268330240
def w298 : Nat := 18446743042900688640
def w299 : Nat := 18379188984065621760
def w300 : Nat := 18442521949042179840
def w301 : Nat := 1085102596360827120
def w302 : Nat := 18446462602775163120
def w303 : Nat := 47851476201636090
def w304 : Nat := 12297829382477490926
def w305 : Nat := 17361641481139187964
def w306 : Nat := 17361641481125818416
def w307 : Nat := 18446462603027742924
def w308 : Nat := 18446462603014373376
def w309 : Nat := 6148914691236189520
def w310 : Nat := 14757395258966854848
def w311 : Nat := 3689348814741713712
def w312 : Nat := 18446462603026759680
def w313 : Nat := 281470681808880
def w314 : Nat := 14757451553104003020
def w315 : Nat := 14757170082422194380
def w316 : Nat := 12297917688348080890
def w317 : Nat := 281474976645120
def w318 : Nat := 17216961131453612032
def w319 : Nat := 4008636142
def w320 : Nat := 361695345157406720
def w321 : Nat := 18446744073625336570
def w322 : Nat := 361700864106168320
def w323 : Nat := 12659337080509235200
def w324 : Nat := 18446744070762025040
def w325 : Nat := 12659530243715891200
def w326 : Nat := 1085097073538173450
def w327 : Nat := 6148820866244280320
def w328 : Nat := 18446744070846218240
def w329 : Nat := 1431633920
def w330 : Nat := 12297923203170304000
def w331 : Nat := 281470681787050
def w332 : Nat := 17723342345244569840
def w333 : Nat := 12297641736783462400
def w334 : Nat := 4557361348983324672
def w335 : Nat := 18446744072648442048
def w336 : Nat := 4557430887737720832
def w337 : Nat := 18229723550950883328
def w338 : Nat := 4244438268
def w339 : Nat := 14974187289516638208
def w340 : Nat := 17216886076613765802
def w341 : Nat := 18446744072850505728
def w342 : Nat := 3689573990428311552
def w343 : Nat := 18446744070273564672
def w344 : Nat := 14757451549668016128
def w345 : Nat := 17216961134316923562
def w346 : Nat := 18229723554993205488
def w347 : Nat := 18446462602168762368
def w348 : Nat := 12297829383618359022
def w349 : Nat := 17361641481340517628
def w350 : Nat := 18389322302270537472
def w351 : Nat := 14757170083281174528
def w352 : Nat := 18446744073456844800
def w353 : Nat := 1085367505901322240
def w354 : Nat := 6148909172203540560
def w355 : Nat := 12659524727630441130
def w356 : Nat := 1085086035219578880
def w357 : Nat := 18446744069667225600
def w358 : Nat := 252641280
def w359 : Nat := 17361658034195005440
def w360 : Nat := 18442521884617670400
def w361 : Nat := 1085086039514480640
def w362 : Nat := 12297829383820475130
def w363 : Nat := 18446462598985482240
def w364 : Nat := 12659530246579202730
def w365 : Nat := 17361376567808163840
def w366 : Nat := 18446744073703980970
def w367 : Nat := 6148914691230946560
def w368 : Nat := 14757395258954271744
def w369 : Nat := 18446744073706209228
def w370 : Nat := 13369548
def w371 : Nat := 3689348814738567936
def w372 : Nat := 17361641481122672640
def w373 : Nat := 18446744073708568560
def w374 : Nat := 15728880
def w375 : Nat := 1085102592570167040
def w376 : Nat := 6148914691236495360
def w377 : Nat := 1085102592571146240
def w378 : Nat := 12297829383904668330
def w379 : Nat := 17361641481391042800
def w380 : Nat := 12297923206033615530
def w381 : Nat := 17361658038237327600

def s0_T : Nat := 7668058320836127338
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[],[1]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide +kernel)
def s0_PM : List Nat := [2,8,32,64]
def s0_QM : List Nat := [1,4,16,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := [[0,3,1,2,5]]
def s0_d_1 : List (List Nat) := [[w1,w33]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_1 : LevelN true s0_T 1 s0_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 0) rfl rfl (by decide +kernel)
def s0_x_1 := toC16 s0_d_1
theorem s0_n_1 : 1 = s0_d_1.length := rfl
def s0_d_2 : List (List Nat) := [[w1,w33,w2],[w1,w33],[w70,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 1) (nx := s0_x_1) (decHints s0_P 1 [0]) s0_cfg s0_l_1 s0_n_1 rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
theorem s0_n_2 : 3 = s0_d_2.length := rfl
def s0_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 3) (nx := s0_x_2) (decHints s0_P 5 [274960]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 2893606913523066920
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[],[1]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide +kernel)
def s1_PM : List Nat := [8,32]
def s1_QM : List Nat := [1,2,4,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 63 2 6 64 65 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,3,2]]
def s1_d_1 : List (List Nat) := [[w42,w88],[w49,w22]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2 : List (List Nat) := [[w42,w1,w0],[w49,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 2 [16]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 2 = s1_d_2.length := rfl
def s1_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 2) (nx := s1_x_2) (decHints s1_P 4 [4896]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1 : List (List Nat) := [[w2,w124],[w182,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2 : List (List Nat) := [[w2,w31,w0],[w22,w2,w0],[w88,w2,w0],[w43,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [16]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [12816]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := []
def s3_d_2 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 3233633873789201632
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(12297829382473034410,4,[2,1,3],false),(6148914691236517205,4,[1,2,3],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,3,[0,1,3],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_3
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(1,[(0,0,2)]),(3,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[5,6,7,10,11,13],[0,1,2,3,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [32,64,128,1024,2048,8192]
def s4_QM : List Nat := [1,2,4,8,16,256,512,4096,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 7 7 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[2,4,0,7,1,9,5,8,6,3]]
def s4_d_2 : List (List Nat) := [[w88,w33,w39]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 1 [2]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 1 = s4_d_2.length := rfl
def s4_d_3 : List (List Nat) := [[w1,w33,w39,w0],[w1,w2,w183,w0],[w50,w1,w39,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 1) (nx := s4_x_2) (decHints s4_P 3 [562]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 3 = s4_d_3.length := rfl
def s4_d_4 : List (List Nat) := [[w1,w33,w2,w0,w5],[w50,w1,w2,w0,w5],[w1,w39,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 3) (nx := s4_x_3) (decHints s4_P 22 [2747800664905103620,5443878]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 3 = s4_d_4.length := rfl
def s4_d_5 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 16 [5870586279222969344,1505]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 7957419012188434030
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[0],[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32,64]
def s5_QM : List Nat := [1,16,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 7 5 3 8 4681 32767 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,2,3,1]]
def s5_d_1 : List (List Nat) := [[w184,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 1 = s5_d_1.length := rfl
def s5_d_2 : List (List Nat) := [[w88,w1,w2],[w49,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 1) (nx := s5_x_1) (decHints s5_P 1 [0]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 2 = s5_d_2.length := rfl
def s5_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 2) (nx := s5_x_2) (decHints s5_P 4 [12321]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 2170205185142300190
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[],[0]],[1,2,3,4],[0,5,6,7])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16]
def s6_QM : List Nat := [1,32,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := [[0,3,1,2,5]]
def s6_d_1 : List (List Nat) := [[w31,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_1 : LevelN true s6_T 1 s6_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 0) rfl rfl (by decide +kernel)
def s6_x_1 := toC16 s6_d_1
theorem s6_n_1 : 1 = s6_d_1.length := rfl
def s6_d_2 : List (List Nat) := [[w1,w31,w0],[w31,w0],[w22,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 1) (nx := s6_x_1) (decHints s6_P 1 [0]) s6_cfg s6_l_1 s6_n_1 rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
theorem s6_n_2 : 3 = s6_d_2.length := rfl
def s6_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 3) (nx := s6_x_2) (decHints s6_P 5 [274960]) s6_cfg s6_l_2 s6_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 16782920098433788136
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
def s7_Z : List SliceD := []
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := fun _ h => by cases h
def s7_C : List (Nat × List (Nat × Nat × Nat)) := []
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[],[3,5,6,7],[0,1,2,4])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide)) (by decide +kernel)
def s7_PM : List Nat := [8,32,64,128]
def s7_QM : List Nat := [1,2,4,16]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 0 0 15 4 4 16 4369 65535 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := []
def s7_d_3 : List (List Nat) := [[w1,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3386195639074172670
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s8_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_s_1 : SliceProp true s8_R s8_T (18374966859414961920,3,[0,1,2],false) := mkSlice (w := 8) s8_B s3_B s3_L (by decide +kernel)
def s8_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false),(18374966859414961920,3,[0,1,2],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_1
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def s8_QM : List Nat := [1,256,4096,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 2 2 31 11 5 32 1162219258676257 36028797018963967 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := [[2,0,3,1]]
def s8_d_3 : List (List Nat) := [[w2,w31,w0,w5],[w1,w2,w60,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
def s8_x_3 := toC16 s8_d_3
theorem s8_n_3 : 2 = s8_d_3.length := rfl
def s8_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 2) (nx := s8_x_3) (decHints s8_P 4 [12816]) s8_cfg s8_l_3 s8_n_3 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 791226151127941118
def s9_R : List Nat := [0,1,2,3,4]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
def s9_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[],[1,2,4,8,13,19,21,22,25],[0,18,24,29,30])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,16,256,8192,524288,2097152,4194304,33554432]
def s9_QM : List Nat := [1,262144,16777216,536870912,1073741824]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 9 5 32 1134979744801 35184372088831 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_5 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [2016]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3233844980021783776
def s10_R : List Nat := [0,1,2,3,4]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,14,30)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s10_B s4_B s4_L (by decide +kernel)
def s10_Z : List SliceD := [(18446462603027742720,6,[0,1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[],[5,6,11,14,15,22,26,29],[1,3,4,9,24,28,30,31])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [32,64,2048,16384,32768,4194304,67108864,536870912]
def s10_QM : List Nat := [2,8,16,512,16777216,268435456,1073741824,2147483648]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_6 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [143328]) s10_cfg (LevelN_nil true s10_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 12171163710188464360
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s11_B s7_B s7_L (by decide +kernel)
def s11_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[],[3,5,6,7,11,13,15],[0,1,2,4,8,9,10,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [8,32,64,128,2048,8192,32768]
def s11_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [992]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 17213020460017577704
def s12_R : List Nat := [0,1,2,3,4]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (1085102592571150095,5,[3,0,1,4],false) := mkSlice (w := 0) s12_B s11_B s11_L (by decide +kernel)
def s12_Z : List SliceD := [(1085102592571150095,5,[3,0,1,4],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[],[3,5,6,9,10,23,27,29,30],[1,2,4,19,28])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [8,32,64,512,1024,8388608,134217728,536870912,1073741824]
def s12_QM : List Nat := [2,4,16,524288,268435456]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 31 9 5 32 1134979744801 35184372088831 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_5 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [2784]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 7704087667619293930
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[],[1,3,5,6,7,9,11,13,14],[0,2,4,8,10,12,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,32,64,128,512,2048,8192,16384]
def s13_QM : List Nat := [1,4,16,256,1024,4096,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [2272]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 2228999164269625070
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s14_B s13_B s13_L (by decide +kernel)
def s14_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[],[1,2,12,13,14,21,22,25,26,28],[0,4,8,29,30])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4,4096,8192,16384,2097152,4194304,33554432,67108864,268435456]
def s14_QM : List Nat := [1,16,256,536870912,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 31 10 5 32 36319351833633 1125899906842623 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0]]
def s14_d_5 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [3040]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 787579002338282222
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := fun _ h => by cases h
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s15_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := []
def s15_d_3 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 9262356915991249034
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide +kernel)
def s16_PM : List Nat := [2,8,128,32768]
def s16_QM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 4095 4 12 4096 68736258049 281474976710655 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 3381691970726276846
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s17_B s3_B s3_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s17_QM : List Nat := [1,16,256,4096,16384,32768]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_3 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 1 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 792082670686178046
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := fun _ h => by cases h
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,16,32,64,128,512,2048]
def s18_QM : List Nat := [1,256,1024,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := []
def s18_d_3 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T : Nat := 791225051616313086
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (6148914691236517205,4,[2,1,3,4],false) := mkSlice (w := 0) s19_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (14757395258967641292,4,[4,3,2,0],true) := mkSlice (w := 2) s19_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_2 : SliceProp true s19_R s19_T (3689348814741910323,4,[0,2,3,4],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_3 : SliceProp true s19_R s19_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_4 : SliceProp true s19_R s19_T (3689292520605548544,3,[0,2,3],false) := mkSlice (w := 16) s19_B s3_B s3_L (by decide +kernel)
def s19_Z : List SliceD := [(6148914691236517205,4,[2,1,3,4],false),(14757395258967641292,4,[4,3,2,0],true),(3689348814741910323,4,[0,2,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(3689292520605548544,3,[0,2,3],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_4
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,4,10,13,14,19,21,22,25,27],[0,8,18,24,29,30])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,16,1024,8192,16384,524288,2097152,4194304,33554432,134217728]
def s19_QM : List Nat := [1,256,262144,16777216,536870912,1073741824]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 5 5 63 11 6 64 (ofL [18300341342965825,1]) (ofL [1152921504606846975,63]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := [[5,0,1,2,3,6,4]]
def s19_d_3 : List (List Nat) := [[w2,w60,w7,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
theorem s19_n_3 : 1 = s19_d_3.length := rfl
def s19_d_4 : List (List Nat) := [[w2,w0,w7,w5,w3],[w1,w2,w60,w0,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 1) (nx := s19_x_3) (decHints s19_P 2 [0]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
theorem s19_n_4 : 2 = s19_d_4.length := rfl
def s19_d_5 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s19_l_5 : LevelN true s19_T 5 s19_d_5 := levelStep_fast (nl := 2) (nx := s19_x_4) (decHints s19_P 12 [77263008829457]) s19_cfg s19_l_4 s19_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 6 := lowSearch s19_B s19_l_5 (by decide +kernel)

def s20_T : Nat := 263738376747285672
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,6,[0,3,2,4],false) := mkSlice (w := 0) s20_B s4_B s4_L (by decide +kernel)
def s20_Z : List SliceD := [(3689348814741910323,6,[0,3,2,4],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[],[3,5,10,13,21,24],[1,2,20,26,28,29])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,32,1024,8192,2097152,16777216]
def s20_QM : List Nat := [2,4,1048576,67108864,268435456,536870912]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 63 6 6 64 1090785345 68719476735 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_6 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [131040]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 7 := lowSearch s20_B s20_l_6 (by decide +kernel)

def s21_T : Nat := 16927037485566454504
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s21_B s7_B s7_L (by decide +kernel)
def s21_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def s21_QM : List Nat := [1,2,4,16,256,1024,4096]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s21_l_4 : LevelN true s21_T 4 s21_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [992]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T : Nat := 17215272259831787240
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s22_B s7_B s7_L (by decide +kernel)
def s22_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[],[3,5,6,7,9,10,11,13,14,15],[0,1,2,4,8,12])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [8,32,64,128,512,1024,2048,8192,16384,32768]
def s22_QM : List Nat := [1,2,4,16,256,4096]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0]]
def s22_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [736]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 18369895808707263208
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (1085102592571150095,5,[0,1,4,3],false) := mkSlice (w := 0) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (281470681808895,5,[0,2,1,3],false) := mkSlice (w := 0) s23_B s22_B s22_L (by decide +kernel)
def s23_Z : List SliceD := [(3689348814741910323,5,[0,2,3,4],false),(1085102592571150095,5,[0,1,4,3],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[0,2,1,3],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_3
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[],[3,5,6,9,12,17,18,25,26,28],[1,2,4,10,20,24])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,32,64,512,4096,131072,262144,33554432,67108864,268435456]
def s23_QM : List Nat := [2,4,16,1024,1048576,16777216]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 4 4 63 10 6 64 18300341342965825 1152921504606846975 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0,1,2,3]]
def s23_d_6 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 14 [2008638633403093472,123518]) s23_cfg (LevelN_nil true s23_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 7 := lowSearch s23_B s23_l_6 (by decide +kernel)

def s24_T : Nat := 2947650933697816808
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s24_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_1 : SliceProp true s24_R s24_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_2 : SliceProp true s24_R s24_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s24_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_3 : SliceProp true s24_R s24_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s24_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_s_4 : SliceProp true s24_R s24_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s24_B s3_B s3_L (by decide +kernel)
def s24_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,3,[0,2,3],false),(17361641481138401520,3,[0,1,3],false)]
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
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[3,5,6,7,11,13],[0,1,2,4,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [8,32,64,128,2048,8192]
def s24_QM : List Nat := [1,2,4,16,256,512,1024,4096,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 5 5 1023 6 10 1024 1127000493261825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0,1,2,3,5,4]]
def s24_d_3 : List (List Nat) := [[w185,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
theorem s24_n_3 : 1 = s24_d_3.length := rfl
def s24_d_4 : List (List Nat) := [[w1,w33,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 1) (nx := s24_x_3) (decHints s24_P 5 [205120]) s24_cfg s24_l_3 s24_n_3 rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
theorem s24_n_4 : 1 = s24_d_4.length := rfl
def s24_d_5 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 1) (nx := s24_x_4) (decHints s24_P 13 [1310004461993937376]) s24_cfg s24_l_4 s24_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 2233256542012841726
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s25_B s5_B s5_L (by decide +kernel)
def s25_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096]
def s25_QM : List Nat := [1,256,8192,16384,32768]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [1248]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 2929636260306233512
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,7,15)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s26_B s5_B s5_L (by decide +kernel)
def s26_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[],[3,5,7,11,13],[0,1,2,4,6,8,9,10,12,14,15])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,32,128,2048,8192]
def s26_QM : List Nat := [1,2,4,16,64,256,512,1024,4096,16384,32768]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [2016]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 191405904785572520
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[],[3,5,7,9],[0,1,2,4,6,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32,128,512]
def s27_QM : List Nat := [1,2,4,16,64,256,1024,2048,4096,8192,16384,32768]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 4095 4 12 4096 68736258049 281474976710655 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s27_l_4 : LevelN true s27_T 4 s27_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [2272]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T : Nat := 211109453807616750
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
def s28_Z : List SliceD := []
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := fun _ h => by cases h
def s28_C : List (Nat × List (Nat × Nat × Nat)) := []
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,512]
def s28_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_P : List (List Nat) := []
def s28_d_3 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 0 []) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 191665664407695080
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s29_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (16557098929935,4,[0,1,3],false) := mkSlice (w := 0) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3,4],false) := mkSlice (w := 4) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (1085102592571150095,6,[0,1,3,4],false) := mkSlice (w := 0) s29_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s29_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (1095216660735,4,[0,1,2],false) := mkSlice (w := 0) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (3689348814741910323,5,[0,2,3,4],false) := mkSlice (w := 0) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (281470681808895,5,[0,1,2,3],false) := mkSlice (w := 0) s29_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (723401728380766730,4,[1,3,4],false) := mkSlice (w := 1) s29_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (18374966859414961920,4,[0,1,2,4],false) := mkSlice (w := 8) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_15 : SliceProp true s29_R s29_T (1080880403494997760,3,[0,1,4],false) := mkSlice (w := 8) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_16 : SliceProp true s29_R s29_T (1085086035472220160,4,[0,1,3],false) := mkSlice (w := 16) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_17 : SliceProp true s29_R s29_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(2459565876494606882,4,[2,3,4],false),(12297641735351828480,4,[1,2,3],false),(16557098929935,4,[0,1,3],false),(17361641481138401520,4,[0,1,3,4],false),(1085102592571150095,6,[0,1,3,4],false),(14757395258967641292,4,[0,2,3,4],false),(12297829382473034410,5,[1,2,3,4],false),(1095216660735,4,[0,1,2],false),(3689292520605548544,4,[0,2,3],false),(3689348814741910323,5,[0,2,3,4],false),(71777214294589695,5,[0,1,2,4],false),(281470681808895,5,[0,1,2,3],false),(18446462603027742720,5,[0,1,2,3],false),(723401728380766730,4,[1,3,4],false),(18374966859414961920,4,[0,1,2,4],false),(1080880403494997760,3,[0,1,4],false),(1085086035472220160,4,[0,1,3],false),(868082074056920076,3,[0,3,4],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_17
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(1,0,1)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(1,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(0,[(2,1,2)]),(0,[(0,1,2)]),(13,[(0,0,2)]),(17,[]),(13,[(0,1,2)])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,5,6,9,10,11,13,14,15,19,21,23,25],[0,1,2,4,8,12,17,18,20,22,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,32,64,512,1024,2048,8192,16384,32768,524288,2097152,8388608,33554432]
def s29_QM : List Nat := [1,2,4,16,256,4096,131072,262144,1048576,4194304,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 23 23 131071 13 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,16777344]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2199023255551]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_P : List (List Nat) := [[6,10,11,12,0,4,13,14,9,8,2,5,7,3,17,15],[21,35,1,23,16,36,41,45,47,24,26,27,28,34,37,38],[40,42,48,49,30,31,32,33,39,43,44,19,46,50,51,52],[53,54,61,62,63,25,29,55,57,58,59,60,22,65,77,56],[20,64,66,67,75,97,103,18,68,69,70,71,72,73,74,76],[78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93],[94,95,96,98,99,100,101,102,104,105,106,107,108,109,110,111],[112,113,114,115,116,117,118,119]]
def s29_d_4 : List (List Nat) := [[w51,w44,w2,w19,w3],[w1,w2,w125,w19,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 3 [42932]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
theorem s29_n_4 : 2 = s29_d_4.length := rfl
def s29_d_5 : List (List Nat) := [[w1,w2,w186,w89,w5,w3],[w187,w1,w2,w89,w5,w3],[w188,w1,w2,w0,w5,w3],[w42,w71,w2,w0,w5,w3],[w72,w42,w1,w0,w5,w3],[w42,w1,w2,w0,w5,w52],[w20,w2,w189,w0,w5,w3],[w20,w2,w31,w0,w5,w73],[w20,w22,w74,w0,w5,w3],[w20,w22,w2,w0,w5,w90],[w20,w22,w2,w0,w5,w73],[w20,w22,w2,w0,w19,w3],[w20,w75,w22,w2,w0,w3],[w22,w1,w2,w0,w5,w52],[w22,w126,w2,w0,w5,w3],[w127,w22,w2,w0,w5,w3],[w190,w1,w2,w0,w5,w3],[w51,w44,w2,w0,w5,w3],[w44,w1,w2,w29,w19,w3],[w76,w44,w1,w2,w0,w3],[w77,w44,w1,w2,w0,w19],[w1,w2,w74,w0,w5,w90],[w1,w2,w74,w0,w5,w73],[w1,w2,w0,w125,w5,w3],[w20,w1,w2,w29,w19,w3],[w51,w1,w2,w0,w78,w5],[w79,w51,w1,w2,w0,w5],[w51,w1,w2,w5,w19,w3],[w79,w1,w2,w0,w128,w5],[w129,w1,w2,w0,w5,w3],[w129,w2,w0,w5,w3],[w76,w1,w2,w0,w78,w5],[w79,w76,w1,w2,w0,w5],[w191,w1,w2,w0,w5,w3],[w91,w1,w2,w0,w5,w104],[w105,w91,w1,w2,w0,w5],[w71,w1,w2,w0,w5,w52],[w77,w71,w1,w2,w0,w5],[w1,w130,w2,w0,w5,w52],[w72,w1,w2,w0,w5,w52],[w77,w72,w1,w2,w0,w5],[w192,w1,w2,w0,w5,w3],[w193,w1,w2,w0,w5,w3],[w194,w1,w2,w0,w5,w3],[w195,w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 2) (nx := s29_x_4) (decHints s29_P 61 [1986563123476215083,1955841145065443716,12846418892509907067,12990829223168550833,12805056146058128279,5581714]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
theorem s29_n_5 : 45 = s29_d_5.length := rfl
def s29_d_6_0 : List (List Nat) := [[w1,w2,w0,w89,w5,w3],[w1,w2,w89,w5,w3],[w1,w2,w0,w5,w196,w3],[w42,w1,w2,w0,w5,w19,w3],[w75,w42,w1,w2,w0,w5,w3],[w20,w2,w31,w0,w5,w3],[w197,w1,w2,w5,w3],[w1,w2,w198,w0,w3],[w131,w1,w2,w0,w5,w3],[w131,w1,w2,w0,w3],[w1,w2,w132,w0,w5],[w199,w1,w2,w0,w5],[w200,w1,w2,w0,w5,w3],[w201,w1,w2,w0,w5,w3],[w20,w22,w2,w0,w5,w3],[w22,w1,w2,w0,w5,w19,w3],[w75,w22,w1,w2,w0,w5,w3],[w80,w22,w1,w2,w0,w5,w3],[w22,w1,w2,w0,w53,w5,w3],[w133,w22,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w202,w3],[w14,w1,w2,w0,w5,w3],[w203,w1,w2,w0,w5,w3],[w49,w1,w2,w0,w5,w61,w3],[w49,w134,w1,w2,w0,w5,w3],[w49,w1,w2,w5,w19,w3],[w20,w1,w2,w0,w5,w3],[w1,w2,w204,w0,w5,w3],[w1,w2,w0,w205,w5,w3],[w44,w1,w2,w0,w29,w5,w3],[w44,w1,w2,w0,w19,w3],[w20,w1,w2,w74,w0,w5,w3],[w1,w2,w74,w0,w5,w3],[w1,w2,w0,w206,w5,w3],[w20,w1,w2,w0,w5,w90],[w1,w2,w0,w5,w90],[w20,w1,w2,w0,w5,w73],[w1,w2,w0,w5,w73],[w20,w1,w2,w0,w29,w5,w3],[w20,w1,w2,w0,w19,w3],[w20,w75,w1,w2,w0,w3],[w1,w2,w207,w5,w3],[w1,w2,w0,w53,w5,w15],[w208,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w209,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_0 : LevelN true s29_T 6 s29_d_6_0 := levelStep_fast (nl := 45) (nx := s29_x_5) (decHints s29_P 874 [10737990953828803604,3110150551282348305,11403414702674817611,10574085481426950113,1157443813183328606,3113785701442474677,9349685099724090133,9223579918954211761,2162325956608853148,11386761350016436343,2172670323531351524,1459480747770258916,2180270218817853301,9360483618794668519,16419563384670380062,11412649352165023297,8361810620541324256,13143204872093115460,13198769250547680048,807346147480046400,13916423170995304038,4774976744249622858,12973510810787824772,50175709291818048,811229246872841020,12732594793025897314,8463802183217844240,6125852644726245376,244936029773054992,12732083758425039902,3654220483457919760,3130716609724510899,9701140196577970,11913224980356626946,8436439481102074554,2594972469769207895,2323932460170354688,12733113492851395358,820554189432160850,1202868699170042726,3918981942358434315,12708274281521525003,2820701591724321835,12805741742979549050,12451322743474416769,795800265952338976,4617406436870458180,8265553542478442752,5766141009818489009,12950465751736333923,1998616927815316665,7775635504350951560,13107197004770306334,5448125009794216369,12806128188267044490,9284185482507629745,2207295438667352714,1204681283488390683,15815113366968775979,24053694337234098,5437863980334103125,9561624841690134272,11653550385605871691,1144032444989841418,2193783113088376384,3906497359201710562,393872845217733478,1979125328608618016,13337719878509430374,2306439372758274995]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_1 : List (List Nat) := [[w1,w210,w0,w5,w3],[w211,w1,w0,w5,w3],[w1,w2,w135,w5,w3],[w1,w2,w0,w212,w3],[w213,w1,w2,w0,w3],[w51,w1,w2,w0,w29,w5,w3],[w51,w1,w2,w0,w5,w3],[w1,w2,w29,w5,w19,w3],[w1,w2,w0,w128,w29,w5,w3],[w1,w2,w0,w5,w214,w3],[w76,w1,w2,w0,w29,w5,w3],[w76,w1,w2,w0,w5,w3],[w1,w2,w0,w78,w29,w5],[w1,w2,w0,w78,w5],[w79,w1,w2,w0,w29,w5],[w79,w1,w2,w0,w5],[w1,w2,w0,w5,w215,w3],[w2,w216,w0,w5,w3],[w217,w2,w0,w5,w3],[w1,w2,w0,w136,w5,w3],[w1,w2,w136,w5,w3],[w91,w1,w2,w0,w5,w61,w3],[w91,w1,w2,w0,w5,w3],[w218,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w104,w61],[w1,w2,w0,w5,w104],[w105,w1,w2,w0,w5,w61],[w105,w1,w2,w0,w5],[w1,w2,w0,w219,w5,w3],[w1,w2,w0,w5,w61,w3],[w220,w1,w2,w0,w5,w3],[w1,w2,w0,w221,w5,w3],[w1,w2,w137,w5,w3],[w222,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w223,w3],[w34,w1,w2,w0,w53,w5],[w71,w1,w2,w0,w5,w19,w3],[w71,w1,w2,w0,w5,w3],[w1,w130,w2,w0,w5,w19,w3],[w72,w1,w2,w0,w5,w19,w3],[w72,w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_1 : LevelN true s29_T 6 s29_d_6_1 := levelStep_fast (nl := 45) (nx := s29_x_5) (decHints s29_P 790 [424216264397704672,4061738785330290974,424216264397704672,4061738782648820958,6188823615587099104,832176648501003537,2684445841012643588,6649351834034129739,3276218882557719620,12759455674079623979,1234305921357951922,10572944881894531762,15110152117258656043,792827095805899987,13128849481846696715,15479066200810796640,5842599530309092540,795812687302036235,827715330054499115,3141704850892721931,12734239576518519194,12225335765293460112,1993474168344777699,3139206452554381994,11072567635621743675,10224872979276053291,4630900783987419550,5815601957856157200,16185393765498949931,2180271214158093867,2443517438044553698,5859993738813826078,3682578154935935505,2602554898307573398,2443514586211422692,2324067267677732894,3918977270361011458,6557288629771983684,3919065251563917861,854922152511220571,11581584903308381451,12820218377962383707,1986573048985039329,10291599904046227939,12732715980096641035,4278025921491473843,5859483574008562718,7157540001805970193,5815590919721976886,154079607549268267,7363666956646043716,3100080411995415619,1954035250276380848,6791957336758243611,2175777454059033059,12949277406896074297,4268173881813132883,6031362104995628134,7069356609856845115,9827333131411554846,5919246869782436483,8264122896255070896,7135197498377810097,12875990503860468534,10172236462965751058,2472670491408599965,12731870499856012565,307378]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6_2 : List (List Nat) := [[w1,w2,w0,w5,w52,w19],[w1,w2,w0,w5,w52],[w77,w1,w2,w0,w5,w19],[w77,w1,w2,w0,w5],[w126,w1,w2,w0,w5,w3],[w1,w2,w224,w0,w5,w3],[w127,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w225,w3],[w1,w2,w226,w5,w3],[w227,w1,w2,w0,w5,w3],[w1,w2,w228,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_6_2 : LevelN true s29_T 6 s29_d_6_2 := levelStep_fast (nl := 45) (nx := s29_x_5) (decHints s29_P 271 [1221234985947738810,1993591407959857707,1220974931481836202,11665200561646538667,13106353021227244318,17635747267898679523,11354341274338637824,3451633198358569914,1307093082250534528,7364793132708334347,49575819159747699,1536484714895575842,5839773513253544785,14425926843154572714,10534667416312621700,3683427312592162571,1806844028220974393,2443517681259929219,16293570135713768990,6943043266647503714,10608971306162455046,10500603432929857291,9308561563362611]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_d_6 : List (List Nat) := (s29_d_6_0 ++ (s29_d_6_1 ++ s29_d_6_2))
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := (LevelN_append s29_l_6_0 (LevelN_append s29_l_6_1 s29_l_6_2))
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_n_6 : 97 = s29_d_6.length := by decide +kernel
def s29_d_7_0 : List (List Nat) := [[w42,w1,w2,w0,w5,w3],[w1,w2,w31,w0,w5,w3],[w22,w1,w2,w0,w5,w3],[w92,w1,w2,w0,w5,w3],[w1,w2,w0,w7,w5,w3],[w49,w1,w2,w0,w5,w3],[w44,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w229,w3],[w20,w1,w2,w0,w5,w3],[w230,w1,w2,w0,w5,w3],[w231,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w3,w15],[w232,w1,w2,w0,w5,w3],[w36,w1,w2,w0,w5,w3],[w1,w2,w0,w29,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_0 : LevelN true s29_T 7 s29_d_7_0 := levelStep_fast (nl := 97) (nx := s29_x_6) (decHints s29_P 917 [16279258184550450193,6994408056084829521,4629770790261240081,13191351713262485568,72225310758079615,1459575367451811022,15500832808679773204,849704650148939019,6804942086887752478,7729379001655955944,5062963294713947220,4629771065357308742,4702111233447560132,14377702729521043521,505811830342978485,6917564215972594944,16244793781098917888,16501722426705993336,4818869559959576066,1134907245118641518,4995932896842744576,8607070502536312689,289417193311381451,5796256348732982613,6171203466641560606,13991145436065490300,2581215774272987432,302341929859810594,9259403178926343940,1965894088086801728,2891904114850159906,2182240468446863394,2842385179586077762,9369950330429636688,15078651887395811458,4681972785817631958,7915130977093405515,2018739580892309741,585995863286285252,9521811052711891976,13224711623996547508,1152996134420121633,2307340408238571600,4746842249126502400,16293585717857215006,9462928353998889777,4611724722577822515,3688448646727102528,4747668401193001984,4963032624201890419,3595916357590737758,7065926834982290278,3676633907572376422,7366593084498993507,4611728240119522902,2162625574536769600,8315443959191521603,5621449130832541499,8071873365018726644,140088640484019983,3463233135253070304,4699609779585037796,3598973503570014535,5352480109404818180,1202754751265105225,6417441544205964217,17514229725639563566,9363953369337962321,12221145006124169577]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_1 : List (List Nat) := [[w70,w1,w2,w0,w5,w3],[w1,w39,w2,w0,w5,w3],[w1,w2,w0,w5,w61,w3],[w233,w1,w2,w0,w5,w3],[w134,w1,w2,w0,w5,w3],[w1,w23,w2,w0,w5,w3],[w1,w2,w0,w5,w3,w81],[w34,w1,w2,w0,w5,w3],[w54,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w19,w3],[w75,w1,w2,w0,w5,w3],[w1,w2,w0,w5,w3,w45],[w80,w1,w2,w0,w5,w3],[w1,w2,w0,w53,w5,w3],[w1,w2,w0,w5,w3,w234]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_1 : LevelN true s29_T 7 s29_d_7_1 := levelStep_fast (nl := 97) (nx := s29_x_6) (decHints s29_P 938 [1230909749491466513,1373903623898077983,6149071916181295425,16815967194585322833,2098418062390726929,1289195105171021328,6133373964320314654,1314509105344352785,12773354106002727518,1364642521780854085,798425877714766596,2961418992132100273,5815008085222247243,10525213292852555611,17971969400297861554,1157443877995738706,17371809928923389460,2180271295485252000,2441276320840293954,153846493559802699,3397167738412790274,3612557749559566889,4733813506709328961,1301859223882215753,1288622787780290841,2176896812673404945,5900176181748162868,9084623707055001877,4120293510939811347,7154047483362428033,10465117615793014326,4297246657442552089,4279939606530896826,16263331849171252835,1230522088431878403,16240281595971309845,4256242935686644033,7377937683294337761,10593312824693034803,4121415103116817971,4734590120812745267,1265953024658781211,5512324456000983347,2942178067268509271,8793220183140531503,5425471225532340027,284055740731224818,2689280484755349823,12295455501077033701,7223557626720629311,2755956819357836607,2458492955009695521,2442496666774938210,2171268780534177054,3325034373419611066,7167611126821652362,6150040252120991286,6440541510582022633,2766941036100277118,1385754293922256294,3725360157517099955,1954095343009616435,1986572450521117111,16381090746753962467,17438538685557225617,10606857776273687171,16374561756202216090,3034904061836243185,16299128682480526114,7521968168085118593,3919021808297207392,7364128328121738774,3612768964580894051,139822]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7_2 : List (List Nat) := [[w235,w1,w2,w0,w5,w3],[w133,w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_7_2 : LevelN true s29_T 7 s29_d_7_2 := levelStep_fast (nl := 97) (nx := s29_x_6) (decHints s29_P 129 [1306767450079101474,16308974792390419026,9468364290548688994,3594495266777866729,3472308520890033723,3832901091720248127,9712173272815448890,12225335864032660106,16402860406104822194,841167393]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_d_7 : List (List Nat) := (s29_d_7_0 ++ (s29_d_7_1 ++ s29_d_7_2))
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := (LevelN_append s29_l_7_0 (LevelN_append s29_l_7_1 s29_l_7_2))
def s29_x_7 := toC16 s29_d_7
theorem s29_n_7 : 32 = s29_d_7.length := rfl
def s29_d_8 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s29_l_8 : LevelN true s29_T 8 s29_d_8 := levelStep_fast (nl := 32) (nx := s29_x_7) (decHints s29_P 40 [13641896702845512587,14243596086646975644,18225061344034182339,3267578667596062155,1834831165]) s29_cfg s29_l_7 s29_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 9 := lowSearch s29_B s29_l_8 (by decide +kernel)

def s30_T : Nat := 3237011625050123500
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s30_B s5_B s5_L (by decide +kernel)
def s30_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s30_Z_ok : ∀ s ∈ s30_Z, SliceProp true s30_R s30_T s := by
  intro s hs
  unfold s30_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s30_s_0
  exact absurd hs (by simp)
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [4,8,32,64,128,1024,2048,8192]
def s30_QM : List Nat := [1,2,16,256,512,4096,16384,32768]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 255 8 8 256 72340172838076673 (ofL [1152921504606846975,15]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
def s30_P : List (List Nat) := [[0]]
def s30_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 2 [1504]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 3241515293398019324
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s31_B s5_B s5_L (by decide +kernel)
def s31_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s31_Z_ok : ∀ s ∈ s31_Z, SliceProp true s31_R s31_T s := by
  intro s hs
  unfold s31_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s31_s_0
  exact absurd hs (by simp)
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def s31_QM : List Nat := [1,2,256,512,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
def s31_P : List (List Nat) := [[0]]
def s31_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [1504]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T : Nat := 263464598351905704
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s32_B s6_B s6_L (by decide +kernel)
def s32_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s32_Z_ok : ∀ s ∈ s32_Z, SliceProp true s32_R s32_T s := by
  intro s hs
  unfold s32_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s32_s_0
  exact absurd hs (by simp)
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [8,32,128,256,512]
def s32_QM : List Nat := [1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
def s32_P : List (List Nat) := [[0]]
def s32_d_4 : List (List Nat) := [[w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1248]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 263741967339945964
def s33_R : List Nat := [0,1,2,3,4]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,5,[1,2,3,4],false) := mkSlice (w := 1) s33_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_1 : SliceProp true s33_R s33_T (12297641735351828480,4,[1,2,3],false) := mkSlice (w := 17) s33_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_2 : SliceProp true s33_R s33_T (6148914691236517205,4,[3,1,2,4],false) := mkSlice (w := 0) s33_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_3 : SliceProp true s33_R s33_T (2459565876494606882,4,[2,3,4],false) := mkSlice (w := 1) s33_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_4 : SliceProp true s33_R s33_T (3689348814741910323,5,[0,3,2,4],false) := mkSlice (w := 0) s33_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_5 : SliceProp true s33_R s33_T (1085102592571150095,5,[0,3,1,4],false) := mkSlice (w := 0) s33_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_s_6 : SliceProp true s33_R s33_T (18446462603027742720,5,[0,1,2,3],false) := mkSlice (w := 16) s33_B s32_B s32_L (by decide +kernel)
def s33_Z : List SliceD := [(12297829382473034410,5,[1,2,3,4],false),(12297641735351828480,4,[1,2,3],false),(6148914691236517205,4,[3,1,2,4],false),(2459565876494606882,4,[2,3,4],false),(3689348814741910323,5,[0,3,2,4],false),(1085102592571150095,5,[0,3,1,4],false),(18446462603027742720,5,[0,1,2,3],false)]
theorem s33_Z_ok : ∀ s ∈ s33_Z, SliceProp true s33_R s33_T s := by
  intro s hs
  unfold s33_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s33_s_6
  exact absurd hs (by simp)
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,6,8,12,13,19,24,25],[0,1,4,16,18,27,28,29])
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,64,256,4096,8192,524288,16777216,33554432]
def s33_QM : List Nat := [1,2,16,65536,262144,134217728,268435456,536870912]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 7 7 255 10 8 256 (ofL [72340172838076673,4112]) (ofL [1152921504606846975,1048575]) s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
def s33_P : List (List Nat) := [[0,4,5,3,6,1,2,7]]
def s33_d_5 : List (List Nat) := [[w20,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_5 : LevelN true s33_T 5 s33_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 6 [31679744]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide +kernel)
def s33_x_5 := toC16 s33_d_5
theorem s33_n_5 : 1 = s33_d_5.length := rfl
def s33_d_6 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s33_l_6 : LevelN true s33_T 6 s33_d_6 := levelStep_fast (nl := 1) (nx := s33_x_5) (decHints s33_P 11 [2181398900519238112]) s33_cfg s33_l_5 s33_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 7 := lowSearch s33_B s33_l_6 (by decide +kernel)

def s34_T : Nat := 3233862572207832288
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (12249977906276641280,4,[1,2,4],false) := mkSlice (w := 9) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (6148914691236517205,6,[1,2,3,4],false) := mkSlice (w := 0) s34_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (4919131752989213764,4,[2,3,4],false) := mkSlice (w := 2) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (12297829382473034410,5,[2,1,3,4],false) := mkSlice (w := 1) s34_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (17361641481138401520,5,[0,1,3,4],false) := mkSlice (w := 4) s34_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (12297641735351828480,4,[2,1,3],false) := mkSlice (w := 17) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_6 : SliceProp true s34_R s34_T (93823560602965,4,[1,2,3],false) := mkSlice (w := 0) s34_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_7 : SliceProp true s34_R s34_T (6148820867675914240,4,[1,2,3],false) := mkSlice (w := 16) s34_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_8 : SliceProp true s34_R s34_T (9838263505978427528,4,[2,3,4],false) := mkSlice (w := 3) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_9 : SliceProp true s34_R s34_T (18446462603027742720,6,[0,1,2,3],false) := mkSlice (w := 16) s34_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_10 : SliceProp true s34_R s34_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s34_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_11 : SliceProp true s34_R s34_T (18374686483949813760,4,[0,1,2],false) := mkSlice (w := 24) s34_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_12 : SliceProp true s34_R s34_T (281470681808895,5,[2,1,3,0],false) := mkSlice (w := 0) s34_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_13 : SliceProp true s34_R s34_T (17361376567555522560,3,[0,1,3],false) := mkSlice (w := 20) s34_B s3_B s3_L (by decide +kernel)
def s34_Z : List SliceD := [(12249977906276641280,4,[1,2,4],false),(6148914691236517205,6,[1,2,3,4],false),(4919131752989213764,4,[2,3,4],false),(12297829382473034410,5,[2,1,3,4],false),(17361641481138401520,5,[0,1,3,4],false),(12297641735351828480,4,[2,1,3],false),(93823560602965,4,[1,2,3],false),(6148820867675914240,4,[1,2,3],false),(9838263505978427528,4,[2,3,4],false),(18446462603027742720,6,[0,1,2,3],false),(18374966859414961920,5,[0,1,2,4],false),(18374686483949813760,4,[0,1,2],false),(281470681808895,5,[2,1,3,0],false),(17361376567555522560,3,[0,1,3],false)]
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
  exact absurd hs (by simp)
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[(1,0,1)]),(5,[]),(6,[]),(2,[(0,0,2)]),(7,[]),(8,[]),(4,[]),(9,[(0,1,2),(0,1,3)]),(10,[]),(11,[]),(9,[]),(12,[]),(1,[(0,1,2),(3,4,0)]),(13,[]),(9,[(0,1,2)]),(9,[(0,1,3)]),(1,[(0,1,2)]),(4,[(0,2,3)]),(2,[(0,1,2)])]
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[5,6,10,11,12,15,22,23,26,27,29],[1,2,4,8,9,19,20,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [32,64,1024,2048,4096,32768,4194304,8388608,67108864,134217728,536870912]
def s34_QM : List Nat := [2,4,16,256,512,524288,1048576,33554432,268435456,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 24 24 2047 11 11 2048 (ofL [36046397799139329,1126449931223104]) (ofL [1152921504606846975,1152921504606846975,1]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
def s34_P : List (List Nat) := [[11,2,4,1,3,16,13,15,7,14,10,6,24,26,0,25],[18,9,28,29,5,8,27,30,31,32,22,12,17,19,20,21],[33,34,35,23]]
def s34_d_3 : List (List Nat) := [[w106,w107,w1,w2]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 0 []) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
theorem s34_n_3 : 1 = s34_d_3.length := rfl
def s34_d_4 : List (List Nat) := [[w138,w1,w2,w0,w53],[w107,w1,w2,w41,w5],[w106,w1,w39,w2,w0]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 1) (nx := s34_x_3) (decHints s34_P 3 [1784603]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
theorem s34_n_4 : 3 = s34_d_4.length := rfl
def s34_d_5 : List (List Nat) := [[w2,w124,w0,w5,w3],[w2,w31,w41,w0,w5],[w1,w236,w2,w0,w5,w3],[w138,w1,w2,w0,w5,w3],[w1,w33,w39,w0,w5,w3],[w1,w33,w2,w0,w53,w5],[w107,w1,w2,w0,w5,w3],[w1,w39,w2,w60,w0,w3],[w1,w39,w2,w41,w0,w5],[w237,w1,w2,w0,w5,w3],[w1,w2,w238,w60,w0,w5],[w106,w1,w2,w0,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := levelStep_fast (nl := 3) (nx := s34_x_4) (decHints s34_P 70 [2164994762813477171,9707521760017745988,3582195740863836731,13019971946773759154,8612489670498284322,42143367400274773]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
def s34_x_5 := toC16 s34_d_5
theorem s34_n_5 : 12 = s34_d_5.length := rfl
def s34_d_6 : List (List Nat) := [[w2,w31,w0,w5,w3],[w43,w2,w0,w5,w3],[w1,w33,w2,w0,w5,w3],[w1,w39,w2,w0,w5,w3],[w1,w2,w60,w0,w5,w3],[w1,w2,w41,w0,w5],[w1,w2,w0,w53,w5]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := levelStep_fast (nl := 12) (nx := s34_x_5) (decHints s34_P 214 [11394584649359299379,4487849584664216036,11664426540164325666,11687936687800951201,7361979244245823794,12682553334307452347,1243294974643155656,8458264776767051425,7632314602203741015,3098515178141239654,8455156458392851905,5442712299963963257,136548915454302344,8948185681123470110,2184778551048159712,16581788527322771942,131331079609937]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
def s34_x_6 := toC16 s34_d_6
theorem s34_n_6 : 7 = s34_d_6.length := rfl
def s34_d_7 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 7) (nx := s34_x_6) (decHints s34_P 29 [12207004481428275,13188237019468688305,8183819896]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def s35_T : Nat := 12153224078465494248
def s35_R : List Nat := [0,1,2,3,4]
def s35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,2,10),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (71777214294589695,5,[0,1,2,4],false) := mkSlice (w := 0) s35_B s11_B s11_L (by decide +kernel)
def s35_Z : List SliceD := [(71777214294589695,5,[0,1,2,4],false)]
theorem s35_Z_ok : ∀ s ∈ s35_Z, SliceProp true s35_R s35_T s := by
  intro s hs
  unfold s35_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s35_s_0
  exact absurd hs (by simp)
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[],[3,5,6,10,27,29],[1,2,4,22,25,26])
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [8,32,64,1024,134217728,536870912]
def s35_QM : List Nat := [2,4,16,4194304,33554432,67108864]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 63 6 6 64 1090785345 68719476735 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
def s35_P : List (List Nat) := [[0]]
def s35_d_5 : List (List Nat) := [[w1,w2,w0,w5,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s35_l_5 : LevelN true s35_T 5 s35_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2528]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T : Nat := 3978924751651404320
def s36_R : List Nat := [0,1,2,3,4,5]
def s36_E : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,1,5),(3,1,9),(4,4,20),(5,1,33)]
set_option maxHeartbeats 0 in
theorem s36_B : baseOK s36_T s36_R s36_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s36_s_0 : SliceProp true s36_R s36_T (4919131752989213764,6,[3,5,2,4],false) := mkSlice (w := 2) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_1 : SliceProp true s36_R s36_T (1080863910820577280,4,[0,5,1],false) := mkSlice (w := 24) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_2 : SliceProp true s36_R s36_T (864704322795998208,4,[0,4,5],false) := mkSlice (w := 10) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_3 : SliceProp true s36_R s36_T (14699749187159851008,4,[0,2,5],false) := mkSlice (w := 26) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_4 : SliceProp true s36_R s36_T (6124895494649937920,4,[2,5,1],false) := mkSlice (w := 24) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_5 : SliceProp true s36_R s36_T (4899991162510656512,4,[2,4,5],false) := mkSlice (w := 10) s36_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_6 : SliceProp true s36_R s36_T (219043332147,4,[0,2,5],false) := mkSlice (w := 0) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_7 : SliceProp true s36_R s36_T (17361641481138401520,6,[3,0,5,4,1],false) := mkSlice (w := 4) s36_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_8 : SliceProp true s36_R s36_T (868068828377776128,4,[3,5,0],false) := mkSlice (w := 18) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_9 : SliceProp true s36_R s36_T (23925738092625920,4,[2,4,1],false) := mkSlice (w := 32) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_10 : SliceProp true s36_R s36_T (6124988951712235520,4,[2,4,1],false) := mkSlice (w := 40) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_11 : SliceProp true s36_R s36_T (4919056694140731392,4,[3,5,2],false) := mkSlice (w := 18) s36_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_12 : SliceProp true s36_R s36_T (1085102592571150095,7,[3,5,0,4,1],false) := mkSlice (w := 0) s36_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_13 : SliceProp true s36_R s36_T (868082074056920076,6,[3,5,0,4],false) := mkSlice (w := 2) s36_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_14 : SliceProp true s36_R s36_T (281470681808895,6,[0,2,3,5,1],false) := mkSlice (w := 0) s36_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_15 : SliceProp true s36_R s36_T (3377751260921868,4,[5,0,4],false) := mkSlice (w := 2) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_16 : SliceProp true s36_R s36_T (4222189075169280,4,[0,4,1],false) := mkSlice (w := 32) s36_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_17 : SliceProp true s36_R s36_T (18374966859414961920,6,[0,2,4,5,1],false) := mkSlice (w := 8) s36_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_18 : SliceProp true s36_R s36_T (19140590478557252,4,[5,2,4],false) := mkSlice (w := 2) s36_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_19 : SliceProp true s36_R s36_T (12297829382473034410,6,[3,2,5,4,1],false) := mkSlice (w := 1) s36_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_20 : SliceProp true s36_R s36_T (4785147619639313,4,[2,4,5],false) := mkSlice (w := 0) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_21 : SliceProp true s36_R s36_T (14757395258967641292,7,[3,0,2,5,4],false) := mkSlice (w := 2) s36_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_22 : SliceProp true s36_R s36_T (3689348814741910323,7,[2,0,5,4,3],false) := mkSlice (w := 0) s36_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_23 : SliceProp true s36_R s36_T (71777214294589695,9,[5,2,0,4,1],false) := mkSlice (w := 0) s36_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_24 : SliceProp true s36_R s36_T (23925738098196565,6,[5,2,4,1],false) := mkSlice (w := 0) s36_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_25 : SliceProp true s36_R s36_T (18446462603027742720,7,[3,2,0,5,1],false) := mkSlice (w := 16) s36_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_26 : SliceProp true s36_R s36_T (6148914691236517205,8,[3,5,2,4,1],false) := mkSlice (w := 0) s36_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_27 : SliceProp true s36_R s36_T (4294967295,6,[3,2,0,4,1],false) := mkSlice (w := 0) s36_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_28 : SliceProp true s36_R s36_T (57421771422302208,4,[0,2,4],false) := mkSlice (w := 34) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_29 : SliceProp true s36_R s36_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s36_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_30 : SliceProp true s36_R s36_T (14699973484109365248,4,[0,2,4],false) := mkSlice (w := 42) s36_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_s_31 : SliceProp true s36_R s36_T (1080880403243335680,4,[0,4,1],false) := mkSlice (w := 40) s36_B s5_B s5_L (by decide +kernel)
def s36_Z : List SliceD := [(4919131752989213764,6,[3,5,2,4],false),(1080863910820577280,4,[0,5,1],false),(864704322795998208,4,[0,4,5],false),(14699749187159851008,4,[0,2,5],false),(6124895494649937920,4,[2,5,1],false),(4899991162510656512,4,[2,4,5],false),(219043332147,4,[0,2,5],false),(17361641481138401520,6,[3,0,5,4,1],false),(868068828377776128,4,[3,5,0],false),(23925738092625920,4,[2,4,1],false),(6124988951712235520,4,[2,4,1],false),(4919056694140731392,4,[3,5,2],false),(1085102592571150095,7,[3,5,0,4,1],false),(868082074056920076,6,[3,5,0,4],false),(281470681808895,6,[0,2,3,5,1],false),(3377751260921868,4,[5,0,4],false),(4222189075169280,4,[0,4,1],false),(18374966859414961920,6,[0,2,4,5,1],false),(19140590478557252,4,[5,2,4],false),(12297829382473034410,6,[3,2,5,4,1],false),(4785147619639313,4,[2,4,5],false),(14757395258967641292,7,[3,0,2,5,4],false),(3689348814741910323,7,[2,0,5,4,3],false),(71777214294589695,9,[5,2,0,4,1],false),(23925738098196565,6,[5,2,4,1],false),(18446462603027742720,7,[3,2,0,5,1],false),(6148914691236517205,8,[3,5,2,4,1],false),(4294967295,6,[3,2,0,4,1],false),(57421771422302208,4,[0,2,4],false),(13107,4,[0,2,3],false),(14699973484109365248,4,[0,2,4],false),(1080880403243335680,4,[0,4,1],false)]
theorem s36_Z_ok : ∀ s ∈ s36_Z, SliceProp true s36_R s36_T s := by
  intro s hs
  unfold s36_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s36_s_31
  exact absurd hs (by simp)
def s36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,0,2)]),(2,[(0,1,2)]),(3,[(1,0,1)]),(1,[]),(4,[]),(5,[(0,1,2)]),(6,[]),(7,[(1,1,3)]),(8,[]),(9,[]),(10,[]),(11,[]),(5,[]),(12,[]),(13,[(0,1,3)]),(14,[]),(15,[(0,0,2)]),(16,[]),(7,[]),(17,[]),(2,[]),(18,[]),(16,[(0,0,2)]),(10,[(0,0,2)]),(4,[(0,0,2)]),(19,[]),(20,[]),(19,[(1,0,2)]),(7,[(1,0,2)]),(3,[]),(13,[]),(19,[(0,2,3)]),(21,[]),(22,[]),(15,[]),(7,[(2,0,2)]),(8,[(1,0,1)]),(23,[]),(24,[]),(25,[]),(26,[(1,0,1),(0,5,2)]),(2,[(2,1,2)]),(5,[(2,1,2)]),(27,[]),(25,[(2,0,3)]),(8,[(2,0,1)]),(26,[]),(7,[(1,1,2)]),(0,[(2,1,2)]),(13,[(3,1,2)]),(0,[(3,1,2)]),(28,[]),(29,[]),(23,[(1,1,2),(0,5,4)]),(0,[(0,1,2)]),(13,[(0,1,2)]),(19,[(1,1,2)]),(30,[]),(0,[(0,1,3)]),(23,[(1,1,2),(0,5,0)]),(26,[(0,1,3),(3,5,2)]),(19,[(2,2,3)]),(23,[(1,1,2),(2,5,3)]),(31,[]),(23,[(2,0,3),(1,1,2)]),(26,[(0,1,3),(1,5,2)]),(16,[(0,1,2)]),(9,[(0,1,2)]),(23,[(2,0,3),(1,0,1)]),(23,[(1,1,2),(1,2,3)]),(26,[(0,2,4)]),(23,[(1,1,2),(2,5,4)]),(26,[(0,1,2)]),(26,[(0,2,3)]),(23,[(1,1,2),(0,5,3)]),(26,[(0,1,3)]),(23,[(0,0,3),(1,1,2)]),(23,[(2,0,3)]),(23,[(1,1,2)]),(23,[(1,2,3),(0,5,4)]),(23,[(1,2,3),(2,5,4)]),(23,[(1,2,3),(2,5,1)]),(23,[(1,2,3),(0,0,3)]),(23,[(3,2,3),(1,5,1)]),(23,[(1,1,3)]),(23,[(0,1,4),(1,5,2)]),(26,[(1,0,1)]),(23,[(2,1,4),(0,3,4)]),(23,[(0,3,4),(1,5,1)]),(23,[(3,3,4),(1,5,1)]),(23,[(2,0,4)]),(23,[(3,0,4),(1,5,3)]),(23,[(3,0,4),(3,5,3)]),(23,[(0,0,4)]),(23,[(0,1,3),(1,5,2)]),(23,[(0,1,3),(1,5,0)]),(23,[(1,0,1),(0,5,3)]),(23,[(0,1,3),(3,5,0)]),(23,[(1,1,3),(2,5,2)]),(23,[(1,1,3),(0,5,4)]),(23,[(1,1,3),(2,5,4)]),(23,[(2,1,3),(1,5,2)]),(23,[(3,1,3),(1,5,2)]),(23,[(0,0,1),(1,5,2)]),(23,[(2,0,1)]),(23,[(1,0,1),(0,5,4)]),(23,[(1,0,1),(2,5,4)]),(23,[(1,0,1),(2,5,3)]),(23,[(0,0,1)]),(23,[(3,0,4)]),(23,[(1,0,4)]),(23,[(3,0,1)]),(23,[(1,0,1)]),(23,[(3,0,3)]),(23,[(0,0,3)]),(23,[(1,0,3)]),(23,[(0,0,3),(1,5,2)]),(23,[(0,0,3),(1,5,1)]),(23,[(2,0,3),(1,5,2)]),(23,[(2,0,3),(1,5,4)]),(23,[(2,0,3),(3,5,4)]),(23,[(2,0,3),(1,5,1)]),(23,[(1,2,4)]),(23,[(3,2,4)]),(23,[(2,1,2)]),(23,[(1,2,3)]),(23,[(3,2,3)]),(23,[(1,0,2)]),(23,[(2,0,2)]),(23,[(0,1,4)]),(23,[(1,1,4)]),(23,[(3,1,4)]),(23,[(2,1,4)]),(26,[(0,3,4)]),(23,[(0,3,4)]),(23,[(1,3,4)]),(23,[(3,3,4)]),(23,[(2,3,4)]),(23,[(0,1,3)]),(23,[(3,1,3)]),(23,[(2,1,3)]),(26,[(3,2,3)]),(26,[(2,1,2)])]
def s36_t : Tabs := (s36_C.map (mkCut true s36_Z),[],[[]],[5,9,11,12,14,15,20,21,25,27,28,30,31,33,35,36,38,39,41,43,44,46,47,48,49,50,56,57,58,60],[1,3,4,6,7,8,10,16,17,18,19,22,23,24,26,32,34,40,42,51,54,55,59,62,63])
set_option maxHeartbeats 0 in
theorem s36_tp : TabsP true s36_R s36_T s36_t := mkTabsP (cutsGood s36_Z_ok (by decide +kernel)) (by decide +kernel)
def s36_PM : List Nat := [32,512,2048,4096,16384,32768,1048576,2097152,33554432,134217728,268435456,1073741824,2147483648,8589934592,34359738368,68719476736,274877906944,549755813888,2199023255552,8796093022208,17592186044416,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,72057594037927936,144115188075855872,288230376151711744,1152921504606846976]
def s36_QM : List Nat := [2,8,16,64,128,256,1024,65536,131072,262144,524288,4194304,8388608,16777216,67108864,4294967296,17179869184,1099511627776,4398046511104,2251799813685248,18014398509481984,36028797018963968,576460752303423488,4611686018427387904,9223372036854775808]
def s36_C16 := toC16 s36_t.cuts
def s36_K16 := toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg : DagCfg true s36_R s36_T s36_E s36_t 144 144 33554431 30 25 33554432 (ofL [1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,36028798092705824,35184373137408,34359739392,1125899940397057,1099511660544,32]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1073741823]) s36_PM s36_QM s36_C16 s36_K16 := mkDagCfg s36_B s36_tp (by decide +kernel)
def s36_P : List (List Nat) := [[5,10,13,44,19,16,27,40,14,12,33,31,34,0,20,26],[7,47,9,22,21,39,53,38,30,35,52,4,11,18,29,24],[76,32,25,28,115,87,60,79,54,61,147,148,150,152,160,161],[163,167,175,55,59,114,144,146,149,151,164,166,169,45,78,376],[2,145,153,154,159,162,165,168,171,172,173,177,179,64,8,15],[36,156,158,170,176,183,185,186,188,58,200,202,204,206,208,211],[238,242,248,269,85,105,155,157,174,187,191,194,196,203,205,207],[210,214,216,218,219,220,233,234,236,237,239,243,246,263,266,268],[270,275,283,97,328,113,6,41,178,180,182,189,190,192,193,197],[199,201,212,213,215,222,228,231,232,235,240,241,244,247,255,256],[257,258,265,267,271,272,277,278,280,284,285,287,289,298,309,312],[358,140,1,23,46,49,184,195,198,209,217,63,221,224,225,226],[227,229,230,66,249,250,251,254,259,260,261,264,273,274,276,279],[281,282,286,288,290,297,299,303,310,91,314,94,321,322,325,329],[331,335,341,342,343,348,353,375,377,382,129,48,51,181,57,223],[65,245,252,253,67,68,262,71,72,73,77,291,292,294,300,302],[305,307,311,315,316,317,318,319,323,326,327]]
def s36_d_4 : List (List Nat) := [[w1,w2,w108,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_4 : LevelN true s36_T 4 s36_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s36_P 0 []) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide +kernel)
def s36_x_4 := toC16 s36_d_4
theorem s36_n_4 : 1 = s36_d_4.length := rfl
def s36_d_5 : List (List Nat) := [[w139,w7,w5,w3,w93,w4],[w1,w9,w0,w3,w55,w4],[w1,w9,w0,w11,w8,w3],[w17,w1,w9,w0,w11,w3],[w1,w9,w0,w109,w3,w4],[w239,w1,w0,w5,w3,w4],[w10,w1,w0,w18,w8,w6],[w10,w1,w0,w11,w8,w3],[w17,w10,w1,w0,w11,w3],[w1,w2,w0,w18,w55,w4],[w1,w2,w0,w16,w3,w55],[w1,w240,w0,w3,w55,w4],[w1,w2,w0,w18,w11,w8],[w1,w2,w0,w3,w94,w110],[w25,w1,w2,w0,w140,w4],[w25,w1,w2,w0,w8,w110],[w1,w2,w0,w16,w3,w140],[w141,w1,w2,w0,w11,w8],[w142,w1,w2,w0,w3,w4],[w2,w0,w11,w8,w3,w24],[w1,w2,w11,w8,w3,w13],[w1,w2,w0,w8,w3,w241],[w142,w1,w2,w0,w8,w3],[w37,w1,w2,w7,w3,w13],[w1,w2,w0,w108,w8,w3],[w2,w0,w143,w3,w24,w4],[w1,w2,w143,w3,w13,w4],[w26,w1,w2,w0,w3,w110],[w1,w2,w0,w108,w3,w4],[w37,w1,w2,w144,w3,w13]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_5 : LevelN true s36_T 5 s36_d_5 := levelStep_fast (nl := 1) (nx := s36_x_4) (decHints s36_P 13 [13889946634876845867,852782094060817408]) s36_cfg s36_l_4 s36_n_4 rfl (by decide +kernel)
def s36_x_5 := toC16 s36_d_5
theorem s36_n_5 : 30 = s36_d_5.length := rfl
def s36_d_6_0 : List (List Nat) := [[w2,w7,w5,w3,w93,w4],[w2,w7,w5,w8,w15,w13,w4],[w46,w2,w0,w7,w8,w15,w4],[w62,w2,w0,w7,w8,w15,w4],[w2,w0,w7,w5,w3,w145,w4],[w14,w82,w1,w2,w0,w3,w4],[w14,w63,w1,w2,w0,w3,w4],[w27,w63,w1,w2,w0,w5,w3],[w1,w9,w2,w0,w3,w4,w64],[w1,w9,w2,w0,w11,w3,w4],[w14,w82,w1,w9,w0,w3,w4],[w25,w82,w1,w9,w0,w5,w4],[w1,w9,w0,w7,w242,w3,w4],[w14,w63,w1,w9,w0,w3,w4],[w27,w63,w1,w9,w0,w5,w3],[w1,w9,w0,w3,w4,w64],[w111,w1,w9,w0,w3,w4],[w14,w1,w9,w0,w8,w3,w4],[w62,w25,w1,w9,w0,w3,w4],[w25,w1,w9,w0,w5,w8,w4],[w27,w1,w9,w0,w5,w8,w3],[w1,w9,w0,w11,w3,w4,w6],[w1,w9,w0,w11,w3,w4],[w1,w9,w0,w7,w8,w3,w6],[w17,w1,w9,w0,w7,w3,w6],[w26,w1,w9,w0,w5,w3,w4],[w1,w9,w0,w7,w3,w28,w4],[w1,w9,w0,w95,w5,w3,w4],[w1,w243,w0,w7,w5,w3,w4],[w1,w9,w0,w56,w5,w3,w4],[w1,w9,w0,w7,w112,w3,w4],[w10,w1,w0,w113,w5,w3,w4],[w96,w10,w1,w0,w5,w3,w4],[w10,w1,w0,w18,w3,w4,w6],[w62,w10,w1,w0,w18,w3,w4],[w10,w1,w0,w18,w5,w8,w4],[w10,w1,w0,w16,w97,w3,w4],[w244,w10,w1,w0,w16,w3,w4],[w98,w10,w1,w0,w5,w3,w4],[w10,w1,w0,w16,w3,w4,w6],[w62,w10,w1,w0,w16,w3,w4],[w10,w1,w0,w16,w5,w8,w3],[w17,w10,w1,w0,w16,w5,w3],[w10,w1,w0,w11,w3,w4],[w10,w1,w0,w7,w8,w3,w6],[w17,w10,w1,w0,w7,w3,w6],[w26,w10,w1,w0,w5,w3,w4],[w10,w1,w0,w95,w5,w3,w4],[w1,w23,w2,w0,w11,w3,w4],[w245,w1,w2,w0,w5,w3,w4],[w1,w2,w7,w5,w3,w146,w4],[w1,w246,w2,w0,w5,w3,w4],[w1,w2,w247,w0,w7,w3,w4],[w1,w40,w2,w0,w11,w3,w4],[w147,w1,w2,w0,w5,w3,w4],[w2,w0,w7,w5,w30,w148,w4],[w1,w2,w0,w5,w30,w248,w4],[w147,w1,w2,w0,w5,w30,w4],[w1,w2,w0,w18,w3,w4,w64],[w1,w2,w0,w16,w3,w64],[w14,w1,w2,w0,w113,w3,w4],[w14,w96,w1,w2,w0,w3,w4],[w14,w1,w2,w0,w18,w8,w4],[w14,w98,w1,w2,w0,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6_0 : LevelN true s36_T 6 s36_d_6_0 := levelStep_fast (nl := 30) (nx := s36_x_5) (decHints s36_P 252 [13236838774528783135,2391967307050982418,17298543408704929298,3175334536802996493,3004509778979001435,9162713254645111707,13025010585830738360,5439264297911591465,11188269442914818886,10131845781067146766,4333520831695603583,14248746556400166476,6967833676633066711,6592244708898711234,3101608855338071993,13240215524612955490,13742429862108451908,16346744720497332728,4333070607524149686,5912652034398915483,2799881465895967517,12951423008207798924,11185860434252161719,1970245335889644427,1423948013899422825,7544569150035438353,293316855567]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_d_6_1 : List (List Nat) := [[w14,w1,w2,w0,w16,w8,w3],[w1,w2,w0,w7,w3,w55,w4],[w26,w14,w1,w2,w0,w3,w4],[w1,w2,w0,w8,w3,w55,w4],[w1,w2,w0,w3,w55,w4],[w27,w96,w1,w2,w0,w5,w3],[w27,w1,w2,w0,w18,w5,w8],[w1,w2,w0,w18,w11,w3,w4],[w1,w2,w0,w18,w7,w8,w6],[w1,w2,w0,w83,w3,w94,w4],[w27,w1,w2,w0,w5,w3,w94],[w25,w98,w1,w2,w0,w5,w4],[w25,w1,w2,w0,w16,w5,w8],[w25,w1,w2,w0,w5,w149,w4],[w27,w25,w1,w2,w0,w5,w8],[w25,w1,w2,w0,w83,w8,w4],[w1,w2,w0,w83,w16,w8,w3],[w1,w2,w0,w5,w8,w249,w3],[w1,w2,w0,w11,w7,w8,w3],[w17,w1,w2,w0,w11,w7,w3],[w2,w0,w11,w114,w3,w4],[w1,w250,w2,w0,w11,w3,w4],[w251,w1,w2,w0,w11,w3,w4],[w1,w2,w0,w252,w11,w3,w4],[w141,w1,w2,w0,w11,w3,w4],[w1,w2,w0,w11,w8,w3,w4],[w1,w2,w0,w11,w8,w3],[w17,w1,w2,w0,w11,w3],[w26,w1,w2,w0,w3,w4,w6],[w2,w0,w7,w8,w3,w24,w6],[w1,w2,w7,w8,w3,w13,w6],[w1,w2,w0,w8,w3,w99,w6],[w26,w1,w2,w0,w8,w3,w6],[w37,w1,w2,w0,w7,w8,w3],[w2,w7,w5,w3,w24,w13,w4],[w84,w2,w7,w5,w3,w24,w4],[w2,w0,w7,w3,w24,w28,w4],[w46,w2,w0,w7,w3,w24,w4],[w1,w2,w7,w3,w13,w28,w4],[w46,w1,w2,w7,w3,w13,w4],[w1,w2,w0,w3,w99,w28,w4],[w46,w1,w2,w0,w3,w99,w4],[w26,w1,w2,w0,w83,w3,w4],[w26,w1,w2,w0,w3,w28,w4],[w26,w46,w1,w2,w0,w3,w4],[w253,w26,w1,w2,w0,w3,w4],[w254,w26,w1,w2,w0,w3,w4],[w62,w26,w1,w2,w0,w3,w4],[w1,w2,w0,w255,w7,w3,w4],[w1,w2,w0,w83,w56,w3,w4],[w1,w256,w0,w56,w5,w3,w4],[w1,w2,w0,w257,w56,w3,w4],[w62,w1,w2,w0,w56,w3,w4],[w1,w2,w0,w109,w7,w3,w4],[w1,w2,w0,w109,w3,w4],[w100,w1,w0,w8,w6],[w1,w139,w0,w5,w3,w93,w4],[w1,w2,w0,w150,w6],[w258,w1,w2,w0,w5,w30,w4],[w259,w1,w2,w0,w5,w30,w4],[w1,w2,w0,w38,w8,w6],[w2,w0,w38,w8,w6],[w1,w2,w0,w8,w151,w6],[w260,w1,w0,w5,w35,w152,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6_1 : LevelN true s36_T 6 s36_d_6_1 := levelStep_fast (nl := 30) (nx := s36_x_5) (decHints s36_P 380 [8141863878042288368,4308602462119180976,265777249685058288,892258919815334700,14050300377324068187,4886524965574084352,866414127010070720,1340714032392318460,3004112886885847585,865267451630361374,1852035167194498258,864780124499801025,14649928164399501324,1081075909349674752,1004320378158317819,12830174796441190562,3869536816502865932,18245687055158919261,1081157544629197677,7916020880368471808,6176781126251950171,6135509447009580469,2718684935211840347,13597309238882024213,1097536678262460659,10043242339835362493,13309839477242018763,4260643523904208051,2223439065463792283,12538236730980686683,14997253804557864027,6565709383230118827,866292408323072286,12817344619488149696,1250693380763087077,3340352569971071744,882242632771459840,6560618809220860928,4798467838839899,95420507]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_d_6_2 : List (List Nat) := [[w85,w1,w2,w0,w8,w3,w6],[w101,w1,w2,w0,w8,w3,w6],[w86,w1,w0,w8,w3,w13,w6],[w37,w1,w2,w0,w3,w13],[w37,w1,w261,w2,w0,w8,w3],[w262,w37,w1,w2,w0,w8,w3],[w37,w1,w263,w0,w8,w3],[w37,w1,w2,w0,w144,w8,w3],[w264,w37,w1,w2,w0,w8,w3],[w153,w1,w2,w0,w8,w6],[w153,w1,w2,w0,w6],[w154,w2,w0,w8,w6],[w84,w85,w1,w2,w5,w3,w4],[w85,w1,w2,w0,w3,w28,w4],[w46,w85,w1,w2,w0,w3,w4],[w101,w1,w2,w0,w3,w28,w4],[w46,w101,w1,w2,w0,w3,w4],[w86,w1,w0,w3,w13,w28,w4],[w46,w86,w1,w0,w3,w13,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_6_2 : LevelN true s36_T 6 s36_d_6_2 := levelStep_fast (nl := 30) (nx := s36_x_5) (decHints s36_P 112 [15806394398757885360,25627472602446207,13094637297348643949,12685532829136040133,13095817792010436021,6600013974081484221,410688549652519771,14246486534731357147,877739368044822720,13672283823639583500,15806468504800059589,2187375054695722976,1607878368932576]) s36_cfg s36_l_5 s36_n_5 rfl (by decide +kernel)
def s36_d_6 : List (List Nat) := (s36_d_6_0 ++ (s36_d_6_1 ++ s36_d_6_2))
theorem s36_l_6 : LevelN true s36_T 6 s36_d_6 := (LevelN_append s36_l_6_0 (LevelN_append s36_l_6_1 s36_l_6_2))
def s36_x_6 := toC16 s36_d_6
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_n_6 : 147 = s36_d_6.length := by decide +kernel
def s36_d_7_0 : List (List Nat) := [[w1,w2,w0,w265,w3,w4],[w1,w2,w0,w5,w266,w4],[w2,w7,w5,w3,w15,w4,w12],[w2,w0,w7,w5,w8,w15,w4],[w23,w2,w0,w7,w5,w3,w4,w21],[w34,w2,w0,w7,w5,w3,w4,w21],[w82,w1,w2,w0,w7,w5,w3,w4],[w63,w1,w2,w0,w7,w5,w3,w4],[w14,w1,w9,w2,w0,w3,w4],[w27,w1,w9,w2,w0,w5,w3,w4],[w1,w9,w2,w0,w7,w3,w4,w6],[w1,w9,w0,w7,w5,w3,w267,w4],[w82,w1,w9,w0,w7,w5,w3,w4],[w1,w9,w0,w7,w5,w3,w4,w268],[w63,w1,w9,w0,w7,w5,w3,w4],[w47,w1,w9,w7,w5,w3,w4],[w14,w1,w9,w0,w3,w4],[w25,w1,w9,w0,w5,w3,w4],[w27,w1,w9,w0,w5,w3,w4],[w1,w9,w0,w7,w3,w4,w6],[w1,w9,w0,w7,w5,w8,w3,w4],[w1,w9,w0,w7,w5,w3,w4,w65],[w17,w1,w9,w0,w7,w5,w3,w4],[w32,w1,w9,w0,w7,w5,w3,w4],[w1,w9,w0,w3,w4,w6],[w14,w10,w1,w0,w3,w4],[w10,w1,w0,w18,w5,w3,w4],[w10,w1,w0,w16,w5,w3,w4],[w10,w1,w0,w7,w3,w4,w6],[w10,w1,w0,w7,w5,w8,w3,w4],[w17,w10,w1,w0,w7,w5,w3,w4],[w10,w1,w0,w3,w4,w6],[w10,w1,w0,w5,w8,w3,w4],[w1,w23,w2,w7,w5,w3,w4,w12],[w14,w1,w23,w2,w0,w7,w3,w4],[w1,w23,w2,w0,w7,w3,w4,w6],[w1,w2,w0,w155,w7,w5,w3,w4],[w1,w2,w0,w155,w5,w3,w4],[w1,w2,w0,w7,w5,w3,w115,w4],[w34,w1,w2,w7,w5,w3,w4,w12]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_0 : LevelN true s36_T 7 s36_d_7_0 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 1014 [2189280613509608934,16149410314669399611,4308603212618473009,7054218534647128547,7356176877059433822,12731871755277114966,2241687266666418359,2168121142789310387,14524638475509424418,43138178667145142,13913791552152909327,7806907846196904134,13889312477785427052,12878407730239967503,5407430394101100722,15461342934397854827,2500705625079855453,17091678077651156907,12839026030924245819,13381934244225410234,7914520293113798212,2748926560259284321,12876549661496384294,13829732171515212385,2934300464079616433,8964744135035528738,4806102438270646619,12895415484380852916,5529096954354281291,4806101850396996651,3416683626683822772,1020922020033067964,13380723031778468875,4918125083530606521,15880225226131553147,1102299725058663522,16450412618315480361,9292751642250568881,5511365111395083462,3110609839312284540,4927542771707480859,10705307798750336201,6746664678895956729,12876549665632334521,5487183974792081585,16090029253916845010,13960952912789418544,10109733767678816756,14375362529954739867,14294955442187241464,14678840611947291843,4332480094209291459,3119700145845027794,1221701786722322796,13174860695821735348,13021195955601117876,14678574487372580274,10427080048699490548,8960922695063506756,13176519427492309339,7091962954206591849,7329145920706820962,11221734125636138683,11178668455160945499,2475778421225642843,4748122982482077371,16437658300150178334,2180458176511158449,10856386419084254795,5407577065231790777,7224531033770998091,2274880485686789666,15624861613899633904,12734159602777633464,804810285129454772,7242647968484438239,11060149516121550415,2283883011650113359,10025782274730537516,2461431106854893746,13668459102563240843,17454893308737352653,13310582624284238562,9069118300506731701,12897097641211729396,13776305630703505912,16767006947596418997,12837707048572586786,12865421507817943592,10027460881093397288,13743225442875850418,11594712825940614697,13372509682732210601,18114281610037955392,16860311501592564363,12878403433660129202,12990240877609438050,7616643328557983277,13288752917544548059,13288721840324829879,7681482514672031366,5526958790814493577,13165349603074192554,3437165017039275153,12877955445213098155,2]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_1 : List (List Nat) := [[w269,w1,w2,w0,w7,w5,w3,w4],[w1,w2,w0,w7,w156,w3,w4],[w157,w1,w2,w0,w7,w5,w3,w4],[w14,w1,w40,w2,w0,w7,w3,w4],[w1,w40,w2,w0,w7,w3,w4,w6],[w1,w2,w0,w158,w7,w5,w3,w4],[w1,w2,w0,w158,w5,w3,w4],[w1,w2,w0,w7,w5,w116,w4],[w1,w2,w0,w7,w5,w30,w3,w4],[w1,w2,w0,w7,w5,w30,w4],[w47,w1,w2,w18,w7,w5,w3,w4],[w1,w2,w0,w7,w3,w4,w64],[w111,w1,w2,w0,w7,w3,w4],[w14,w1,w2,w0,w18,w3,w4],[w14,w1,w2,w0,w16,w3,w4],[w14,w1,w2,w0,w7,w8,w3,w4],[w1,w2,w0,w3,w4,w64],[w111,w1,w2,w0,w3,w4],[w14,w1,w2,w0,w8,w3,w4],[w1,w2,w0,w113,w7,w5,w3,w4],[w96,w1,w2,w0,w7,w5,w3,w4],[w27,w1,w2,w0,w18,w5,w3,w4],[w1,w2,w0,w18,w7,w3,w4,w6],[w1,w2,w0,w18,w7,w5,w8,w4],[w32,w1,w2,w0,w18,w7,w5,w4],[w1,w2,w0,w7,w5,w3,w94,w4],[w25,w1,w2,w0,w16,w5,w3,w4],[w27,w25,w1,w2,w0,w5,w3,w4],[w25,w1,w2,w0,w7,w5,w8,w4],[w1,w2,w0,w270,w3,w4],[w1,w2,w0,w16,w7,w97,w3,w4],[w1,w2,w0,w7,w97,w3,w4],[w98,w1,w2,w0,w7,w5,w3,w4],[w1,w2,w0,w16,w7,w3,w4,w6],[w1,w2,w0,w16,w7,w5,w8,w3],[w17,w1,w2,w0,w16,w7,w5,w3],[w1,w2,w0,w97,w3,w4],[w271,w1,w2,w0,w3,w4],[w1,w2,w0,w5,w272,w4],[w1,w2,w0,w7,w5,w149,w3,w4],[w27,w1,w2,w0,w7,w5,w8,w3],[w27,w1,w2,w0,w5,w8,w3]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_1 : LevelN true s36_T 7 s36_d_7_1 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 904 [2013860117644228715,7977822374581989302,1973058340563043846,4261450221912744486,5452640001124599355,18281959964466759019,2253041938280964627,12942004116733568558,2620867463185431359,2045116609565210731,15716337961170024555,12760589366073022120,1489079005758075836,7377293553487557606,2191398787117856283,2168896181785191953,5892557375401577312,13149154550937343988,1973058661342639719,2189050577640317366,16237270999339484700,1851562298414143586,1103930368024710299,1306360229686222633,4545573835679739678,2067621835078053394,11181911396793508369,5630576788818233778,4299595140945797137,12325872427974197419,13009607080741495984,17527747047814638410,4256951388517675042,16481681229405559979,10044348510971742896,1462175963451967670,2031954955849437940,15802300597350361073,17303661359725214132,1297601919285599282,205804055058059794,13837786085919429138,16406896021563534864,135422452097486911,4252444092940696382,340783435729605088,5671417156742843232,6587758552752853004,12767524259401067389,18064664090221131444,17524620750472602381,1492017008178861445,2259413569242396767,5416831928965115904,12988996344373911387,6591937541509702651,9555431921688796025,12333177076088901503,17800741705034854768,17798383464009580435,6722563326758613272,12728855071463620425,16479204429528973796,16437612957887307329,2245521487317820345,2002607718453803954,13979782040395850524,3152826377195757089,1239017816446876604,12774274202107296435,13382797398780933365,5904520015314137802,1491249714038946865,13420651316174294848,6782914727090304068,16407143536801226299,16365520173364616737,2176290525101155249,4256996425975348016,2181401047218408206,2180275147248649698,16221475358328036939,4472608372828479057,1751818576692818405,264341902620128540,4558799599258397771,1662829986328978934,14034430023521580215,3019202]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_2 : List (List Nat) := [[w1,w2,w0,w273,w3,w4],[w1,w2,w0,w11,w7,w3,w4,w6],[w1,w2,w0,w11,w7,w3,w4],[w1,w2,w0,w11,w3,w4,w6],[w1,w2,w0,w11,w3,w4],[w274,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w7,w8,w3,w4,w6],[w1,w2,w0,w7,w8,w3,w6],[w17,w1,w2,w0,w7,w3,w6],[w2,w0,w7,w5,w8,w3,w24,w4],[w1,w2,w7,w5,w8,w3,w13,w4],[w84,w1,w2,w7,w5,w8,w3,w4],[w1,w2,w0,w5,w8,w3,w99,w4],[w26,w1,w2,w0,w7,w5,w3,w4],[w26,w1,w2,w0,w5,w8,w3,w4],[w26,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w7,w8,w3,w28,w4],[w1,w2,w0,w7,w3,w28,w4],[w1,w2,w0,w275,w7,w5,w3,w4],[w1,w2,w0,w95,w7,w5,w3,w4],[w1,w2,w0,w95,w5,w3,w4],[w1,w66,w0,w7,w5,w3,w4],[w1,w2,w0,w56,w7,w5,w3,w4],[w1,w2,w0,w56,w5,w3,w4],[w1,w2,w0,w7,w112,w3,w4],[w1,w2,w0,w5,w276,w4],[w1,w2,w0,w277,w3,w4],[w1,w2,w0,w5,w8,w3,w159,w4],[w1,w2,w0,w5,w3,w159,w4],[w43,w1,w2,w5,w8,w3,w13,w4],[w43,w1,w2,w5,w3,w13,w4],[w1,w117,w0,w5,w3,w4,w12],[w1,w117,w0,w3,w4,w6],[w100,w1,w0,w3,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_2 : LevelN true s36_T 7 s36_d_7_2 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 975 [3595193994048708171,4747671563081475102,16373904327908932510,3076716044207438257,3004634992440654626,3182932282836749467,4333520575806246690,12338493061094166063,17564350549276057515,13380946125652332360,12837987797319166649,12948379492051984937,3326384528007342890,10066904239693979,12837988592158573088,3125433212690181065,3175601520674773915,2778477544806748866,2388138294033459087,864861699529718939,14798547750744088987,882621911680535323,14461774349464561137,14108593672742419299,1360669870271937571,198381278482924065,15272765241729801051,414062056775550387,1026552437455999217,7879905944306453504,1084731029788023643,4553139275017940997,10317190051770136063,122050858204932,729829068035514625,14636944108908710942,6907215451198125488,5624537462117109168,17397178745256030043,17910643059138117483,2806111133295532896,6150645969730176303,10336598264222817077,9829976406920261657,10310411970476160363,13815057351771771898,1993435933729093111,17563120148511372984,8378761795178544072,874102084654329068,13328173684499667803,12889876842085199957,9363513710739495721,12846224368830177883,13453115419325572021,15057903008194718602,12761067770406330159,13596673731342244769,2167488460911063987,7384661380905284326,10816346364832016831,6944584056268865129,13288820952402204537,17486200513510714215,13373361682790133846,9707695508874290929,4268009181018951531,11090378327130076363,16292942780528440034,17508008631998337777,1411730202449558459,16221501733315783473,16527667358245971889,6782954568547638801,16407143536801226299,16365520173364616737,2176290525101155249,9867641558210980876,8897883309494154347,881521609754981483,6307422911771886892,8897780808614463829,3110657718134012757,4321349264698655412,1998220869331790715,13239370038881522105,8896223036586483947,434037603025254327,15811494141730620934,3316380899485296134,7376933976790802107,2489121200130895499,12865421507817943691,10027460881093372089,11235106690027366578,16151315295068396523,244006434]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_3 : List (List Nat) := [[w100,w1,w0,w5,w8,w4],[w1,w2,w0,w5,w30,w15,w4],[w1,w2,w0,w5,w3,w278,w4],[w1,w57,w0,w5,w3,w15,w4],[w1,w2,w0,w5,w35,w15,w4],[w1,w2,w0,w5,w3,w93,w4],[w1,w2,w0,w8,w15,w4,w6],[w1,w2,w0,w8,w15,w6],[w1,w2,w0,w3,w160,w6],[w161,w1,w2,w0,w3,w6],[w1,w2,w0,w5,w8,w15,w13,w4],[w1,w2,w0,w8,w15,w28,w4],[w1,w2,w0,w3,w279,w4],[w1,w2,w0,w280,w3,w4],[w1,w2,w0,w281,w3,w4],[w36,w1,w2,w0,w8,w6],[w36,w1,w66,w0,w5,w4],[w118,w1,w23,w2,w0,w5,w3,w4],[w1,w2,w0,w162,w5,w3,w4,w21],[w1,w2,w0,w5,w3,w145,w4],[w34,w118,w1,w2,w0,w5,w3,w4],[w1,w119,w0,w5,w3,w4,w21],[w1,w2,w0,w5,w3,w282,w4],[w1,w2,w0,w8,w3,w21,w6],[w1,w66,w0,w5,w3,w4,w21],[w1,w2,w102,w0,w3,w4,w6],[w2,w102,w0,w3,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_3 : LevelN true s36_T 7 s36_d_7_3 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 811 [18128599325429183209,18003697648819091963,13375005419055470913,17849366245480725397,6628027596642417473,18424232333262184944,7739356206404950820,10816346364831946091,8527022626086419451,6248018145617451287,9901896174269075942,7040836768630617220,13234523592174824219,1973058668324396647,16591458990789714358,6248376675903890961,13813076299779389013,12889714541630618439,8897800825986751447,5235357719681081115,4689299117173734216,898616633125530433,12743780010239376048,13479760771821934015,77370575701082113,13670041013929771264,2661868439142251957,16144285020922950112,135954604219105302,3882136078355716894,230211553242243102,3571425260986670,16149586854180806859,877240628283502671,25702206666706033,16163507367376449627,16365583646239752209,4259844372515479073,4268038271485993758,2178438521982499787,2184777647393747429,16407144636849828323,13106071210598579379,2178367975656923619,2175776411046785506,10512311699280444987,16147058720459410947,16551256801426671038,2203358043374824961,13526474550235009510,11652098348496087991,7377129609423273755,11653657318548484971,11916590358089910344,1957969742579571621,13122288010494610420,8753078341708548961,11653507599486757990,14644522124640963099,14369697200677765179,12710002792424254210,3175332456839583167,11237853334855680771,1973058648945145446,10513147125112485814,13158144175631644567,7091962954206591854,13452787185836865122,12949597235315763386,11197755954648800035,2748926567846666790,13503399973666534950,11235245131632372662,6600908074170162155,11178668454080920411,1638]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_4 : List (List Nat) := [[w1,w2,w0,w283,w3,w4],[w1,w2,w0,w284,w3,w4],[w285,w1,w2,w0,w5,w3,w4],[w1,w23,w0,w5,w3,w4,w120],[w1,w2,w0,w3,w120,w6],[w1,w2,w0,w5,w150,w4],[w1,w2,w0,w286,w3,w4],[w1,w2,w163,w0,w3,w6],[w1,w2,w0,w5,w3,w287,w4],[w1,w2,w0,w288,w3,w4],[w121,w1,w23,w2,w0,w5,w3,w4],[w1,w2,w0,w8,w81,w6],[w1,w2,w0,w3,w164,w6],[w165,w1,w2,w0,w3,w6],[w1,w2,w0,w3,w289,w4],[w1,w166,w2,w0,w5,w3,w4,w12],[w1,w2,w0,w3,w167,w6],[w1,w2,w0,w3,w290,w4],[w1,w2,w0,w3,w115,w6],[w1,w2,w0,w5,w3,w146,w4],[w34,w121,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w291,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_4 : LevelN true s36_T 7 s36_d_7_4 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 807 [16367811807007875814,2175909742544839265,14645208039127260731,10025831571199347515,12834751561317082034,16396243613848931112,12962399741521552305,5425547953559090108,14664197265991277419,16823943365766363963,11069771630735900085,15790097140974479867,12292434142928501723,2932559287851036299,2932451054675604107,2932162813474222731,13384331453344653963,8570731706818894270,11292979143684006625,1808510061049385262,1806477338927937915,2167327763007348249,10025831579820889967,12834751561317082034,16396243613848931112,12962399741521552305,16365671057744245692,2932559314282031281,2932559314274890379,12913428594963296907,12819881347673341624,13428356669532189878,13351000911826889121,13672283827336363189,10788823319065613749,2746697857722907303,7089197643752137510,4259897174843399730,12939373050364414782,359733067832314769,12690681053198704219,16768273994059836933,10024505393837935394,10027460881093372082,2441828445668975075,10055186797564125982,4468099870341892898,3353997696742165297,2932559314282031282,12837707047932471474,12839352961530366760,2441828662399634216,3594920004550177419,2178368044386082846,17563110269888213475,16606375677309240891,434041037028460034,1591459930753953206,7927230354709939718,7089336714966491339,2748926567713465266,16365583095977680443,4308602593605706673,27028220652436427,30881825792483811,2176048274537175814,4567549286033535456,13021794069514794928,5235357719848923623,13041293380212738888,1275003036795292239,4262852960284134171,12865414020038036254,4259904637028656056,4308605892140589086,12916571083]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_5 : List (List Nat) := [[w54,w1,w2,w0,w8,w6],[w292,w1,w0,w5,w3,w4],[w1,w2,w0,w116,w4,w6],[w1,w2,w0,w5,w30,w45,w4],[w1,w2,w0,w5,w30,w148,w4],[w1,w2,w0,w5,w30,w293,w4],[w1,w2,w0,w30,w4,w6],[w1,w2,w0,w5,w3,w294,w4],[w1,w2,w0,w38,w3,w4,w6],[w1,w2,w0,w38,w5,w8,w4],[w32,w1,w2,w0,w38,w5,w4],[w295,w0,w38,w5,w3,w4],[w2,w0,w38,w3,w4,w6],[w2,w0,w38,w5,w8,w4],[w32,w2,w0,w38,w5,w4],[w1,w2,w0,w296,w3,w4],[w1,w2,w41,w0,w8,w6],[w1,w119,w0,w3,w4,w6],[w168,w1,w0,w3,w4,w6],[w1,w2,w0,w3,w169,w6],[w170,w1,w2,w0,w3,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_5 : LevelN true s36_T 7 s36_d_7_5 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 837 [16551256788548515248,12817344986196848834,866115020441104389,13669240371158910384,15780854086449890533,2746645046955301723,13682694238022228834,433161943866567136,7905512818836112902,434058697839216347,1987936705746952494,10832715092896485817,6886456525535949254,13122189374094988645,3816729351164763489,2263499825739076070,17950100949372006255,14275396336673487681,3344223695225076657,7016913958323970401,1253608575091530593,6610082877983349526,7378551346248266465,13428357059144534891,14648037604509591969,1971199343238826811,698316360399815096,13478062988922368155,3006353462536135136,3536181929360165552,12817320387276944304,3183054669488020238,12820536361855178107,1535733346296318357,10274124396905563473,651145610446170453,1155017078134774713,16950998533124373249,3340399318378716059,11235245131681226251,6583026099431381995,13518432704294247291,11235074363741674475,11235332083254270955,11235245131625982720,2214463698877743339,589896077262127259,13380195158833781595,13094134233581465838,12818787547221803511,12882461829966968757,8915855394966320567,4490629452750805947,13065476573216050779,10932905462002596247,6149577981746985339,8905791003032009083,10932410560942770555,13091970382715422649,6782627041474097643,16407143536801226299,16365520173364616737,3728052176102417329,4969071668857155614,864902296344473435,12685766802531878320,2163334968344510469,890405458434346587,434041037028459238,7905512821342713350,13518604981649147611,10027460483317394400,2932559314282031282,12865421507817943691,13384330718905273128,1047964477726534078,2162270644339620320,16149400155079967203,16225910020212006449,16000357093593001477,803217115]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_6 : List (List Nat) := [[w1,w2,w0,w3,w297,w4],[w1,w171,w2,w0,w5,w8,w4],[w1,w2,w0,w3,w172,w6],[w1,w2,w0,w3,w298,w4],[w1,w2,w0,w3,w173,w6],[w67,w1,w2,w0,w8,w6],[w1,w2,w0,w5,w8,w151,w4],[w67,w1,w2,w0,w5,w8,w24,w4],[w1,w2,w0,w299,w3,w4],[w1,w2,w0,w300,w3,w4],[w1,w2,w0,w87,w3,w4,w6],[w2,w87,w5,w3,w4,w12],[w2,w0,w87,w3,w4,w6],[w301,w1,w2,w5,w3,w4],[w1,w57,w0,w5,w35,w4],[w48,w1,w57,w0,w5,w3,w4],[w48,w1,w57,w0,w5,w4],[w1,w57,w0,w3,w4,w6],[w58,w1,w0,w5,w35,w3,w4],[w58,w1,w0,w5,w35,w4],[w48,w58,w1,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_6 : LevelN true s36_T 7 s36_d_7_6 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 573 [16408269436708174306,4259897151550660145,13597419179961606942,10577104567661074291,3173227500596647321,17199299618043772928,3315178594596101633,13394491442827223059,2175770465318875619,16365583096783024608,11386151763073807281,2175766518394913251,16154445062940276192,17295426622810096433,13670040831997763668,16166528534584361445,13085590620561481970,8096158195094920791,12818403563657784382,2178368113095889379,13597462087497298405,2441995405740981427,3594468691852518174,4484211053539769118,16938884698942946251,12806851125346769329,12328804689685585467,12370039831629347505,2224973040765872915,4303109985746886155,16221457751316226334,16977422271774427267,12761426611599567771,4160967334403096254,12818122755535924030,12761428635378364697,12817559047571944249,16221415133656102843,16248479350688259637,16551257625768042049,1972883117498965521,6995791458038647563,8897981664067629380,18121354034543715579,1289258824277823972,1591480298415449182,11200371004269794838,11175143809486644662,7376357114888559547,3103737994125409190,10027461262851486433,5035464947073826322,2170655579464392990,5037766676610683620,16802444127303756062,65101382]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_7 : List (List Nat) := [[w58,w1,w0,w3,w4,w6],[w58,w1,w0,w5,w8,w3,w4],[w1,w2,w0,w8,w3,w12,w6],[w1,w2,w0,w35,w4,w6],[w48,w1,w2,w0,w4,w6],[w1,w66,w0,w5,w3,w4,w12],[w1,w2,w0,w5,w302,w3,w4],[w48,w1,w2,w0,w5,w35,w4],[w1,w2,w0,w5,w35,w152,w4],[w303,w1,w2,w0,w3,w4],[w304,w2,w0,w3,w4,w6],[w1,w2,w305,w3,w4,w6],[w1,w2,w306,w3,w4,w6],[w1,w2,w0,w307,w4,w6],[w1,w2,w0,w308,w4,w6],[w1,w2,w0,w114,w3,w4,w6],[w2,w0,w114,w3,w4,w6],[w309,w2,w0,w3,w4,w6],[w1,w310,w0,w3,w4,w6],[w311,w1,w0,w3,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_7 : LevelN true s36_T 7 s36_d_7_7 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 771 [10027460881093373579,2489127966355917602,2932559314282029707,16256846334821708427,16767431506652118561,13373768477520275872,10025508150304836416,3355482829950101681,6561457895014261137,14681369588951750065,6056762267464176432,1153221675593347419,2187618416496149502,12780014780960085425,15786521907934490139,85007509349327134,12391367864818842303,8904101468116319099,18121084149270295353,7715083114887231323,13410518040354450251,13237350923186633633,1382908261769720631,12817582607231883332,4976851705147572711,4932701063610470801,6563734159214253121,16552155063604548383,13005264974781986737,1144955411084075335,2164510540298074896,2748926553887736289,2748926567714072102,4259861951816607270,2514762737846050846,2746697857777411622,16149410348832007718,7125736810591493649,2748926567846700603,1594944996591935035,4259861952353477218,2514762737846050846,2746697857777411622,2178376789991228966,16407704287886316000,2748926567792393058,2748926567846394662,2178367906887121702,3004712646099579872,3323974421838738155,13453299606047826587,4231891741334117043,2377947550125403215,11180663929299477227,2493845402037105154,3366917780314718443,3175367642324966174,54264994923765659,16009943392802832577,16221404985422913083,7183573712610911153,16407284567161070126,16407284567161070177,4268851574247333377,2932559289420854830,2932375188373287563,10027460881093372082,280263182256300978,255738133310]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_8 : List (List Nat) := [[w1,w2,w0,w312,w4,w6],[w313,w1,w2,w0,w4,w6],[w1,w2,w0,w3,w24,w4,w6],[w1,w2,w0,w3,w13,w4,w6],[w1,w2,w0,w8,w6,w65],[w17,w1,w2,w0,w8,w6],[w1,w2,w0,w8,w3,w24,w6],[w1,w2,w0,w8,w3,w13,w6],[w37,w1,w2,w0,w8,w3,w6],[w37,w1,w2,w0,w8,w3],[w1,w2,w0,w8,w6,w174],[w175,w1,w2,w0,w8,w6],[w17,w1,w2,w0,w176,w6],[w17,w177,w1,w2,w0,w6],[w1,w178,w0,w3,w4,w6],[w1,w66,w0,w3,w4,w6],[w154,w2,w0,w3,w4,w6],[w1,w314,w0,w3,w4,w6],[w1,w315,w0,w3,w4,w6],[w1,w2,w0,w5,w3,w24,w13,w4],[w84,w1,w2,w0,w5,w3,w24,w4],[w85,w1,w2,w0,w5,w8,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_8 : LevelN true s36_T 7 s36_d_7_8 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 728 [16149410864156622306,1361129287557258769,13394301482619494971,16407142437448720867,135952451427646226,12956488035130368003,12336256832928154574,881582971674442416,13526098979614047403,6609977149418596539,12757585247984638732,3513339165125120027,3882203143793258691,2179097621119361054,2165020721531434720,6562028199512059955,72372059466941921,3595475453662527745,1382886637403373854,6565688618992793008,17347934325289713715,1432197665200737523,4541230141261434369,11488219985708424975,6560634541994884530,17348723614337993779,6560619582075067236,13095823067035992076,12707801359156635069,12697254505885138997,410685237600716213,148337317072601100,6582867852673418672,14803131798567369839,411428596492218416,135965609753423963,410358829302161648,12912775552342274139,16166571753864168885,136723951974199375,14042323745446288238,7633700255754563072,891156046388983008,424939390818278144,16225912773284879134,2187586140666801669,6778445659773087712,6777272840664186848,16368529156431031947,10027460880990152881,3594025509544933554,12912350302940815902,2175245218706632296,12709165687947789830,2162259082923613757,4313927494056215011,12817559007937552926,5637149967510405603,10027460880996283313,10025728727390562482,2932559314282031282,11235245129529340555,3341926774211477986,7088771779014975584,15808239425239309154,13384620795488267702,7130999219399172619,13288795752686269625,10729535862506548116,17843251821314144363,166]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7_9 : List (List Nat) := [[w1,w2,w0,w3,w24,w28,w4],[w101,w1,w2,w0,w5,w8,w3,w4],[w86,w1,w0,w5,w8,w3,w13,w4],[w86,w1,w0,w5,w8,w3,w4],[w1,w2,w0,w3,w13,w28,w4],[w1,w316,w2,w0,w5,w8,w3,w4],[w317,w1,w2,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_7_9 : LevelN true s36_T 7 s36_d_7_9 := levelStep_fast (nl := 147) (nx := s36_x_6) (decHints s36_P 178 [6571596411456386480,16570706444129346994,7748360962616015617,1871420501756169077,3024623550011308891,10570768190296120075,10058706253178837291,6583016407566067122,5734686414564219867,2514610027121025217,6581255238887928411,1419678078357287771,17025489057352037347,13335599189173811029,6680339379763605,16359617124696137329,80564554584266673,516880]) s36_cfg s36_l_6 s36_n_6 rfl (by decide +kernel)
def s36_d_7 : List (List Nat) := (((s36_d_7_0 ++ s36_d_7_1) ++ (s36_d_7_2 ++ (s36_d_7_3 ++ s36_d_7_4))) ++ ((s36_d_7_5 ++ s36_d_7_6) ++ (s36_d_7_7 ++ (s36_d_7_8 ++ s36_d_7_9))))
theorem s36_l_7 : LevelN true s36_T 7 s36_d_7 := (LevelN_append (LevelN_append (LevelN_append s36_l_7_0 s36_l_7_1) (LevelN_append s36_l_7_2 (LevelN_append s36_l_7_3 s36_l_7_4))) (LevelN_append (LevelN_append s36_l_7_5 s36_l_7_6) (LevelN_append s36_l_7_7 (LevelN_append s36_l_7_8 s36_l_7_9))))
def s36_x_7 := toC16 s36_d_7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_n_7 : 256 = s36_d_7.length := by decide +kernel
def s36_d_8_0 : List (List Nat) := [[w1,w2,w132,w0,w5,w3,w4],[w1,w2,w318,w0,w5,w3,w4],[w319,w1,w2,w0,w5,w3,w4],[w1,w2,w31,w0,w3,w4,w6],[w1,w2,w31,w0,w5,w8,w3,w4],[w92,w1,w2,w0,w5,w3,w4,w12],[w92,w1,w2,w0,w3,w4,w6],[w2,w0,w7,w5,w3,w15,w4],[w2,w0,w7,w5,w3,w4,w21],[w1,w9,w2,w0,w7,w5,w3,w4],[w1,w9,w0,w7,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_0 : LevelN true s36_T 8 s36_d_8_0 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 914 [3106124107287012026,13450564328740301675,828855913840093862,12444918376026560558,16545674404702803370,3107098799570269793,3106124107286784875,16891782460456173822,3732138486619222031,3836148460465405243,3595735125446702903,3106123763694644094,13261880907058031211,14655757978736952032,16888768423062365782,71686932734849716,13337716399110790667,3076563442978204346,12874430906632416155,13118610929965247274,10045479678723394408,13381928120874657974,12926046739076331048,4279467147245852200,3004216209304367755,12330328955039767326,5434520300831369486,8905790859688129001,11987292044267161881,806587804098729381,12851912937760820091,6619124878067545530,13261711878927870224,4303109985746911408,4734044255550550801,12731973062274132763,11653656748634846390,3076258759696235019,12734237018059813547,13125945305552593504,7100776009497454779,7185689346074618035,3078969466729696059,12874430906632942251,13153722268275354410,10045479678723394408,12818013173745123483,12748197279541822901,13021228903290811063,13342761321934009522,3110662753853608631,8875322779099671371,10933246623895939883,5441672953404372921,5452467698753305419,5427370493261622046,2182931594905093304,5452534562226354603,12710299418704784283,16480845301998399718,12876568357364871873,13453574476024558770,12881066596840419778,3110662616411482898,3327222370538294891,13022174040053432801,5418926267156445876,5441672953404371742,12334262830373128883,14534447182720446764,9360370854505136402,796622041615087627,804749182614842155,9418200322587437899,13414863778891066155,13751202827800852074,1964048698718610096,3126261388804492843,7208926770612626102,17634769329623753798,12877115914218173552,16191200082332397744,3119811410158465714,13020668195435662155,4479749069657076404,7795561765129891434,5602676126387451679,5264438876293870603,12989575240853866052,1100087446597354565,14293823156389700682,1917615672909261]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_1 : List (List Nat) := [[w1,w9,w0,w5,w3,w4],[w10,w1,w0,w7,w5,w3,w4],[w10,w1,w0,w5,w3,w4],[w1,w23,w2,w0,w7,w5,w3,w4],[w34,w1,w2,w0,w7,w5,w3,w4],[w1,w40,w2,w0,w7,w5,w3,w4],[w59,w1,w2,w0,w7,w5,w3,w4],[w1,w2,w7,w5,w3,w4,w12],[w47,w1,w2,w7,w5,w3,w4],[w14,w1,w2,w0,w7,w3,w4],[w14,w1,w2,w0,w3,w4],[w1,w2,w0,w18,w7,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_1 : LevelN true s36_T 8 s36_d_8_1 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 857 [13020663754254925339,13020668152310314162,12973534276495717554,13140206337276513088,13500590863353371749,1144672645148293979,13020665944663568560,12962121357926380258,12988628390881476784,2252997246841052152,18105681129901737032,10079322645552335684,3452744892190502335,12865421539318555312,18129556056304221480,3128642105965196985,13117625666129038126,13126600017965716146,13122231520288880258,7398175457798734945,2173843986528807851,13126764459112642075,820414577612907186,6258716293740933151,13119543990481040759,13144717770565036902,13122231520288880258,3170058468767515745,17651320164197295787,10570711434475023915,13122097520831048571,820467356176882593,6302049219517659679,13126703602116328379,12875989120961394356,9418763139400018784,7040845338555138230,7692072844346530628,13976524157650121206,11652530902252858155,3126257586834422299,17790047448397297166,15128454495712163553,7740327849511052982,1983847778814952118,17320670118069690806,7418265755590241045,804749388776075871,13122097517434483382,3326861286296918945,13122470899666849974,2164848317030578581,5094818148589340801,798275406441769796,797341776536006833,12982482731885936817,12990268547895893570,4486114243816330310,16729615234452861672,9502793600481160178,13334889589139431816,8881168016822312416,5448137007089926932,14645331339316996878,2023227598187921922,12370063933469051819,13022919507856505524,18065262719278303924,16446374893112806177,3327914028622214178,6864642923161104924,2036838140479554628,12949180094144143172,4299718576496649146,7346425557509931952,13453566328347274012,13453583272251800244,14042771207198362036,212826185271647009,9706458187872010688,14174036969221699659,11821373653930534064,10684143994669282964,4901117523098370548,17603077990064391156,17313063315012784419,4845674961690551365,14342303276462639]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_2 : List (List Nat) := [[w1,w2,w0,w18,w5,w3,w4],[w25,w1,w2,w0,w7,w5,w3,w4],[w320,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w16,w7,w5,w3,w4],[w1,w2,w0,w16,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w321],[w27,w1,w2,w0,w7,w5,w3,w4],[w27,w1,w2,w0,w5,w3,w4],[w322,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w7,w3,w4,w6],[w1,w2,w0,w7,w5,w8,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_2 : LevelN true s36_T 8 s36_d_8_2 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 1002 [9613870962852992185,6146169641004086661,10684707348889658699,6415759908852617653,5212552104563530526,5166830832270474091,5527389348385477755,410361058290914628,13166760793185409979,13286378347254270854,10685548962389788342,4950656981795766161,11045442349028391243,12989511917840385236,5148903002853666887,6847987409058348868,5353271709187916951,6862154096405754292,4702960072660819528,16509715877313426244,2186789381019395251,12707784144991926619,5470735217260344763,9706038641780241476,16482822015635731531,13486982045284741824,13000639846120967092,4702956222098932102,13529541098866389313,13926334286214199994,4989790152238941259,4576778514950537502,3941576854656338713,1491055518950307896,4952603019103744331,13961619657161028539,7725560685049854737,13496078741795455875,4265976697376162868,8310209811027016255,9093261448981009267,13014922566473921467,12978830897307528772,14864775166153726785,13027581443340716001,8405392921675796291,13288832859473474628,7748467533558495364,1345357012892300980,5423543386523767794,12775327532555977905,11598019128363520228,4702955672532482884,4824538224356770068,5434456242893612052,12799688753680581816,13596675235803514897,5893829135613115164,1491055502053962097,5410143988406635332,18105872702737003697,4810992490040504801,1409501426035725356,5353271709187916830,10320918610226295220,6085616835310067268,16383615087747052356,16365723780850458179,13250465391236587073,13383214518963510058,912836589563525818,11180943830309149360,9291534826399243179,17450238827721350587,2390601200058727904,16256600476664900398,842788423544189633,3729509629281647646,2572251337550329231,15419303937222881599,16911053987458911039,13889356034639116208,7736176233640408752,3183020724230773835,18379073227667102617,43238969800046225,3182999180604686152,211763673295732497,6914138490067559409,8500356572035417855,4103105751927747959,13816950219594476211,18157176510763244586,38949982480]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_3 : List (List Nat) := [[w1,w2,w0,w7,w5,w3,w4,w65],[w17,w1,w2,w0,w7,w5,w3,w4],[w32,w1,w2,w0,w7,w5,w3,w4],[w1,w323,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w324],[w1,w325,w2,w0,w5,w3,w4],[w43,w1,w2,w5,w3,w4,w12],[w43,w1,w2,w0,w3,w4,w6],[w43,w1,w2,w0,w5,w8,w3,w4],[w1,w23,w2,w0,w5,w15,w4],[w1,w117,w0,w5,w3,w4],[w100,w1,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_3 : LevelN true s36_T 8 s36_d_8_3 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 851 [7751145279509213929,17985489512342796619,689813990400441264,8598180998272024848,8752547659143909685,16796503232117492039,7401297712577427729,6071223212220754731,1923646931870675268,1707281598891399516,10786137993636812721,207447719190657371,13490883803623833628,12797277529653129697,16337202058237987734,10919140318891144848,12364904560719250583,6672534449687269161,11059602155766264553,8863205681731332396,3671243147055984921,17296409803034819509,6247982893824055643,6146169639278862516,12803932448544347467,12891672138107980704,9839438552309812054,9935136388864611669,5790480934552855998,1491055500507089694,1492012313506787659,12819579126601239403,9947073938732464864,14667688003292916686,10310197584056751025,3941644212668536603,12762781196110705483,3696104316750351124,9345173785897185459,3732136874520098923,6038143146317561659,10270987492791645043,5226395602283208323,7759158864754786024,804749168482544452,2396558083641518859,14743548815710897121,12748205923904953323,2167335036689189310,13381234885021053851,13382933078732384953,12329361178545994426,12839403764706818737,12889885540956615214,16351333425765527566,153123216271919537,11059602065049980587,10128467983045496833,8609604132213864571,13021797379858436405,12877527916996965558,8900361045411891127,13380408532906244936,13889312477774787274,3128642268338655490,13208542566253554475,6221254868919528306,3126264936508369782,3145667009173435998,8207724452111365662,2169361139389654558,5416505626159958827,7917808299522830823,8914793477814777344,16645393143187834398,5632608038990184097,801202993589563879,1006762939278026526,130972348949]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_4 : List (List Nat) := [[w1,w40,w2,w0,w5,w3,w15,w4],[w59,w1,w2,w0,w5,w3,w15,w4],[w326,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w15,w4,w12],[w68,w1,w2,w0,w5,w3,w15,w4],[w1,w2,w0,w3,w15,w4,w6],[w1,w2,w0,w5,w8,w15,w4],[w1,w2,w0,w5,w3,w160,w4],[w161,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w135,w5,w3,w4],[w327,w1,w2,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_4 : LevelN true s36_T 8 s36_d_8_4 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 920 [13339146954327403371,462383906140894866,1970173612630190950,13815180771003425206,7039885663011562162,3126257604014225947,12877721108147648779,7722313725450098098,6536529246447952566,8510503396218140534,12876560716137198007,12877588731951964855,3128360864774316466,3125813047067216654,4921104757572210987,8606858982102615732,7744076672944262324,5445771421530224311,16666578369565836473,8721637523311905681,16446708115815627550,2670054864746978929,12788866268261326448,6265043319994496695,12848512500476115723,1231651504330451810,1521674250463011195,17400555544853704863,13164328574474733430,13452557936599938228,12994984629981880363,12882471655723989831,12891478856002376167,13007663150185033915,1998386302626659095,12874430908345072561,13452440837894638602,12331043842142449162,144165422780046082,15632031690575507675,14042394260060377819,66058804821826480,3593910221185955056,12826305077700330575,14250208420161403683,10792512607458385055,10932904918150116715,18104036631838560401,5715349509909506295,13479690530401507253,14044285569783656197,3822977220617371665,10716679900584417024,12906881921276229963,3689771035855637302,1959601920986823035,16649809051725706147,8321277946127202353,4374023226707981086,8206478756520637387,13166676441757608823,12801949349587800292,265935682291374097,8554424125030707515,10575781559241612913,13022473284192277681,10417274235977943956,12762762639249576423,1261835828219813399,3333993358416090880,10716724792410944587,4952072371169441099,10745195367946787630,4957177059064539481,7730508228899586996,17429029055550997556,1969398332422898957,6364804911686067621,14651682184469632459,2175772563025880523,2175772504077220187,4481615022059229185,485]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_5 : List (List Nat) := [[w1,w2,w0,w5,w3,w4,w328],[w329,w1,w2,w0,w5,w3,w4],[w1,w330,w2,w0,w5,w3,w4],[w36,w1,w23,w2,w0,w5,w4],[w34,w36,w1,w2,w0,w5,w4],[w36,w1,w2,w0,w5,w3,w4,w12],[w47,w36,w1,w2,w0,w5,w3,w4],[w36,w1,w2,w0,w3,w4,w6],[w36,w1,w2,w0,w5,w8,w4],[w32,w36,w1,w2,w0,w5,w4],[w69,w2,w0,w5,w3,w4,w21],[w70,w1,w2,w0,w5,w3,w4,w21]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_5 : LevelN true s36_T 8 s36_d_8_5 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 860 [10716679890440787129,13022522585522681163,6815999486520421268,12185503167343581589,9892588818800398816,13387952723741742409,6455163589039344531,3339834100609890667,5009440235395855691,14651253279329453381,12818566039164654309,10489198374876175253,1157958496522932225,3941621003103129617,5446181583666629527,12818171648340087993,9458477872784751153,12912861549364985011,6149301848683273404,11047857781269419497,6139905902915165749,11724763649354200947,16513471378669398827,18314850143447724730,6785625813197223682,13526475607959069366,13198774414716857271,8915692586206459766,10778569261089237879,16576340841637176677,13143199622241171377,16250193323640994583,1820672823238267187,5434520298579497241,3103743390539758523,3076709585414852987,1754171233860392209,7731356109672847513,6535332977711428278,827281005886928753,1373936405004712715,16247599302712589073,43628629489032706,72060896510217136,12333864059429134339,13452263883899865778,6569259454161791754,2388510891192624562,9583004509921326,16911018958183005104,14218644562432587632,6155107146631163473,10418454710746998037,12795172215978290000,6581481273202138005,13479760898578979097,25638754576241637,7270898284249977575,11050027501037187999,11049869316921333685,13479690528488417557,3545233074760167904,4497739482509060915,12766485774097710027,12876683256546901938,16986083672806699700,12329362278385917489,16378372811346127667,7400173614872519857,4302792156905147947,1948733774843982689,2173879675104467787,1991066998053481467,10788754637343458442,11051]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_6 : List (List Nat) := [[w1,w23,w2,w0,w5,w3,w4,w21],[w34,w1,w2,w0,w5,w3,w4,w21],[w1,w2,w0,w5,w3,w45,w4,w21],[w80,w1,w2,w0,w5,w3,w4,w21],[w118,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w3,w4,w21,w6],[w1,w2,w0,w5,w8,w3,w4,w21],[w32,w1,w2,w0,w5,w3,w4,w21],[w1,w2,w0,w5,w179,w3,w4,w21],[w1,w2,w0,w5,w179,w3,w4],[w331,w1,w2,w0,w5,w3,w4,w21],[w1,w2,w0,w332,w5,w3,w4],[w69,w1,w2,w0,w180,w3,w4],[w1,w2,w0,w180,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_6 : LevelN true s36_T 8 s36_d_8_6 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 1044 [4479688608859237227,7690293711409458171,1973055376168499894,13157655215043032246,1973336082219754162,863296547106562486,3110709113780157295,7813572414132661099,3896505569164831532,1966695672478545435,3169195120902406070,12734521277614831355,3131537957959692479,11066671071632108587,10571684840735488443,11221168361021946155,2162502060709988424,7634385533110941081,7753361775650239671,12365022771626593099,5455039009476291362,8875604500653230971,818263956232154156,13495116078702594907,13013561743881857979,11863637308886764358,14646906331896627636,7730064290873635908,5410145745960743300,4949820017702802609,15492307328891470110,2023270603851693051,13912394593938248129,1273159812840630962,4231892349758386347,3437085523236203310,3436581948253930235,3536375744231776530,8427099261424769457,2449959365716816144,12748199275718240944,10606279948981965516,1827331130012119523,13913786161738558521,77593887174240946,10606842442423694579,13346225455231087513,8026274539613402294,12912315164010949694,11066124667981478586,1259771717794085171,10904220965218224428,7731390922062500183,3126261332573217971,14036516396668287995,12881619514051771314,13019989308995709738,16478978124888632116,10716679890445618000,13072635498186717515,10716690610555022164,5887771042813401931,10787622333203159898,16520757341710188945,4277493561156129473,12688141105363639477,6248018079961340699,13144657896741868887,12331606937623421618,5428167095532866379,13022608152914355385,41311627055279252,5437172485962025729,5417342930032834830,12775327533092849332,16442942729210645268,16983603764739588530,4957106682804244785,12989635268230988724,3594208821855668294,1383488213744824595,3732092844130898739,5452534368953381635,5452534972943125419,12336392556495195051,2318143120084808619,2178528409026695651,12330346614373949472,12343147545223736139,12343147545223736123,4268043121678592843,4268175707208691122,265766338826378139,1169454563471897403,3]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_7 : List (List Nat) := [[w333,w1,w2,w0,w5,w3,w4],[w69,w1,w2,w0,w5,w3,w45,w4],[w67,w69,w1,w2,w0,w5,w3,w4],[w69,w1,w2,w0,w3,w4,w6],[w1,w2,w102,w0,w5,w3,w4],[w2,w102,w0,w5,w3,w4],[w334,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w335],[w336,w1,w2,w0,w5,w3,w4],[w1,w33,w2,w0,w3,w4,w6],[w1,w2,w0,w78,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_7 : LevelN true s36_T 8 s36_d_8_7 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 818 [11897198177449367221,14652554108885644709,8460889708471997365,13351929043827996021,12922327843596749716,2186789098580456340,5985620239637885331,11077503668399964958,17346509002792045323,1689825760909948306,11221082870769228057,11219233217724529001,11077450642627345305,3717888693730029971,13358435941288201067,11219470773304568507,842982939029450937,13483385555837744619,3684845077785197321,3675837878418748179,1923506715733437203,12370037613905227947,3148784885840947891,13474975823204311840,153176393073693155,1948681136307375787,12745948567222937627,16335876236120220340,13164832826935391408,1983978265323679969,14648987392727885982,13063758668096027467,6981902458456329076,13143464089934005067,9347362532387019669,7257070733440719752,13159101079706973771,7281747176268929897,5428725942262127515,12806578868176991573,4274960356300720769,1960566762907405493,7054077797200497438,6622752275734181563,12890880325369574942,1591480297885655479,16738497412252218902,16262697135860277681,9838903388216892322,14655018926344333450,1663286299505419185,12912747254913730325,9980453662115291574,4265048739368614446,9823322151389481779,6586429681476690360,11199300801583284707,17996225140114733494,7761561890772924025,6588122952120035766,3006634501221347254,3943916348928276002,13131135001157525915,13124223142373996979,13158152705482106411,16977422275208488489,6583025854616169371,7393541266054274011,7714150951068311206,13261703417433873963,13095916977224987056,6150416031387302748,13311992384156030297,9626917]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_8 : List (List Nat) := [[w1,w2,w0,w337,w5,w3,w4],[w338,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w29,w3,w4,w6],[w1,w2,w0,w29,w5,w8,w3,w4],[w70,w1,w2,w0,w3,w4,w6],[w1,w2,w339,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w120],[w1,w2,w163,w0,w5,w3,w4],[w50,w1,w23,w0,w5,w3,w4],[w50,w1,w40,w0,w5,w3,w4],[w50,w1,w2,w0,w3,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_8 : LevelN true s36_T 8 s36_d_8_8 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 751 [13164270985117086186,828856463589616610,14644545667103984411,14684887339417680691,10027469811047691091,16891645591399661106,13261723262234886325,10744665892928040120,16861756466831628183,2932559314438631439,12836077769646545073,10064290799337124392,2932559314282031282,2489127964721160843,2932559314282031282,16977422275201053323,155582771737914267,12836256273044546187,2171840796418581432,12819825723370442379,9906680725222661783,12224275241019880580,8617450533421577657,2933451005324630325,3355434325485401529,7689539476492347739,12709417338477386651,11197051578810067390,7616403477177787314,2790947223094802155,2748927070224102950,16977422275200820774,6583025854616169371,7393541266054274011,12745950774017272742,10370310184378741430,14651253279329443456,6178520141393124010,6135513192245974354,3136900869428761945,16873628167672916942,9649549246678604278,17375603319259202814,10032661766672059148,14921861053491163851,7722352465618999185,16335092595559173675,4265976704436600491,6038143146317390303,12865586263286313843,3691049757552292648,766098615413420778,16265500582384136938,12804208935304278705,16193024631549256112,2905067421891191401,2065493796518273513,12804492273625208554,13538296232089227234,18097194099937094319,10064291267465654198,13380725057400809650,1307042090161209896,2489132641814098127,2934291467876404027,2932559287851060107,10025620467784135307,12837707051566740002,12865421506062788799,3008045829941279166,255850702625598]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_9 : List (List Nat) := [[w50,w1,w2,w0,w5,w8,w3,w4],[w1,w2,w340,w0,w5,w3,w4],[w1,w2,w0,w137,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w341],[w342,w1,w2,w0,w5,w3,w4],[w1,w23,w0,w5,w3,w4,w103],[w1,w23,w2,w0,w5,w3,w4,w12],[w1,w23,w2,w0,w3,w4,w6],[w1,w2,w0,w3,w81,w4,w6],[w1,w2,w0,w5,w8,w81,w4],[w1,w2,w0,w5,w3,w164,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_9 : LevelN true s36_T 8 s36_d_8_9 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 877 [17706365523317994729,8751999675065332253,16801684127655465815,11140247009606350771,2780889776257760030,15806328002148262491,3322413745762622427,11397285930771290923,12745669299842179765,4950664923880469174,12949172417438464075,3128642105432521908,5901462318244115642,7905617686030693785,12973475375510558054,16594434992032661728,12733050232936687953,13610353862037447393,4270622683135952608,5335499711507905716,15824353218755904579,2169492115301928438,7595713749557089942,4603159002613070187,1556369779026959264,1609638059899980062,4295508511753113953,1979795453093697877,16264384137181704974,4846861789316626992,12934934012282844035,13427261537831924531,10766300342055953633,16265061334467588579,6455179679637576505,3842508632749593059,2207531280791969307,11653682930855337499,2748926535543725579,3360222995723040475,17346664760696511399,11469537041276668673,2025520368126572474,10502308238696951985,12745390885835119428,12808150138307522751,18090409538138907071,6295949979539143435,13176242464904411063,13119538083395976042,7761667447759679593,13505659462874063458,15786838200076639131,13176366182924737379,12853871883742553643,12684865564345285485,13380803329123137973,7376933574560908725,10027460881093373579,12865421542941690795,2489127964704410408,10027460431773741600,12865547330317396146,3326399504767889960,3882716417018757152,2561207819448138655,10441792047120890034,6438828674207292718,8905797593659192039,8438439008183293369,13068039274538556277,8933869656573695925,6565173437086238203,6588772532784986880,12819318403624277479,18348758581117105842,1012044042849880840,17526669114850140344,2536568700617871901,13220065430995188211,178929265]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_10 : List (List Nat) := [[w165,w1,w2,w0,w5,w3,w4],[w1,w166,w2,w0,w5,w3,w4],[w1,w2,w0,w162,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w167],[w1,w2,w0,w5,w3,w115,w4],[w34,w1,w2,w0,w5,w3,w4,w12],[w34,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w5,w3,w4,w343],[w1,w2,w344,w0,w5,w3,w4],[w59,w54,w1,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_10 : LevelN true s36_T 8 s36_d_8_10 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 684 [9274576753696402219,12948476941907275275,8174516125701143736,16869968664003261674,2164857520331942518,2456911298674864615,13020665971221980951,7714133028120720610,5423662483977759515,4272573868210357428,5434572041748990795,2192656753779336371,7054813479545844199,795762860985050630,5424221007164530868,16265795444827648486,8205766198744193958,12987049046683028286,4702957889453193340,8116909253820030580,2193787476040882974,5410712435952064022,7642076021259742747,4720125914839414272,13114507171490456039,8621832777449749260,2190920906959625127,16387249614320546535,7197238249271517619,16376076996035114496,224602992185384561,6697700591424715955,1963141141154460131,828864304341905678,1238684172254189579,1964049132527530419,8866358352999873403,16192611986146274235,837874158531490224,13053162415763225358,12349064480346699199,864811732927120902,14551412103512174598,4279459811331080198,432451143214491136,135677699693094406,13815268908206532134,11990273419617897401,3128609945796094750,1012057437937592875,10021225333917790392,4263986029151357729,8726588172472258901,16336441188424323509,12295775449205880496,9275906147032099339,3593656121303772683,3977159832836979508,6391271841954667351,16265343392525145059,1955039085729002162,3360176709731841854,12853944493350445747,1133037479817010031]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_11 : List (List Nat) := [[w54,w1,w2,w0,w3,w4,w6],[w54,w1,w2,w0,w5,w8,w4],[w32,w54,w1,w2,w0,w5,w4],[w1,w2,w345,w0,w5,w3,w4],[w1,w2,w0,w346,w5,w3,w4],[w1,w2,w0,w156,w3,w4],[w157,w1,w2,w0,w5,w3,w4],[w1,w40,w0,w5,w3,w4,w103],[w1,w40,w2,w0,w5,w3,w45,w4],[w1,w40,w2,w0,w3,w4,w6],[w1,w2,w0,w3,w4,w103,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_11 : LevelN true s36_T 8 s36_d_8_11 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 831 [10064290799199955851,2493624801678232354,2489138369404308443,2934291467876404027,10027460881093397387,2934572520072489138,2489118550136070795,66299598354942971,13092494751043414939,16346665550375026613,6302600047847598259,1968551209230216238,10788687717015336277,6599384769494622137,8905225872281932261,6132593235796017081,13356370256003944885,8933869656036849079,6573003316403627515,1958627901156026142,6302674813565134619,5878773459986388377,18099562688394837993,6618890343300466617,16335878229021798651,1975688372455086909,5441672485138877406,5461541691154189259,12878653727271777461,13372790272677032630,3703924146688954677,1011973668917588761,8876142641650353844,1948737142561387958,850647116377340462,6110051760985556142,13261835064263865460,18117904006992475808,7718995908340972339,7044480866649880219,12684870190982095283,4265953638232103989,6247954759617918667,13410489206719206731,13099661060352790961,6294432359667546963,16607986932900805207,13813351167888137809,6981071698182648241,16516880934433618779,1959880806725540657,12663244406524881694,11581743165475527454,2175571376422135326,13342919613841781482,1617072552116405,1986568434849147739,16194866586001192825,13405986536496936370,7091211809439723696,12336231501211745714,13173577455558672307,2752613836186377065,4157724034981770022,16861392222140182579,16366967419658709942,3871333959956042338,12818259537361584051,2515460725722471221,10031964100120588939,12865421542941690795,10027473144876937768,10027460433249710642,11178797639774355122,2140087412362621579,16285623949840818961,12843012466923844114,833715]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_12 : List (List Nat) := [[w1,w2,w0,w5,w347,w3,w4],[w1,w348,w2,w0,w5,w3,w4],[w1,w2,w0,w349,w5,w3,w4],[w1,w2,w0,w5,w116,w4],[w1,w2,w0,w5,w30,w3,w4],[w1,w2,w0,w5,w30,w4],[w59,w122,w1,w0,w5,w3,w4],[w59,w1,w2,w0,w5,w3,w45,w4],[w59,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w350,w3,w4],[w1,w351,w2,w0,w5,w3,w4],[w122,w1,w2,w0,w3,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_12 : LevelN true s36_T 8 s36_d_8_12 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 756 [13164270985184195050,16192743085141043682,6680310891644062592,13311992385078711611,6292009283447597605,13020665971222074773,12745948580107564514,9561618882107977953,13023482926078407755,13207743501656372403,13414994820619127668,6600406915138827954,1986528779551269345,4930105550924614430,1610995309780616884,14851641087540206358,12974319962661596683,5136150095782954060,2046898815583879348,12760299923417686470,8207383088395837879,7053120449845532190,7054813025053603328,1954123279970499824,6247933488832837150,7302128914390234443,16265328516162236769,6077700435515022441,13479690765442776917,14219336667855805621,16262880247507408465,6147788800003823440,2189530303920217019,16004409985988763125,1996551461883986374,16098344562876767153,15706897074699443536,12025088309543530011,855168377069176062,818281394997700254,8617051851226919096,13220628493735253431,3101585537201019761,11653657298323739321,7091211818029660683,12349742300093857202,7115993295506249238,1226805319025728273,13131138299297583035,1375311020270471955,3149746934682882913,2747586250221550374,13488581281398503857,6999177734986600993,11388440921150450278,13311712180979841931,1021027573792584636,11533686424484916075,4277493319815662430,8463701150939173813,6597392704878649781,6596607023093899450,4229780703320157779,230698650239709987,3353786382781625139,2932374596328564914,2932451054683103883,13308737829818524555,2175768714442357182,597858067419]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_13 : List (List Nat) := [[w1,w2,w0,w38,w5,w3,w4],[w2,w0,w38,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w352],[w353,w1,w2,w0,w5,w3,w4],[w1,w2,w41,w0,w3,w4,w6],[w1,w2,w41,w0,w5,w8,w4],[w32,w1,w2,w41,w0,w5,w4],[w354,w1,w2,w0,w5,w3,w4],[w1,w119,w0,w5,w3,w4],[w168,w1,w0,w5,w3,w4],[w1,w2,w0,w3,w45,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_13 : LevelN true s36_T 8 s36_d_8_13 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 729 [12746522528770973195,13067107340180042937,2199081197897038772,12803938297479633675,9830100737428425632,5421009912989648568,7731391156617694011,11048256846798474053,5833584280035331765,16071973285328690127,11190297040227708993,5416787719822292299,18352643040715127221,17849308122592310541,5842609153840647132,16738497390777381601,800246143593013425,1005676355171712650,6030824661473497350,6275853033714045205,3689771267814594324,1948827984678554475,3765536208823465448,6157391859154629435,11212814213529516168,801220597147743723,16946541733881833662,16934472711359827443,1943790115019753904,12725775886847687344,11235106730964364814,11177629911097455339,43887676295473920,11186584930793554155,12698754288962969265,13382921284355733939,13094690968848742846,12734778649224084405,8897805608441020425,8871619229079524699,16983607588337429548,8888731804607296849,8626002652299623259,4996045548988159351,6176605214530147669,16553960900487406917,16653848780951578035,8886140107825313724,13365372774939868367,10789388551319026583,10419000203422554041,8864491817217276283,3349271278226053045,13022007739742400603,5094892468240622769,5421009912986290974,7744072010548595515,4820174375172223819,4940981727530994462,2194383324688839401,6980330940971594875,6968265656188921603,16004591745931274014,8361848265976624139,16646536635421230622,16335091715084058273,12819247897437659313,2193910586490736424,16841176356619991776,2305879211238960641,12889473501049388272,844900785408654857,337508153345376766,661747686088310787]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_14 : List (List Nat) := [[w1,w2,w0,w5,w3,w169,w4],[w170,w1,w2,w0,w5,w3,w4],[w1,w171,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w172],[w1,w2,w0,w5,w3,w173,w4],[w67,w1,w2,w0,w3,w4,w6],[w67,w1,w2,w0,w5,w8,w4],[w1,w355,w2,w0,w5,w3,w4],[w356,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w357]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_14 : LevelN true s36_T 8 s36_d_8_14 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 786 [12906877348413194985,4934600756082985782,12944219655145299385,16698067606000515633,8377614723179628593,12944504159477740318,16398999338240691004,1637461403205400433,1917004782599713099,265935682254700827,16802499718561968443,11032009183695803458,1806479533656000433,16664466791094027289,9504565612860473361,5445384885814299528,800245777986532327,7748083103646326970,5421009294517291912,16479598385191892939,12819247897438800784,6980330940977283552,2198285147828844294,12784472021625407753,16653760697765817236,800246143592358065,2157505773377486474,914577125028139460,831061358801262395,3941527567689967646,8205754132103344971,11579230430042983198,4373873130832666123,12955515496116908859,13723000108469125939,144126951465617544,17365935003883576066,4013076544275485,16149603720471228475,12725886181590350257,481652330115021246,9201671366555790238,8093495395931878702,10418999862356309783,13526891976683806544,13068203191965416343,12982846040334490517,2445555442198754391,6587344311526173787,16442162046205100076,16480171546545153201,13020386709930815922,13023482919257589574,13165350319018980531,3796831677019870900,8888299787845715067,5166917761074173881,16094470911999693947,4921104759250028384,2180222313844917940,14636208758405678283,6591998111236048075,2180273413986562532,16437630551635753819,1459976749594123867,12775329725506721070,8886131459324857110,1878477825094063483,9314592199917458452,2068525867238457716,9589660408061145403,18328159601]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_15 : List (List Nat) := [[w358,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w359,w5,w3,w4],[w80,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w87,w5,w3,w4],[w2,w0,w87,w5,w3,w4],[w1,w2,w0,w360,w3,w4],[w361,w1,w2,w0,w5,w3,w4],[w1,w2,w123,w5,w3,w4,w12],[w1,w2,w123,w0,w3,w4,w6],[w121,w1,w2,w0,w5,w3,w4],[w1,w57,w0,w5,w3,w4,w12],[w1,w57,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_15 : LevelN true s36_T 8 s36_d_8_15 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 794 [4907593959004128948,5526449022833042602,1461505302564455483,16437595365698561070,2187029911865466385,12933005721349280737,12736397119711300406,8882359734757981013,13051004710632960435,8895879700398954423,4914688862782310324,3697982214412907587,9616156647853077307,6004774077594293316,12325144576166375477,52736055293229915,13480876477221235120,57336989758502323,13487728585741807771,11169027262888414128,1052435606247545691,11221734126586015744,3316256469679840000,13741811671163932251,12746519213791359204,9453830656295744695,11579230430042983198,16747629751510277643,13020949670237079575,5437172184315114675,2023302282383504181,9659642054936965569,18152002437454696755,13525639766845458554,13384332145413371828,9659656844953205182,12834838790140558131,2198638164522967987,4265947039665790475,7733555785338920139,13405838451657757877,6031950845759392672,3852113997789443387,6825690938936401419,10079251577047855902,6006653719023838654,16751974548099871534,801219913076399633,12616980172397130158,1233477516407283225,12338088277445185860,12410429132541074931,16409740118222025011,17200154843410538001,1268640974788016561,16409765949364843499,12942197009085036978,4301469374275595833,13021108199608750491,5094892468240622769,5421009912986290974,13207778654203628347,7731419112385760084,11406233247557103179,13447500133868684465,14135745085924142335,4918124375338729794,12988576137642434827,13415672508145409552,1202659060931103552,1361323480018324235,16081870835862058030,16262745345276987729,6584912665778602161,810845895990646294,2045133687003758772,6564665919540420374,47889]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_16 : List (List Nat) := [[w58,w1,w0,w5,w3,w4,w12],[w58,w1,w0,w5,w3,w4],[w68,w1,w2,w5,w3,w4,w12],[w1,w2,w0,w3,w4,w12,w6],[w1,w2,w0,w5,w8,w3,w4,w12],[w32,w1,w2,w0,w5,w3,w4,w12],[w1,w2,w0,w5,w35,w3,w4,w12],[w1,w2,w0,w5,w35,w3,w4],[w1,w2,w0,w5,w35,w4,w12],[w1,w2,w0,w5,w35,w4],[w48,w1,w2,w0,w5,w3,w4,w12],[w48,w1,w2,w0,w5,w4,w12],[w48,w1,w2,w0,w5,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_16 : LevelN true s36_T 8 s36_d_8_16 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 781 [810842210202615307,12772969698053185806,5238950891088464864,15356699319480488494,16865430733227070180,2934623678993969199,1006764875074548363,16434841312007418550,800712645165494449,12757310040914190603,4662082343260962736,2180836362902257844,3536379144990245347,12819975596105865905,12768006189275396543,16073928789504155423,12951115631878348625,1277600892243349817,1229502909836407089,1419139168669392656,10489185971681931579,12780085423250279217,13495115474525065621,3544645379002807084,3544350581532340497,1681902403627495731,8876841925776322871,3682839727670845919,2167746406376477457,11218883470362876185,1239388419641807249,1382622769071468851,9084907726336405843,12821661001497686340,5208600936070798149,9458707420631941438,17616742820066130744,1708062018175582551,11470200637612274974,13941812367031882064,6171368939112960449,4718384118572471733,6072352342207386652,6031950837913961516,1248927683099997643,6365934092719337915,3333193393937405271,12817559279770880737,5211191734311981551,16435856969093675822,6337741234287967764,3189698290250945652,6565708496923218401,6176041551878290244,4811062782281322843,7052374581550781627,8871558780523400978,3765538721726401291,12773495939357193096,16470952779827856103,8871546201520071698,12817597775982581748,5712111640495669735,1361376187856985624,5355306965341704676,5638856714546530606,3451799383312516065,1808486661693386384,4724733101158777979,17381112728849251136,50701]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_17 : List (List Nat) := [[w1,w362,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w363,w3,w4],[w47,w68,w1,w2,w5,w3,w4],[w47,w1,w2,w0,w3,w4,w6],[w47,w1,w2,w0,w5,w8,w3,w4],[w1,w364,w2,w0,w5,w3,w4],[w68,w1,w2,w0,w181,w3,w4],[w1,w2,w0,w181,w3,w4],[w1,w2,w365,w0,w5,w3,w4],[w68,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w3,w4,w6,w366],[w367,w1,w2,w0,w3,w4,w6]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_17 : LevelN true s36_T 8 s36_d_8_17 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 863 [12762721125887162504,12803932413693203172,13288865216083921824,12949182347268634758,5461542012517070004,5434520202577147061,9935136389769925812,5900030530002084254,6149579415104042347,13405838600367407585,5787099674252980656,5892207727749608907,6293930106007785813,12625988155809944657,16191342342677003913,831058456163398465,3594327748207042846,2387208704393654654,1995377213997005233,13699019033845811998,13743211376642437395,16977421734704660153,879293990201013147,8906177301404791057,6130914078963532083,3536189034887214871,5208548737457785649,1374093848553421691,3680339416423010579,3955481966325482563,5450676838683948211,7731306474339677370,14648867407256079179,5441285921015379275,13919576120449780587,2035962464737890753,2023260911068531636,4832700139531481537,12989547100328176708,12989511918756310603,13971497675545916491,12818403681138094817,4160122896732242377,16365160878032282654,154164391951216167,12948451777600144130,13014050258349644579,265784688956971843,13849620750923969339,5428725805360044849,5901324871663965877,1970977625761100574,8888833922386131877,9592183779200020965,6072201757985561781,4923695840588420952,13500439168793457733,3657955558663871323,1385898342561852211,16081279203377611571,1851309419281456480,12819973394719814075,1852029610271422907,11181940593712019889,1996144798346582451,3076709695323585457,12874430906632416155,1025602092085783338,2514048928641328050,3331426972233241056,12695149283200196763,17447678803687225322,12840362880142549701,12838269555104856764,2498093354373001770,4268193823373071019,16150950303921580971,4261496116365893137,15381051]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_18 : List (List Nat) := [[w1,w368,w2,w0,w3,w4,w6],[w1,w2,w0,w3,w4,w6,w369],[w370,w1,w2,w0,w3,w4,w6],[w371,w1,w2,w0,w3,w4,w6],[w1,w2,w372,w0,w3,w4,w6],[w1,w2,w0,w3,w4,w6,w373],[w374,w1,w2,w0,w3,w4,w6],[w375,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w8,w3,w4,w6],[w1,w2,w0,w8,w3,w6],[w1,w2,w0,w3,w4,w6,w65]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_18 : LevelN true s36_T 8 s36_d_8_18 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 902 [2748011776407923382,4261447267328075302,3293858228230272526,2534601673890996322,2477650918693778978,43666065907233302,6567290261323488155,7377524264718241883,10027460881093373579,12325854836560701618,10027458259181052475,4484217103723311394,13381007795996722098,16406664274489488099,1005342009793919746,2157852298923883494,12842924375168400278,11177436909833662947,13574375951080055263,16074389120987628003,7089336714768138080,2333535729502806626,4261218551729316390,16407704287886316000,10027460883288636258,2489253791716490155,4088619924545768347,3353811881976970418,2932559314282031282,2932559805782113163,2489103185055787186,2213994269020130875,12758061892606044593,12889881074250002957,3414255853197195706,16945271455701834667,4268221615827976706,12838001885210129051,1340700677528007214,702193083910667042,13596872036427995934,16279275706306698041,14535843764434614705,12755236138151641280,4299581100209876670,2158264615783250860,8205342067127869959,2162415974675047345,268443443459764705,4266912104426912574,12948195580298113070,13452783908879809299,16407192041899834147,16406629091680926496,16289022481853528832,16409395336770203663,268442343816896001,1052623107705944894,13380725125853949023,1052467973629993913,16289127574526872339,12831338088174922162,187781859161875379,43667876084787634,12746225888146856859,12947849757631497145,6847073263293743363,12336891957827800077,5706970779964342323,15806468501578919991,12752793037188571955,410731037613834165,3718625780028358064,13471167377068571483,16362475472371790019,6574322177604006130,6571597385073639667,12623801634583678384,2163503534680572685,6572359015301110619,15780713390209509360,16595698009447923,4680841726414665391,220613838350966701,16572848316816880,17127201133931736579,147971038738849281,698867393574601216,16155257159968602926,914420944163844915,990687291]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_19 : List (List Nat) := [[w17,w1,w2,w0,w3,w4,w6],[w17,w1,w2,w0,w3,w6],[w32,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w176,w3,w4,w6],[w1,w2,w0,w3,w4,w6,w174],[w175,w1,w2,w0,w3,w4,w6],[w177,w1,w2,w0,w3,w4,w6],[w1,w2,w0,w5,w8,w3,w24,w4],[w1,w2,w0,w5,w3,w24,w4],[w1,w2,w0,w5,w8,w3,w13,w4],[w1,w2,w0,w5,w3,w13,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_19 : LevelN true s36_T 8 s36_d_8_19 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 902 [1302122048585079472,230698503557419515,1210082572504969472,3459063795195842576,25855410449358337,12754226799854334811,124748260261081093,1166485097482138384,6563346650085855232,14634944034348208833,882430309135331584,413686567189995532,14244891933633000880,16068860452205019136,2178250401473310849,2890745476302773746,3688504836488217395,2162259701461431196,12889335383877230299,216985450087390731,48167543602426686,2314885401432558258,2511604082631916347,2455124948493017600,11172219978365680443,12698808495703175648,13596381227705696483,265984085991490316,16410521131263462971,4300413978924006066,4259861951894762030,2157506362982767406,12947917351876223191,12818294382800878355,12818286334802375610,16407192039581792970,4252440083285916080,13682514265662943547,2166759316195779043,16407423692134424123,2441139167820462850,9649442659631275,12682149744907247579,14631276753570554809,144681307715781376,11178976277182939168,2455265685981374898,12761426597362416443,36555552749992715,6558101990894615296,6637841123837370203,10787628906175476453,6158705435007211867,9358334146972307935,6272939345898852440,5998142899437523397,8454793374415108437,6794624842432206133,3667420258486864732,655655919273948339,1966846745425320281,13085579253063957067,5985622878705699716,13597690763779814809,6272935212463698868,6437531408309466451,15273736811037636403,6121949860802286447,6176047530973147029,10788670167785495419,5167130465462354399,6175898905562404165,6581572009967059423,5997231057289613333,8270675264671349589,6591998112292099381,13068051990956143332,3797778326768342967,13237682274067229740,4734439093511608245,16444251596602481482,5006731002403808339,2157438880967836875,9580374900122540903,9544312314120127620,29828]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_20 : List (List Nat) := [[w84,w1,w2,w0,w5,w8,w3,w4],[w1,w2,w0,w8,w3,w28,w4],[w1,w2,w0,w3,w28,w4],[w17,w1,w2,w0,w5,w8,w4],[w1,w2,w0,w5,w8,w4,w65],[w376,w1,w2,w0,w5,w3,w4],[w377,w1,w2,w0,w5,w3,w4],[w1,w378,w2,w0,w5,w3,w4],[w1,w2,w0,w379,w5,w3,w4],[w17,w32,w1,w2,w0,w5,w4],[w1,w380,w2,w0,w5,w3,w4],[w1,w178,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_20 : LevelN true s36_T 8 s36_d_8_20 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 849 [6321250374894755321,8626457431988305941,9358295025319098199,8866276737944346311,6319647020814793483,8889742738004227379,6139872307034469813,6147625022532552112,6150068942172422623,13052932683869336032,3868598356290510421,4492822043098961182,3337698778845762079,5993818062025247579,5705535039386694430,14061280040042470176,4261815176189817633,4295114652867768891,266756028253838139,6033893093515932933,5860639273768903957,2187026997374842709,2175772012308705763,3545245853094400481,10489216235196003343,8868404733173518480,8206494435523008441,8206494433366113070,12623646182318663611,2159249414871785020,5450676838662100984,5423658087702705338,13020949631582647480,10715951060153232252,5421905024625456459,16149505736707455262,8075482028216229489,5094772168562318961,5527173972936139803,5208464064077120571,8111143337846129729,2195796265765771550,4692262521691249019,6133463691450913255,5901036348702581941,5425449850090337461,13279737937932208923,4272732196700441412,5434520207207643979,5437172184693560683,6455224595862084459,5900095483585597841,1267078643244340633,5094772305591382395,3333192939308441931,5844577315517146139,4998511462326827899,5527107807221137758,6361131374392920133,13048356116253200668,6419055945784979831,5766150228332877209,655576014046357264,4109844153568977673,6794655819612815646,3696130602650756281,5412002548087987019,5461542006449456312,3348065456764963643,16812899805571003243,1377663743874506357,8320134161036863281,2173864736799713822,16653760697450151402,4066996252013621809,487]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8_21 : List (List Nat) := [[w1,w66,w0,w5,w3,w4],[w1,w2,w0,w381,w5,w3,w4],[w1,w2,w0,w112,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_8_21 : LevelN true s36_T 8 s36_d_8_21 := levelStep_fast (nl := 256) (nx := s36_x_7) (decHints s36_P 172 [16653862504098045467,71524566701390322,4013940779136802822,10884626526585762279,5094832517067382387,14059798852969720644,13421206981464441746,5149645967467188375,4957106681288279838,4848211277371884468,16072234377713829960,11180906453200747120,11183031825371214770,13993219657741511090,2031659560820513585,13596873822184567580,15987]) s36_cfg s36_l_7 s36_n_7 rfl (by decide +kernel)
def s36_d_8 : List (List Nat) := ((((s36_d_8_0 ++ s36_d_8_1) ++ (s36_d_8_2 ++ (s36_d_8_3 ++ s36_d_8_4))) ++ ((s36_d_8_5 ++ (s36_d_8_6 ++ s36_d_8_7)) ++ (s36_d_8_8 ++ (s36_d_8_9 ++ s36_d_8_10)))) ++ (((s36_d_8_11 ++ s36_d_8_12) ++ (s36_d_8_13 ++ (s36_d_8_14 ++ s36_d_8_15))) ++ ((s36_d_8_16 ++ (s36_d_8_17 ++ s36_d_8_18)) ++ (s36_d_8_19 ++ (s36_d_8_20 ++ s36_d_8_21)))))
theorem s36_l_8 : LevelN true s36_T 8 s36_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s36_l_8_0 s36_l_8_1) (LevelN_append s36_l_8_2 (LevelN_append s36_l_8_3 s36_l_8_4))) (LevelN_append (LevelN_append s36_l_8_5 (LevelN_append s36_l_8_6 s36_l_8_7)) (LevelN_append s36_l_8_8 (LevelN_append s36_l_8_9 s36_l_8_10)))) (LevelN_append (LevelN_append (LevelN_append s36_l_8_11 s36_l_8_12) (LevelN_append s36_l_8_13 (LevelN_append s36_l_8_14 s36_l_8_15))) (LevelN_append (LevelN_append s36_l_8_16 (LevelN_append s36_l_8_17 s36_l_8_18)) (LevelN_append s36_l_8_19 (LevelN_append s36_l_8_20 s36_l_8_21)))))
def s36_x_8 := toC16 s36_d_8
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_n_8 : 244 = s36_d_8.length := by decide +kernel
def s36_d_9_0 : List (List Nat) := [[w1,w2,w31,w0,w5,w3,w4],[w92,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w7,w5,w3,w4],[w43,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w15,w4],[w36,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w21],[w69,w1,w2,w0,w5,w3,w4],[w1,w33,w2,w0,w5,w3,w4],[w1,w2,w0,w29,w5,w3,w4],[w70,w1,w2,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_9_0 : LevelN true s36_T 9 s36_d_9_0 := levelStep_fast (nl := 244) (nx := s36_x_8) (decHints s36_P 944 [822869720699649643,11581756922524663403,12446461790859742122,15756512876027357885,13105680183690181292,8133408551590865706,12819138360760667435,13596851120733100929,1977328436953330353,3102447065039055630,1991066161335897707,11653657367200637370,12734222250621450779,12874430945381175477,13356317983197830442,13166394916649790357,7776923172064684934,9273671086294904110,11726018285646843691,3146823126996922804,4407776032440921036,14469018929599302955,5032949555642272444,14978071606332214443,17818157741998059772,1102554534545147840,12379458030388900094,18216157489258081228,7748089455751024385,14663974037699995784,9766210516150586872,2272223583763873672,9812086633305269946,12732433378044983992,15496315133045682354,13454990663476573928,13650656399078308537,17095219412316439033,8871646473582259819,3418988768729463595,8194202567259663998,12880065321401081722,6879379788868005898,14640762856580446130,9154338584579061623,4571407269246139068,13221864232059874929,1988950163203648374,14675974516645427589,14676095450050137593,213188681550597739,13093343693789406201,1366045352699016626,12877395202992717687,4549475330407706634,12336186948018944948,6050401278156042463,13165200311757651563,13453016656283190006,12877549640675930562,13022768671673225919,6858044469806867121,13271030654225871561,2066017476194066676,9286329539844840619,13452393783493372688,18032150760107597596,5471925548382576408,11723348578288133815,1716760900710111787,3787521735626898104,17434502659430858671,3388112556696630129,13453021413236598452,3112756668794057154,13113280012642595505,14605677936976311951,1239610277185395377,9707744261247101827,16724974466397603947,13092729044907811505,13306625863009350338,8685415668549476236,17908779390451579016,13410490138489301733,1991067882869203377,17993740239543107770,6591963201536915155,7755963879284402811,18350104346754464426,13261835055678495490,1007305258222226304,12296984972927744568,10027469832190600495,17453715717888092338,1948681410606774534,2002724879082220302,16264484091805440779,12731924295574466736,3126263586364701345,3131675978107433654,1991077137580984507,828865336187789754,7617288467215253688,11189208626075645595,2069592923]) s36_cfg s36_l_8 s36_n_8 rfl (by decide +kernel)
def s36_d_9_1 : List (List Nat) := [[w50,w1,w2,w0,w5,w3,w4],[w1,w23,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w81,w4],[w34,w1,w2,w0,w5,w3,w4],[w54,w1,w2,w0,w5,w3,w4],[w1,w40,w2,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w103],[w59,w1,w2,w0,w5,w3,w4],[w122,w1,w2,w0,w5,w3,w4],[w1,w2,w41,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w45,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_9_1 : LevelN true s36_T 9 s36_d_9_1 := levelStep_fast (nl := 244) (nx := s36_x_8) (decHints s36_P 905 [12118806967949698746,12298409923226499787,12295231236322863783,9836627404249605823,16867373593458810411,2932559820272314098,10314792219167617675,1993108602079542169,12805564288594746219,3126261387335791090,3136179558350840567,1016609489217788859,1016538142187762104,1016542415411653323,1951459535142107327,1980082019584445946,13410342865429309979,3958863595355291056,17746150341293226763,16335095113658890253,16337488978925723253,11666326394713374370,12307108421002014376,13073713016181075130,8534174077999910392,1993661948370680350,16264381587923082091,14635433121076419457,12298399165968342811,1948353165964283419,7111380319511190442,3126609417998333483,1991077138114681787,12685410596115573275,16697952648878483296,2193420204262092897,810268303622383290,12297783430652529322,18062397666676681419,3132093197336099396,5668484777852844590,826179684246953639,16108061892917294382,1992551840724888192,11592747790133828459,3126255372916142522,3169174433350152886,9286900303045714355,1973967171559869211,17357355710086368030,2808587698904410681,1991077135855057435,2237068673325398698,12733277844823302334,5332177688959791295,3107100408383998710,7972139261986519774,11388282580949183631,2932559314251082378,12307109584400072047,18055383627371359418,1975703242963872345,1982113485787608735,16076666613815949135,8030447811115990624,1993590090549551550,13126597819507612586,3103742872528038754,12806578871807484337,17431775112666422177,831460270887668487,7045349915919190875,12760300720858994673,12964292857958132651,11096482087797566112,14963957063376220650,11581813668515527328,13393899353700999006,4512478308087270184,2159594226888997779,12963729753745717330,14036512187925248446,12819681175551904690,17927456289143091936,9829097995034474509,16753986517049941496,12248030348211251315,8462966673157185515,10419153093308160927,10650862174109118064,13670688813093984607,9016733608398228224,17346862241087429498,8608779707116686217,8609953294045443711,10591515285470246859,8084488196790421807,125161335]) s36_cfg s36_l_8 s36_n_8 rfl (by decide +kernel)
def s36_d_9_2 : List (List Nat) := [[w67,w1,w2,w0,w5,w3,w4],[w80,w1,w2,w0,w5,w3,w4],[w1,w2,w123,w0,w5,w3,w4],[w1,w2,w0,w5,w3,w4,w12],[w47,w1,w2,w0,w5,w3,w4],[w68,w1,w2,w0,w5,w3,w4],[w1,w2,w0,w3,w4,w6],[w1,w2,w0,w5,w8,w3,w4],[w1,w2,w0,w5,w3,w4,w65],[w17,w1,w2,w0,w5,w3,w4],[w32,w1,w2,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_9_2 : LevelN true s36_T 9 s36_d_9_2 := levelStep_fast (nl := 244) (nx := s36_x_8) (decHints s36_P 996 [9830100704430098104,1006777848603125928,7852176001658816728,10513686363815934088,2199603328619278480,9763383844243185163,1008440724866328350,17849652216179159256,11579234490665464956,17851341448091777547,9171731048670164071,14950818216822044596,14247212762172274104,16101489849589412032,12733285879037804160,818260242960175285,6090141616302475336,13150330166557652343,12463830174312912731,13741582436556913912,3187343161051494841,12819681175551902508,18257838667976313312,9837982049056712908,1943277550885159391,12653771069350392296,1421865569930313394,13256426932672465675,5094381668701434593,9273114891838508559,13217795761950015665,4746543297308180400,17075973148962929396,1943448943904198607,2024737068786447496,14632658020554838465,11825883414235751668,18249113198491184913,2161621474638554141,2198409586684065541,9837753331183646827,8133374147785624202,2159626072596646016,9644601404212348997,16725828327313695112,13915022992251412657,11164712707696554257,15313679036496247569,13520010638231253703,16081451889456378907,14568945035071650129,5168804114054488818,12734975268613913527,13987936294261787568,3187351721513057202,13524516080127279916,845281658997357488,9841759951876802632,17493031175860238255,12410719576599243946,12824784026759703804,14429441066074406828,2160264722806241530,8030751771405926373,15489180205642110708,440789065652826495,9208166474581932975,12319789517106027763,17681659104276472287,7052503004748046167,14275842791616945657,18402235731851174367,6583151440050194205,6673309636466057052,14011225206106273115,9175824718964414133,17703772572728508222,1971351444571184024,13525320086921901477,8205423674608343861,5185197270110772723,11825875779977684981,7430369587901053359,8474750551877598383,8511233515765651356,4680819159665762783,16822986357750294445,1810007866572657906,12042053019596404505,11507233131012274555,1153386716043786129,8680539279427351015,1828988119588499935,17855496525170634975,6317809746178426637,6246777412770460011,17494322593478105883,15117273524394645277,8609127732954115418,2167006653526515633,2284943173054715765,2283630355188620316,6607092594534063132,7052538189177754999,12618650815235730715,8554437920456928126,1979234214557153051,8607084634656834015,16661099751230917496,16497505242015644849,4554616066844694457,16686010039375737754,8124502196303931122,3347154578622544799,3527180276741452559,246365811]) s36_cfg s36_l_8 s36_n_8 rfl (by decide +kernel)
def s36_d_9 : List (List Nat) := (s36_d_9_0 ++ (s36_d_9_1 ++ s36_d_9_2))
theorem s36_l_9 : LevelN true s36_T 9 s36_d_9 := (LevelN_append s36_l_9_0 (LevelN_append s36_l_9_1 s36_l_9_2))
def s36_x_9 := toC16 s36_d_9
theorem s36_n_9 : 33 = s36_d_9.length := rfl
def s36_d_10 : List (List Nat) := [[w1,w2,w0,w5,w3,w4]]
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem s36_l_10 : LevelN true s36_T 10 s36_d_10 := levelStep_fast (nl := 33) (nx := s36_x_9) (decHints s36_P 51 [14320556992562445675,15473759949719465151,12896074510760859313,10445852782922505931,18433775015595822397,9363282421728939952,1085028727268359439,39183045375]) s36_cfg s36_l_9 s36_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 11 := lowSearch s36_B s36_l_10 (by decide +kernel)

def T_raw : Nat := 3978924751651404320
def wit : Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [0, 2]⟩, ⟨.and, [4, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [4, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [13, 12]⟩, ⟨.not, [10]⟩, ⟨.and, [9, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.or, [14, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := s36_T) (V := 13) (p0 := 5) (p1 := 7) (p2 := 15) (p3 := 63) (by decide +kernel) (by decide +kernel) s36_B (by change LowN true s36_R s36_T 11; exact s36_L) h hlt

end PEqualNP.Outside.V_meta_129076__k13

theorem PEqualNP.Outside.V_meta_129076__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978924751651404320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978924751651404320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129076__k13.upper, PEqualNP.Outside.V_meta_129076__k13.lower⟩
