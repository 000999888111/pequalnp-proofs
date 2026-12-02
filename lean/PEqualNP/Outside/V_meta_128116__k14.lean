import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_128116__k14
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

def s1_T : Nat := 3182967604875373612
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (170,3,[1,2],false) := mkSlice (w := 1) s1_B s0_B s0_L (by decide +kernel)
def s1_Z : List SliceD := [(170,3,[1,2],false)]
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := by
  intro s hs
  unfold s1_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s1_s_0
  exact absurd hs (by simp)
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [4,8,32]
def s1_QM : List Nat := [1,2,16,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s1_P_3 : List (List Nat) := [[0]]
def s1_d_3 : List (List Nat) := decS s1_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s1_P_3 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 4485090715960753726
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (85,3,[1,2],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
def s2_Z : List SliceD := [(85,3,[1,2],false)]
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := by
  intro s hs
  unfold s2_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s2_s_0
  exact absurd hs (by simp)
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,8,16,32]
def s2_QM : List Nat := [1,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 7 5 3 8 4681 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s2_P_3 : List (List Nat) := [[0]]
def s2_d_3 : List (List Nat) := decS s2_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s2_P_3 1 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s3_P_2 : List (List Nat) := []
def s3_d_2 : List (List Nat) := decS s3_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s3_P_2 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 772379121664133816
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (255,3,[0,2,1],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
def s4_Z : List SliceD := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,3,[0,2,1],false)]
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := by
  intro s hs
  unfold s4_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s4_s_2
  exact absurd hs (by simp)
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(2,[]),(1,[(1,0,2)]),(0,[])]
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,128,512,2048]
def s4_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xaaaaaaaaaaaaaaaa,0xffccffccffccffcc,0xcccccccccccccccc,0xf000f000f000f0,0xaa88aa88aa88aa88,0xfff0fff0fff0fff0]]
def s4_P_3 : List (List Nat) := []
def s4_d_3 : List (List Nat) := decS s4_W 2 [206783582308]
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s4_P_3 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
theorem s4_n_3 : 2 = s4_d_3.length := by decide +kernel
def s4_P_4 : List (List Nat) := [[5,2,4,1,3]]
def s4_d_4 : List (List Nat) := decS s4_W 3 [0x425571042531024,1]
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decH s4_P_4 6 [262945]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
theorem s4_n_4 : 3 = s4_d_4.length := by decide +kernel
def s4_P_5 : List (List Nat) := [[0,3,4,1,5,6]]
def s4_d_5 : List (List Nat) := decS s4_W 1 [66596]
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decH s4_P_5 6 [5517840]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4,8,32]
def s5_QM : List Nat := [1,16,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 4369 65535 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s5_P_2 : List (List Nat) := []
def s5_d_2 : List (List Nat) := decS s5_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decH s5_P_2 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 465566715463730806
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_1 : SliceProp true s6_R s6_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_s_2 : SliceProp true s6_R s6_T (15,3,[0,1],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
def s6_Z : List SliceD := [(21845,3,[1,2,3],false),(13107,3,[0,2,3],false),(15,3,[0,1],false)]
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
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,16,32,64,512,1024]
def s6_QM : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s6_P_4 : List (List Nat) := [[0]]
def s6_d_4 : List (List Nat) := decS s6_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s6_l_4 : LevelN true s6_T 4 s6_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s6_P_4 1 [0]) s6_cfg (LevelN_nil true s6_T 3) rfl rfl (by decide +kernel)
def s6_x_4 := toC16 s6_d_4
theorem s6_n_4 : 1 = s6_d_4.length := by decide +kernel
def s6_P_5 : List (List Nat) := [[0,3,1,2]]
def s6_d_5 : List (List Nat) := decS s6_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s6_l_5 : LevelN true s6_T 5 s6_d_5 := levelStep_fast (nl := 1) (nx := s6_x_4) (decH s6_P_5 4 [12816]) s6_cfg s6_l_4 s6_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T : Nat := 434041037028460038
def s7_R : List Nat := [0,1,2]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (15,3,[0,1],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
def s7_Z : List SliceD := [(15,3,[0,1],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4]
def s7_QM : List Nat := [1,8,16,32,64,128]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 63 2 6 64 65 4095 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s7_P_3 : List (List Nat) := [[0]]
def s7_d_3 : List (List Nat) := decS s7_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s7_P_3 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 7957419012188434030
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (240,3,[0,1],false) := mkSlice (w := 4) s8_B s0_B s0_L (by decide +kernel)
def s8_Z : List SliceD := [(240,3,[0,1],false)]
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := by
  intro s hs
  unfold s8_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s8_s_0
  exact absurd hs (by simp)
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64]
def s8_QM : List Nat := [1,16,128]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 7 5 3 8 4681 32767 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s8_P_3 : List (List Nat) := [[0]]
def s8_d_3 : List (List Nat) := decS s8_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s8_P_3 1 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 503847896420845310
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s9_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s9_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (21845,3,[1,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_3 : SliceProp true s9_R s9_T (13107,3,[0,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(65280,4,[0,1,2],false),(3855,4,[0,1,3],false),(21845,3,[1,2,3],false),(13107,3,[0,2,3],false)]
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
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(1,[]),(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,6,7,9,10],[0,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,64,128,512,1024]
def s9_QM : List Nat := [1,256,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xeeeeeeeeeeeeeeee]]
def s9_P_4 : List (List Nat) := [[0]]
def s9_d_4 : List (List Nat) := decS s9_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s9_P_4 1 [0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
theorem s9_n_4 : 1 = s9_d_4.length := by decide +kernel
def s9_P_5 : List (List Nat) := [[2,3,0,4,1]]
def s9_d_5 : List (List Nat) := decS s9_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 1) (nx := s9_x_4) (decH s9_P_5 7 [16843826]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 3382254929269763824
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,8,9),(1,8,10),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s10_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s10_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (34952,3,[2,3],false) := mkSlice (w := 3) s10_B s0_B s0_L (by decide +kernel)
def s10_Z : List SliceD := [(21845,4,[1,2,3],false),(65280,3,[0,1,2],false),(34952,3,[2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_2
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[]),(0,[(0,0,2)])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[4,5,6,7,9,10,11,13],[0,1,2,3,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [16,32,64,128,512,1024,2048,8192]
def s10_QM : List Nat := [1,2,4,8,256,4096,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xcc00cc00cc00cc00,0xf000f000f000f000,0xf000f000f000f00]]
def s10_P_4 : List (List Nat) := [[1,3]]
def s10_d_4 : List (List Nat) := decS s10_W 3 [0x1306521530521404,2]
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s10_P_4 3 [16]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
theorem s10_n_4 : 3 = s10_d_4.length := by decide +kernel
def s10_P_5 : List (List Nat) := [[1,0,4,5,2,6]]
def s10_d_5 : List (List Nat) := decS s10_W 1 [135940]
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 3) (nx := s10_x_4) (decH s10_P_5 7 [88285200]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T : Nat := 3377751260921868000
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_1 : SliceProp true s11_R s11_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s11_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_s_2 : SliceProp true s11_R s11_T (34952,3,[2,3],false) := mkSlice (w := 3) s11_B s0_B s0_L (by decide +kernel)
def s11_Z : List SliceD := [(61680,3,[0,1,3],false),(65280,3,[0,1,2],false),(34952,3,[2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_2
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(0,[]),(1,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[5,6,7,9,10,11,13],[0,1,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [32,64,128,512,1024,2048,8192]
def s11_QM : List Nat := [1,2,4,8,16,256,4096,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xf000f000f000f000]]
def s11_P_4 : List (List Nat) := [[1]]
def s11_d_4 : List (List Nat) := decS s11_W 1 [3293445]
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s11_P_4 1 [0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
def s11_x_4 := toC16 s11_d_4
theorem s11_n_4 : 1 = s11_d_4.length := by decide +kernel
def s11_P_5 : List (List Nat) := [[0,3,2,1]]
def s11_d_5 : List (List Nat) := decS s11_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 1) (nx := s11_x_4) (decH s11_P_5 4 [12816]) s11_cfg s11_l_4 s11_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 3378314219465354978
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s12_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (255,3,[2,0,1],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s12_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_3 : SliceProp true s12_R s12_T (17476,3,[2,3],false) := mkSlice (w := 2) s12_B s0_B s0_L (by decide +kernel)
def s12_Z : List SliceD := [(65280,3,[0,1,2],false),(255,3,[2,0,1],false),(3855,3,[3,0,1],false),(17476,3,[2,3],false)]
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
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(2,[]),(3,[]),(0,[]),(1,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[1,5,6,7,9,10,11,13],[0,2,3,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [2,32,64,128,512,1024,2048,8192]
def s12_QM : List Nat := [1,4,8,16,256,4096,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s12_P_5 : List (List Nat) := [[1,0,2,3]]
def s12_d_5 : List (List Nat) := decS s12_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s12_P_5 4 [12816]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 465838896131276290
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (16711935,6,[4,2,0,1],false) := mkSlice (w := 0) s13_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s13_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s13_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (252645135,6,[3,4,0,1],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_6 : SliceProp true s13_R s13_T (3342387,3,[4,0,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_7 : SliceProp true s13_R s13_T (1431633920,3,[1,2,3],false) := mkSlice (w := 16) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_8 : SliceProp true s13_R s13_T (13107,3,[3,0,2],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_9 : SliceProp true s13_R s13_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_10 : SliceProp true s13_R s13_T (855651072,3,[0,2,4],false) := mkSlice (w := 8) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_11 : SliceProp true s13_R s13_T (202116108,3,[3,4,0],false) := mkSlice (w := 2) s13_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_12 : SliceProp true s13_R s13_T (251658240,3,[0,1],false) := mkSlice (w := 24) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_13 : SliceProp true s13_R s13_T (1077952576,3,[3,4],false) := mkSlice (w := 6) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_14 : SliceProp true s13_R s13_T (538976288,3,[3,4],false) := mkSlice (w := 5) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_15 : SliceProp true s13_R s13_T (269488144,3,[3,4],false) := mkSlice (w := 4) s13_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_16 : SliceProp true s13_R s13_T (983040,3,[0,1],false) := mkSlice (w := 16) s13_B s0_B s0_L (by decide +kernel)
def s13_Z : List SliceD := [(16711935,6,[4,2,0,1],false),(4294901760,6,[0,1,2,3],false),(4278255360,6,[0,1,2,4],false),(252645135,6,[3,4,0,1],false),(1431655765,6,[1,2,3,4],false),(858993459,6,[0,2,3,4],false),(3342387,3,[4,0,2],false),(1431633920,3,[1,2,3],false),(13107,3,[3,0,2],false),(3855,3,[3,0,1],false),(855651072,3,[0,2,4],false),(202116108,3,[3,4,0],false),(251658240,3,[0,1],false),(1077952576,3,[3,4],false),(538976288,3,[3,4],false),(269488144,3,[3,4],false),(983040,3,[0,1],false)]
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
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[(0,2,3)]),(5,[]),(2,[]),(1,[]),(3,[]),(7,[]),(4,[(0,2,3)]),(1,[(3,0,1)]),(2,[(2,0,1)]),(4,[(3,2,3)]),(15,[]),(2,[(1,0,1)]),(8,[]),(0,[]),(11,[]),(0,[(1,2,3)]),(14,[]),(0,[(2,2,3)]),(0,[(1,1,3)]),(16,[]),(13,[]),(10,[]),(12,[]),(1,[(1,0,1)]),(4,[]),(9,[]),(6,[]),(3,[(3,2,3)]),(0,[(2,2,3),(1,1,3)]),(0,[(1,1,3),(0,0,4)]),(3,[(0,1,3)])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,9,10,11,12,13,14,15,17,18,20,21,22,25,26],[0,2,3,4,5,6,7,8,16,19,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,512,1024,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s13_QM : List Nat := [1,4,8,16,32,64,128,256,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 31 31 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffff0000ffff0000,0xf0f0f0f0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0xffffff00ffffff00,0xfafafafafafafafa,0xfcfc0000fcfc0000,0xff000000ff00,0xf000f000f000f000,0xff000000ff0000,0xff000000ff000000,0x8888888888888888,0x2222222222222222,0xf8f8f8f8f8f8f8f8],[0xf0f00000f0f00000,0x4444444444444444,0x3333000033330000,0xf000f000f000f0,0x5555000055550000,0xeeeeeeeeeeeeeeee,0xcccc0000cccc0000,0xfc00fc00fc00fc,0xfc00fc00fc00fc00,0xc0c0c0c0c0c0c0c,0xa0a0a0a0a0a0a0a,0xfafa0000fafa0000,0xaaaa0000aaaa0000,0x7777000077770000,0xf4f4f4f4f4f4f4f4,0xfcfc0000fcfc],[0xfcfcfc00fcfcfc00,0xfaaafaaafaaafaaa,0xf0f00000f0f0,0xfefe0000fefe0000,0x3030303030303030,0xfcccfcccfcccfccc,0xf0f00000f0f0000,0xfff00000fff0000,0xfcfc00fcfcfc00fc,0xfefefefefefefefe,0xe0e0e0e0e0e0e0e,0xf2f2f2f2f2f2f2f2,0x3232323232323232,0xcececececececece,0x5454545454545454,0xaeaeaeaeaeaeaeae],[0xf0f0fcfcf0f0fcfc,0x7777770077777700,0x8888ff888888ff88,0xf888f888f888f888,0xf8f80000f8f80000,0xfffcff00fffcff00,0xf000ff00f000ff00,0xcc00cc00cc00cc,0xffaaffaaffaaffaa,0xffccffccffccffcc,0xfafafa00fafafa00,0xfafa00fafafa00fa,0xfc000000fc0000,0xfc000000fc000000,0x300ff000300ff00,0xff0f0000ff0f0000],[0xf5f50000f5f50000,0xfafaf0f0fafaf0f0,0xf0fcf0fcf0fcf0fc,0xeeeeaaaaeeeeaaaa,0xfcfcf0f0fcfcf0f0,0xccccfcfcccccfcfc,0xbbbbaaaabbbbaaaa,0xf000f000f000f00,0xf8f8f800f8f8f800,0xf8f800f8f8f800f8,0xf800f800f800f800,0xf800f800f800f8,0xf8f80000f8f8,0x88f888f888f888f8,0xf4f40000f4f40000,0xf333f000f333f000],[0xc0cfcfc0c0cfcfc,0xaafaaafaaafaaafa,0xfafaaaaafafaaaaa,0xf5f5f0f0f5f5f0f0,0xf0ff0000f0ff0000,0xccfcccfcccfcccfc,0xfcfcccccfcfccccc,0xf3f3f0f0f3f3f0f0,0xfaaa0000faaa0000,0xfccc0000fccc0000,0xaa00aa00aa00aa,0xdcdcdcdcdcdcdcdc,0x5050505050505050,0x5500550055005500,0x3300330033003300,0xbabababababababa],[0xcc00cc00cc00cc00,0xaaaaeeeeaaaaeeee,0xcccc0000cccc,0xaaaafafaaaaafafa,0xff0fff00ff0fff00,0xf8f8f800f8f8f8,0xf800f8f8f800f8f8,0xfffeff00fffeff00,72337969519853312,0xfefefe00fefefe00,0xfefe00fefefe00fe,0xf4f4f400f4f4f400,0xf4f400f4f4f400f4,0x505ff000505ff00,0x303ff000303ff00,0xfcfcff00fcfcff00],[0xf8f88888f8f88888,0x8888f8f88888f8f8,0xf1f10000f1f10000,0xf2f20000f2f20000,0xf5f5f500f5f5f500,0xa0aff0a0a0aff0a,0xcc88ffaacc88ffaa,0x7733550077335500,0xfaaaf000faaaf000,0xaafa00f0aafa00f0,0xaa88ffccaa88ffcc,0x7755330077553300,0xf555f000f555f000,0x55f500f055f500f0,0xcfc0cfc0cfc0cfc,0xf3f3f300f3f3f300],[0xc0cff0c0c0cff0c,0xfcccf000fcccf000,0xccfc00f0ccfc00f0,0xf000fc00f000fc00,0xf000fc00f000fc,0x33f300f033f300f0,0xaafa0000aafa0000,0xccfc0000ccfc0000,0x7070707070707070,0xeeee0000eeee0000,0x1111000011110000,0xdddd0000dddd0000,0xbbbb0000bbbb0000,0xecececececececec,0x5f5f00005f5f0000,0xfa00fa00fa00fa00],[0xfa00fa00fa00fa,0xfafa0000fafa,0x505000005050000,0x8c8c8c8c8c8c8c8c,0xafaf0000afaf0000,0xeecceecceecceecc,0xfaf0faf0faf0faf0,0x55ff000055ff0000,0x3322332233223322,0xf0a0f0a0f0a0f0a,0xffaa0000ffaa0000,0xcceecceecceeccee,0xf0faf0faf0faf0fa,0xff550000ff550000,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0],[0xaaff0000aaff0000,0xeeeecccceeeecccc,0x3333222233332222,0xf0f0a0a0f0f0a0a,0xcccceeeecccceeee,0xf0f0fafaf0f0fafa,0xddddccccddddcccc,0xff55ff00ff55ff00,0xaa00ff00aa00ff00,0xeaeaeaeaeaeaeaea,0x3f3f00003f3f0000,0x303000003030000,0xf3f30000f3f30000,0x8a8a8a8a8a8a8a8a,0xcfcf0000cfcf0000,0xeeaaeeaaeeaaeeaa],[0xfcf0fcf0fcf0fcf0,0x33ff000033ff0000,0x5544554455445544,0xf0c0f0c0f0c0f0c,0xffcc0000ffcc0000,0xaaeeaaeeaaeeaaee,0xf030f030f030f030,0xff330000ff330000,0xbbaabbaabbaabbaa,0xf3f0f3f0f3f0f3f0,0xccff0000ccff0000,0x5555444455554444,0xf0f0c0c0f0f0c0c,0xaaaa2222aaaa2222,0xf0f03030f0f03030,0xff33ff00ff33ff00],[0xcc00ff00cc00ff00,0xaaa0aaa0aaa0aaa,0xccc0ccc0ccc0ccc,0x5550555055505550,0x3330333033303330,0xfff00000fff00000,0xafaaafaaafaaafaa,0xcfcccfcccfcccfcc,0x5555505055555050,0x3333303033333030,0xaaaa0a0aaaaa0a0a,0xcccc0c0ccccc0c0c,0xafafaaaaafafaaaa,0xcfcfcccccfcfcccc,0xffaaaaaaffaaaaaa,0xffccccccffcccccc],[0xfff0f0f0fff0f0f0,0x5555550055555500,0x3333330033333300,0xf0f0f000f0f0f00,0xaaaaffaaaaaaffaa,0xccccffccccccffcc,0xf0f0fff0f0f0fff0,0xaaffaaaaaaffaaaa,0xccffccccccffcccc,0xf0fff0f0f0fff0f0,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xffffaaaaffffaaaa,0xaaaa0000aaaa,0xc0c0c0c0c0c0c0c0,0xffffccccffffcccc],[0xfff0fff0fff0fff0,0xfffff0f0fffff0f0]]
def s13_P_4 : List (List Nat) := [[26]]
def s13_d_4 : List (List Nat) := decS s13_W 4 [0x531578b51574a095,0x635ab0531579b]
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s13_P_4 1 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
def s13_x_4 := toC16 s13_d_4
theorem s13_n_4 : 4 = s13_d_4.length := by decide +kernel
def s13_P_5 : List (List Nat) := [[16,22,20,31,32,33,34,29,25,21,12,19,26,28]]
def s13_d_5_0 : List (List Nat) := decS s13_W 60 [0x20a9096636919206,0xc420661bb4206369,0xd2063100d420631f,0x692020d096636910,0x2930d66169bb2063,0x6316920c1d616920,0x6900d2063169fc20,0x74a53169d1d20631,0xa09617424a096315,0x9631395749615404,0x6315749096631574,0x317428b631574929,0x6315ab05317429b6,0x315408b663519049,0x15409b6317a40496,0x40d09663ab42063,0x2009661aa4206342,0xd6e1d1aa42061aa4,0x102d42061aa420f1,0x59ea63112d42063,0x596635190596315,0x96635a19206317a4,0x122d4206150d4200,0x52a2063132d42063,0x52c2063151c20661,0x2042d631fa720631,0xa99531560d0512a4,0x920681920e953158,0x206cb58192066581,0x6182070d5357a19,0x6cb8f9420617a842,0xa8f942068f94203c,0xc420e961fa842067,132]
set_option maxHeartbeats 0 in
theorem s13_l_5_0 : LevelN true s13_T 5 s13_d_5_0 := levelStep_fast (nl := 4) (nx := s13_x_4) (decH s13_P_5 60 [0x1540181333801020,0x4163960190920543,0x1021290490196510,72638758964494704,5929]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5_1 : List (List Nat) := decS s13_W 4 [0x8420e9684205ce96,0x842061842052d6fa,5677]
set_option maxHeartbeats 0 in
theorem s13_l_5_1 : LevelN true s13_T 5 s13_d_5_1 := levelStep_fast (nl := 4) (nx := s13_x_4) (decH s13_P_5 2 [7]) s13_cfg s13_l_4 s13_n_4 rfl (by decide +kernel)
def s13_d_5 : List (List Nat) := (s13_d_5_0 ++ s13_d_5_1)
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := (LevelN_append s13_l_5_0 s13_l_5_1)
def s13_x_5 := toC16 s13_d_5
theorem s13_n_5 : 64 = s13_d_5.length := by decide +kernel
def s13_P_6 : List (List Nat) := [[16,22,20,19,12,5,26,14,21,25,0,27,18,28,29,85],[89,47,48,49,50,54,10,67,80,31,32,44,45,46,66,69],[73,30,79,81,87,90,33,36,37,38,39,51,52,53,55,56],[57,58,59,60,61,68,70,74,75,76,78,82,83,84,86,91],[34,35,6,40,41,42,43,62,63,64,65,15,17,71,72,77],[88,92,93,94,23]]
def s13_d_6_0 : List (List Nat) := decS s13_W 60 [0x6920a96316919206,0x209a631697920631,0x420731bb42063169,0x7631694207313969,0x9420297316942009,0xd6316910d206316,0x3169bb2063169202,0x96920631692030d6,0x2009663169206313,0x4a63169202963169,0x4a6315404a631742,0x514204a096139420,0x3139742497315749,0x4249097631742497,0x4963174249297317,0x7315790496315190,0x1540497313954049,0x9297315404909763,0x9731ab4206315404,0x142040d663419204,0x4206342049a90973,0xb63142082d63172d,0x6314209b6314208,0x2071aa420531aa42,0x6310b420731390b4,0x420297310b420097,0x1b73192d4206310b,0x6314201b73139420,0x1b297314201b097,0x7314c920ea73142,0xc14c920763419c92,0x20634c920a909736,0x31392b420731a2d4,0xb4200976312b4207,864989773132562]
set_option maxHeartbeats 0 in
theorem s13_l_6_0 : LevelN true s13_T 6 s13_d_6_0 := levelStep_fast (nl := 64) (nx := s13_x_5) (decH s13_P_6 427 [0x406060a145408020,0x540204684501a845,0x4190da4310904068,0x7cda13051980a201,0x90411a68c0119050,0x6045408020143011,0x50fa8080454060ea,0x5068540200b40684,0x54645ac049c1b50,0x4560bc50b8ea2805,0xc04204fa654cc065,0x3a092a010461b45d,0xa09040092a010140,0xa654560920941414,0x99892a0100964a53,0x2992b0189091b9a9,0xb91190a93a1193b,0xc9040820090104b6,0x910640420410106,0x6b019c9995b01489,0x9119016a94a1197b,0xa18b68b41604b20b,0xa19b9b8414060c90,0x5031340203140091,0x306585b52b858018,0xab4313067b53b656,0x30214131fcec40bb,0x310d01702000dab1,0x313014130170bb1,0x2070702710317031,0xd920d01042130310,0x171320214313d901,3328620037920]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_1 : List (List Nat) := decS s13_W 60 [0x5790596315190596,0x597313954059731,0x7315405909763154,0x40590a7315405929,0x9763140590a73139,0x590a2973140590a0,0x973142059ea73140,0xc142059763419205,0x206342059a909736,0x6315a79206315a19,0x395a42073150d420,0x200976315a420731,0x7315a420297315a4,0x1742897313974289,0x9297317428909763,0x13942891a7317428,0x1a09763142891a73,0x142891a297314289,0xa909763419208973,0x73152a206342089,0x7631572073139572,0x1572029731572009,0x4203b7312a20ba63,0x976314203b73139,0x14203b297314203b,0x4202976172a42073,0x296612a4206172a,0x207312a420612a42,0x7311c42063171c4,0x7312c42063172c42,0x144b207313944b20,0x2973144b2009763,0x61397c42063144b2,0x1b2d420617c42009,0x2d2d0631420c2d63,54159775458068]
set_option maxHeartbeats 0 in
theorem s13_l_6_1 : LevelN true s13_T 6 s13_d_6_1 := levelStep_fast (nl := 64) (nx := s13_x_5) (decH s13_P_6 250 [0x9e905a4970202120,0x214910497402124,0x14917202cb07e902,0xa020420202070170,0x140802012e9030d5,0xdb4313046404066a,0x90240d130296a141,0x301290db1650d012,0x9201290129020201,0x7a0320206a102022,0xeb7a352029941894,0x4b93135a90cfb020,0x2020202012313010,0x17a030130172017,0x1510103413060d13,0x32020fb1512020eb,0x1321020207210231,0x201250135d93410,197201]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_2 : List (List Nat) := decS s13_W 49 [0x8c79206318c19206,0x423a631f2d420631,0x3a6314203d06318a,0x190d423a6314280d,89336531163619427,0x2063142023d63142,0x631ca40b963133d4,0x394205b73142043d,0x5b0976314205b731,0x6314205b29731420,0x1579d90631519d90,0x51909961579d9053,0x58a2531579099631,0x20ea63152053d631,0x9207351920e96315,0x6a61581920631581,0x663519206151920,0x3152070d6315b0d2,0x7920e9635f979206,0x9206a61587920635,0x420e9635db205157,0x9420618f942063f9,0x4206a58f9420538f,0x420e9618420e96f9,0x20e96a58420e9538,0x9584207184206a64,418092549907]
set_option maxHeartbeats 0 in
theorem s13_l_6_2 : LevelN true s13_T 6 s13_d_6_2 := levelStep_fast (nl := 64) (nx := s13_x_5) (decH s13_P_6 295 [0x1212121503109020,0x2009201210101210,0x2103130321210103,0x601290212902020,0x1410304101030091,0x39a7031c7d9308a0,0x19a010123701212,0x403980393202401,0x323914135a43914,0xa1314090f9101702,0x592c10740202059a,0xe9c910102010f910,0x320103caa181010,72905337973252897,0x4c04104010702013,0x2021301040101594,0x1693020231231201,0xba70d302302ba5c3,0x906ccaf910379102,72341272545201439,0x307aa20131314101,9873]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6_3 : List (List Nat) := decS s13_W 54 [0x8420297158420097,0x842071584c420715,0x5c71584203c7cb15,0x613984206158420,0x2961842009661842,0x206184c420618420,0x5c6184203c6cb184,0x4205318420618420,0xa42063157a420718,0x4206315fa4207317,0x73139426b0731fa,0x1426b0097631426b,0xd420631426b02973,0xba53142073d63163,0xeb539c192053db20,0x731394ac2073ca40,0xbc19206314ac2029,0xd420631bc7920631,0x20631ca4d9063183,0x314c0dd90631493d,0xccd90531d0d4d906,0xa3d20517b7920514,0xdc0737b20b3d537b,0x3142dc0297313942,0xd420631e0d79206,0xc3d6318a42996316,0x2631f0d420631420,0x101d4206318af0d4,0xd3d0631ca01d4063,867393643884866]
set_option maxHeartbeats 0 in
theorem s13_l_6_3 : LevelN true s13_T 6 s13_d_6_3 := levelStep_fast (nl := 64) (nx := s13_x_5) (decH s13_P_6 278 [0x3017013597901702,0xc1072c20ca314021,0x7901701ba3720695,81980725201912665,0xa0d30202090d1321,0x2420343048a14201,0x1314121012343091,0x212034148a10420,0x3c03130141014313,0x130202cb6b691303,0x20c791303901069,0x1020130791339102,0x1720783010202012,0x413102101061702,0x109009109020b0d3,81347389809569801,0x412010101202021,81515597373644946,0x1214210101010101,1241850602002]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_d_6 : List (List Nat) := (((s13_d_6_0 ++ s13_d_6_1) ++ s13_d_6_2) ++ s13_d_6_3)
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := (LevelN_append (LevelN_append (LevelN_append s13_l_6_0 s13_l_6_1) s13_l_6_2) s13_l_6_3)
def s13_x_6 := toC16 s13_d_6
theorem s13_n_6 : 223 = s13_d_6.length := by decide +kernel
def s13_P_7 : List (List Nat) := [[16,22,20,19,12,5,3,10,26,4,21,23,13,1,14,6],[9,2,24,25,15,11,17,18,7,8,27,30,0,136,214,215],[73,74,75,76,188,197,52,53,54,55,56,57,58,59,60,61],[62,64,66,83,85,91,92,93,94,95,96,97,98,99,100,102],[104,112,113,114,115,116,117,118,119,120,121,123,124,125,126,168],[169,170,171,172,176,180,185,186,227,228,238,239,31,32,33,34],[36,37,38,39,44,45,46,47,48,49,50,51,78,79,80,81],[82,84,87,88,89,90,101,103,105,106,108,109,110,111,122,127],[128,129,130,131,132,133,134,135,141,142,143,144,145,146,151,152],[154,156,157,158,162,164,165,166,167,173,175,177,178,179,181,183],[184,187,189,190,191,192,193,194,195,196,198,199,200,201,206,207],[208,209,220,221,222,223,226,229,230,231,232,234,236,237,242,243],[244,246,35,40,41,42,43,63,65,67,68,69,70,71,72,77],[86,107,137,138,139,140,147,148,149,150,153,155,159,160,161,163],[174,182,202,203,204,205,210,211,212,213,216,217,218,219,224,225],[233,235,240,241,245,247,248,249,250,251,252,253]]
def s13_d_7_0 : List (List Nat) := decS s13_W 21 [0x5316920531694206,0x6314204a63120f3d,0x7315404963174249,0x2049a97314192049,0x9a73147920497314,0x1394204973142049,0x490976314204973,0xa631420492973142,0x314c92b96314c923,0x314201b6310b4206,0x42014d631404d206,54157869451057]
set_option maxHeartbeats 0 in
theorem s13_l_7_0 : LevelN true s13_T 7 s13_d_7_0 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 371 [0x10361d51d41d31d0,0xd91d81d71d2197d0,0xc7db7d0a7d4999a1,0x9e1dd1dc1db1dd7d,0x4150144999149990,0x49f1d99493514153,0xd512da90a90a902d,0xeadaf1d010090422,0xda02d010091b0bfa,0xe7d87b6b5b4b3b2b,0x2b020a918331d010,0xf7d1908b8045403a,0x9341d045403a0201,0x8d409b1903a0a911,0x3b020431351d0100,0x20118d53a081945,0x50531361d081954,0x3691691b1d71d469,0x44b69ea46912d418,0xc1d81d19548483a0,0x928d505150535153,0x198b2190195b5fa1,0x25138d505458053a,0x53d1d91d8543a085,0x86b50b822d515351,0x453a04791434049b,0x4794193e1da1d479,0x29472024847b791b,0x4294010990604904,0x58d48d0891039302,0x210301aa9a8a7a06,0x62d52d42d32d068d,0x730104294703717,72909746153210516,0xbb9072d295905917,10]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_1 : List (List Nat) := decS s13_W 22 [0x9c9207314c920a97,0x7314c9209a73147,0x314c920731394c92,0x20297314c9200976,0x206314c9206314c9,0x9631424d206312b4,0x6315405963142b95,0x419205973140590a,0x5973142059a9731,0x31420599a7314792,0x4205973139420597,0x2973142059097631,0x315a42063142059]
set_option maxHeartbeats 0 in
theorem s13_l_7_1 : LevelN true s13_T 7 s13_d_7_1 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 472 [0x30282d2959059707,0x70102bbc905917c9,0x90b9c95910740130,0x1302b9c959707205,0x4020246946902970,0x10b932d7a1202069,0xc9b959059414b917,0x229229195195b929,0x2d8a320205029020,0xb029029729729314,0x9c929b9029059c9a,0x9029029229022902,0x9858529b95902972,0xbbb9293152d9a352,0x597c90c902020229,0x379479479b9c9590,0x229c94143162daa,0x2c929b901070103,0xda2d92d0178d0103,73275862318591410,0xbcb0202009045402,0xc2c02021c0cfbebd,0x201201202025c4c3,0x90d2d559059cb020,0xe2d55905902026cd,0x27c0a05902012012,0x95db024012012020,0x59020201590d90a5,0x940595015012d90a,0x96916916992d1b96,0x202ceb469469414d,0x95d950ad95905920,0x95050a25313a2d52,0xc2525053cfb05251,0x90d90a5d905590a6,0x5d9590502025052d,0x4c0c585313b2d529,0x9020790a00a57cd9,0xc2d1c9794d955905,0xa5c1c47941431379,0x88d010303df2d050,0x43d33d23d13d21]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_2 : List (List Nat) := decS s13_W 21 [0x1742896314234d06,0x9208973142891a63,0x973142089a973141,0x420899a731479208,0x897313942089731,0x7314208909763142,0x444d206314208929,0x174263142054d631,0x23a63174211d63fb,0x720631742b963174,0x203b631720ba6315,870146753196820]
set_option maxHeartbeats 0 in
theorem s13_l_7_2 : LevelN true s13_T 7 s13_d_7_2 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 300 [0x20904f942493212,0xcdccc20bcac9c8c2,0x202183f2d2020fce,0x2000d804f9401a0,0x1a211904f9401a2,0x421303d202010d19,0x8402021a08191a20,0xd4b941a0f9210819,0x4694834041404113,0x1948481a0420cc8c,0x190f9119323d1929,0xc9c1951952192f90,0x1901a00d190202d,0x8282020f92f94f98,0x333d82981941a080,0x410decac8585f918,0x191a042020414240,0xbc479419343d4c94,0x10101701320248fc,0x212121210901010,72341272342302738,0x53d0e904920202da,0x209950d40d30d20d,0x20202090163d030,0x2a3d93d83d73d072,50532400]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_3 : List (List Nat) := decS s13_W 21 [0x2a420731742074d7,0x84d7312a4206317,0x73142094d631742,0x7631742073139742,0x1742029731742009,0x31742063144b2063,0xfb1421a6317c4206,0x4201a73142b91a63,0x976314201a73139,0x14201a297314201a,0x421d0531421d2063,211537941809]
set_option maxHeartbeats 0 in
theorem s13_l_7_3 : LevelN true s13_T 7 s13_d_7_3 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 359 [0x1302121010201302,0x130c3db3d2101303,0x1020263d53d01020,0x3130101010140102,92887983088024848,0x4a03930891010102,0x7a420d313698cea1,0x59cfa3136931073d,0x8a19130d01012121,0xdd3db3d13521083d,0x10202101010a8d98,0xc0bc8db8d1010910,0x313593d9a840d15a,0xc1b3131091032020,0x791a3daa450d179b,0x20202990e3dc3d1,0x124d14d04df3d202,0x2020991014a01302,0x3010101014010210,0x10103044d34d1031,0x369469f3d4102010,0x1313cc6934d16931,0x8d51053151904d53,0x1010912105251dcd,0xd51020250521e8d5,0x9131ec44d5315814,0x17947924d4320217,0x102102102101fc79,0x4912102101201212,4313846281]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_4 : List (List Nat) := decS s13_W 19 [0x52031d63142b4d06,0xd4206314c4d20631,0x4d631420e4d631d4,0x3fb142099731420f,0x5d142063142005d6,0xd420631425d20631,0x206345d142063135,0x63165d420631455d,0x2041d997314275d0,0x420631485d206314,54159731995020]
set_option maxHeartbeats 0 in
theorem s13_l_7_4 : LevelN true s13_T 7 s13_d_7_4 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 147 [0x2712020204901212,0x2039932032373927,0x1212010128923993,72379270437863938,0x9721210101012101,0x1210199121012178,0x323203230392012,0x23030209d0232303,0x429420272123270,0x101014a01364d54d,1052707]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_5 : List (List Nat) := decS s13_W 21 [0x3aa9731419203a7,0xa731479203a73142,0x4203a29731394203,0xa5d63142095d631,0x206314b5d2063142,0x6314d5d20631c5d4,0xd1420b9731a0d420,0x9731420f5db973e5,0x20b951d730c1420b,0xb9731420b9997314,0x1420b9a973141920,0x20b973147920b973,0x31420b929731394]
set_option maxHeartbeats 0 in
theorem s13_l_7_5 : LevelN true s13_T 7 s13_d_7_5 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 259 [0x203154d21219da92,0x129da9172a9274d1,0x210120312184d212,0x294d104164d204a4,0x1614313431313414,0x1a91431414793213,0x6210210102026012,0x202010216217672,0x9013a4d045420202,0x505010105301019,0x120139d201010303,0x9403230320249d02,0x1049020312992074,0x231059da90642623,0xda910b4d10109910,0x3023101099010169,0x991041a4d0299101,0x1434134313134140,0x61a9431414301013]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_6 : List (List Nat) := decS s13_W 18 [0x42016d631406d206,0xc15406314205b631,0x54d90631540eb630,0x5192063154099631,0x57920631520ec631,0xf9420731520da631,0x9420535f94206315,0x20e96315420e973f,0x5842073420e95354,49]
set_option maxHeartbeats 0 in
theorem s13_l_7_6 : LevelN true s13_T 7 s13_d_7_6 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 277 [0x9012121017013020,0xdd4dc4d202020200,0x9012092121f4de4,0xd020101039101010,0x1209210680d70d60,0xb2b2101a0d90d202,0x901201205d090c,0x2160d0210e934909,0x89b0d15d79de990d,0xc0de9045d35d25d3,0xb210120255de9490,0x3009012012090db3,0x9a0d20180d70d021,0x75d165d30e989d0,0xe9060146e0d1d0d4,0x302021412020985d,0x30ba303130e93009,0x89ba65d0e920295d,0x2392c5d3b5da5d03,0x2021e92032303903,0xd5d10ba1010b0d1,0x5d75d20139bab0d2,0x2101289206d1f5de,0xd0d425d009420101,0x10e5d10a5d303130,0x46d36d26d16d0ca]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_7 : List (List Nat) := decS s13_W 20 [0x531842061584206,0x6a63154206a71842,0x26d614206a515420,0x731395420731420,0x7315420097631542,0x31426b0631542029,0x3136d42063154206,0x40990a630c1400a6,0xa731394200a731,0x7314200a09763142,13222545961]
set_option maxHeartbeats 0 in
theorem s13_l_7_7 : LevelN true s13_T 7 s13_d_7_7 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 399 [0xd99d6ca35dd0d020,0xdb5d95d2c9db9da9,0x20202012020f5dd5,0x102a101012020213,0x6d66d56d1031302a,0x2020202020286d7,0xd02a02a02a02a202,0x91020adf9de9dd9,85815581711882753,0x16acae0d02010ca1,0x6206d10c5d345d02,0x5a03930891031012,0x4d7a6920deb4b16a,0x3e9109143134312c,0x30dfb5b56d16d131,72366625840748709,0x30109c0d11912121,72810874769581777,0xd101091010121201,0xd9a540d0c6b4ad3a,0x6d36d13e918181e4,0xb313109103130307,0x141f4daa7950d1c7,0x202490286d46d134,0x6db6da6d96d02020,0x910393009009201c,81100119506311688,0x3130101010149012,0xd412021212123210,0x313412c431346996,0x101031191519a6d5,72366561700457753,81381596167934489,0x314c8318158b6d51,0x1479c6d431403021,5572]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_8 : List (List Nat) := decS s13_W 20 [0x14261d5314261d06,0x456d206314246d53,0xbada63120baec631,0x20631466d2063120,0x63142086d63176d4,0x42096d634271d0a9,0x1420631420a6d631,0x2063142c6d063b6d,0xd205319c205319c4,0xeb63e6d1420631d6,0x3142f6d06341920]
set_option maxHeartbeats 0 in
theorem s13_l_7_8 : LevelN true s13_T 7 s13_d_7_8 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 156 [81347505522024466,0x2100999121021012,0xd6d1012010101210,0x9303037390707120,0x303493034930233,0x1210101012108903,0x7890701212101012,0x12012189f0d10101,0x17890901f0d89490,0x4910101210149090,0x21001d1010f0d101,50537360]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_9 : List (List Nat) := decS s13_W 21 [0x417d2063107d4206,0xbc4206314ac20631,0x92d9073142099631,0x73142d90a973141,0x4792d906314792d9,0x42d907142d909a61,0xd63142d902973139,0x3142037d63142027,0x14281d5314281d06,0x17b4206314247d53,0x3157d205317b2053,87931523542]
set_option maxHeartbeats 0 in
theorem s13_l_7_9 : LevelN true s13_T 7 s13_d_7_9 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 202 [0x307323230303230,0xd0f6d29e6d020701,0x21016a5a01317d07,0x7d0107ad87012031,0x1a960d027d82310,0x101037d19018ad19,0x17d025a401a90a93,99546583246601537,0x602a80d02a06a2a,0x131469e6d402a11d,85902739281449747,0x14a931479f6d4343,0x6017101012062106,0x9914960130106017,0x2618913921d10149,0x21daad9ad1649601,0x1021d10149601306]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_10 : List (List Nat) := decS s13_W 21 [0x1e0d42063142dc06,0x997367d14209973,0x141920997314277d,0x209973142099a973,0x7313942099731479,0x18a4206314209929,0x314287d5318a4253,0x531ca40531ca4206,0x631420ea6314097d,0x31420a7d66341920,0x7d1420631420b7d6,3385106171452]
set_option maxHeartbeats 0 in
theorem s13_l_7_10 : LevelN true s13_T 7 s13_d_7_10 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 230 [0xdf957d0702020202,0x321014901377d067,0x5923232323121212,0x491287d120312bad,0x149121cad59190d2,0x77d20491212a9312,0x957d41a0d2491201,0x13141a9314313136,0xa9317967d4324202,0xdad0390174d03901,0x87d1031005d09101,0x739299101ead3909,0x27d201d390392121,0x2312121fad203921,0x210bd01d3909b4d1,0x1010121017390491,0x915d1d2d72d43912,0x10c0d100d6cab8b3,0x3130313232323030,79886707466440720,1]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_11 : List (List Nat) := decS s13_W 20 [0x6c14206314c0d206,0x2d7d063420a90963,0x4206314e7d206314,0x63190d420631b0d,0x631420da631d0d42,0x142008d631420f7d,0x42a1d53142a1d063,0x4cc206314218d531,0x1428d05314cc0531,0x48d206314238d063,0x3b1d420da6314]
set_option maxHeartbeats 0 in
theorem s13_l_7_11 : LevelN true s13_T 7 s13_d_7_11 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 166 [0x9212bd28937d212,0x1010121e2d82d412,0x10d7cbb9b1018912,0x355d121321010102,0x124a01394d010101,73928559424950802,0x1206210101391891,85674027741503506,0x2991631060130106,0x13211d6213216213,0x1d62132631260962,72643178488946833,69047746817]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7_12 : List (List Nat) := decS s13_W 15 [0x4db20da63b1d4205,0x58d1420634db2053,0xd14206368d142063,0x98d63142088d6378,0x631420a8d631420,0x314c8d2063142b8d,0x42e8d0631d8d4206,0xd4206314f8d20631,12553]
set_option maxHeartbeats 0 in
theorem s13_l_7_12 : LevelN true s13_T 7 s13_d_7_12 := levelStep_fast (nl := 223) (nx := s13_x_6) (decH s13_P_7 89 [0x8910121021012012,0xd85d039012392101,88137956845494742,0x2689210601068901,0x9063901018901621,0x9101639263921063,69561495571]) s13_cfg s13_l_6 s13_n_6 rfl (by decide +kernel)
def s13_d_7 : List (List Nat) := ((((((((((((s13_d_7_0 ++ s13_d_7_1) ++ s13_d_7_2) ++ s13_d_7_3) ++ s13_d_7_4) ++ s13_d_7_5) ++ s13_d_7_6) ++ s13_d_7_7) ++ s13_d_7_8) ++ s13_d_7_9) ++ s13_d_7_10) ++ s13_d_7_11) ++ s13_d_7_12)
theorem s13_l_7 : LevelN true s13_T 7 s13_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append s13_l_7_0 s13_l_7_1) s13_l_7_2) s13_l_7_3) s13_l_7_4) s13_l_7_5) s13_l_7_6) s13_l_7_7) s13_l_7_8) s13_l_7_9) s13_l_7_10) s13_l_7_11) s13_l_7_12)
def s13_x_7 := toC16 s13_d_7
theorem s13_n_7 : 260 = s13_d_7.length := by decide +kernel
def s13_P_8 : List (List Nat) := [[16,4,3,20,1,13,24,22,2,19,10,47,50,99,180,35],[36,37,38,39,40,41,42,43,44,45,46,51,52,53,54,55],[56,57,58,59,62,63,64,65,66,67,68,69,70,71,72,75],[76,77,78,79,80,81,82,83,84,87,88,89,90,91,92,100],[101,102,103,105,107,108,109,110,111,112,117,122,131,134,135,136],[137,138,139,148,149,150,151,152,153,154,155,159,160,161,162,163],[164,165,166,181,182,183,184,186,188,189,190,191,192,193,198,199],[203,212,218,219,220,221,222,223,224,225,234,239,240,241,242,243],[251,258,264,31,32,33,34,48,49,60,61,73,74,85,86,93],[94,95,96,97,98,104,106,113,114,115,116,118,119,120,121,123],[124,125,126,127,128,129,130,132,133,140,141,142,143,144,145,146],[147,156,157,158,167,168,169,170,171,172,173,174,175,176,177,178],[179,185,187,194,195,196,197,200,201,202,204,205,206,207,208,209],[210,211,213,214,215,216,217,226,227,228,229,230,231,232,233,235],[236,237,238,244,245,246,247,248,249,250,252,253,254,255,256,257],[259,260,261,262,263,265,266,267,268,269,270,271,272,273,274,275],[276,277,278,279,280,281,282,283,284,285,286,287,288,289,290]]
def s13_d_8_0 : List (List Nat) := decS s13_W 19 [0x314c920631420496,0x3142089631420596,0x31742063142019d6,0x142031d6314201a6,0xb142063142029d63,0x41d63142011d63f,0x4206314203a63142,0x963142049d639d31,0x6314259d0631420b,0x314200a6315420]
set_option maxHeartbeats 0 in
theorem s13_l_8_0 : LevelN true s13_T 8 s13_d_8_0 := levelStep_fast (nl := 260) (nx := s13_x_7) (decH s13_P_8 639 [0x5484c3d1b3da3d46,0x8979469646d3d424,0x6f9e9d9c9b9a9990,0x1a0300a303034604,0xe3d2901303030306,0xf3d1950819805191,0x5a4a3a2a39021920,0x6104daa69a8a7a6a,0xca0ba6414d626568,0xb0bfaea3030303da,0x124daa45b4b3b2b1,0xb6b34634d4245484,0xab9b08b403030307,0x1444d6fbebdbcbbb,0x703706154d621518,0xc03160166b69073,0x5c4c3c0302c301c3,0x303030364d042904,0xd80574d010101016,0xb4d20a4d94d5084,0x64c4d69c8c7c6c49,0xc617bd4d626568ac,0x1010130303030ccb,0xdac100dfcecdc010,0x121518105d4f4de4,0x10d073073161015d,0x5d6425d673703701,0x919536545d62513,0x48076586bc0c0093,0x8765d8120d7055d8,0x8195d6485d68275d,0x7371983651ca5d62,0x5d5251c5d54b5d58,0x30d090500965650d,0xd656861f5d64e5d6,0x93193193622c0a40,0xd3270d60d50d321,0x40d2620709090d28,0x16d21706d2420970,0x282136d2426d6825,0xd040272370932625,0x5014956d01043946,0xba1a06576d80866d,0xa0d026260606cc3c,0xde0d0d0dc0d2b0d,0x4686d111d201d02f,0x6d42151814073073,0x610d4cca7907419,0x140303030a6d3629,0x41d0331d021d3014,0x1d01061d1451d303,0x6db6d91d01081d17,0x7df6de6d80d6d5c,0x2047d37d27d17d50,0xda1d59077d67d57d,0x1d4687d4d1dc1db1,0x303da97d424548e,0x10102df1d4140303,0x2d32d22d12d01010,4]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_1 : List (List Nat) := decS s13_W 19 [0x14271d0631420ba6,0x1420eb630c142063,0x42d9063142051d63,0x91d669d31420631,0x9206314209963142,0xa96379d142063141,0x20631420ec631420,0xa689d31420631479,0x631420da6314209,0x6314206313942]
set_option maxHeartbeats 0 in
theorem s13_l_8_1 : LevelN true s13_T 8 s13_d_8_1 := levelStep_fast (nl := 260) (nx := s13_x_7) (decH s13_P_8 568 [0x8e1d1c7d6b7da7d1,0x307315c0d7d12151,0xd52d137037014107,0x9195046e7d40962,0xd54508d4251f7d40,0xa0d7318d86830972,0x817374584f1d21d3,0xd4648d8238d8728d,0x88d42878d168d58,0x782d845431d07198,0x8d5251a8d58698d5,0x945453b0d09353b,0x19019046c8d4093,0x2d454841d8d40219,0xc2db2d0a2d4241d9,0x303d2f2d0e2d2d2d,0x2437093e8d262097,0x9d2825f8d21792d,0xd149d39d429d619d,0x7242070902528259,0x13263969d363213d,0xd83889d5315979d3,0x3c0d230d20d34599,0x3d2424343402d51d,0x3d253d3243d33d32,0xb9da9d18bea2a896,0x9d1d0d750d5c9d16,0x82d561df9d14e9dd,0x750ad125123d7a2d,0x480731ad8683573d,0x23ad875813702ad8,0xad128145ad164ad8,0xd760d89bfa3a996,0x75133d7b2d72d81e,0x5848ad567ad583d8,0x2d71d0730739ad52,0xb4aa97515370375,0x70d0970916aad1ab,0x970981d14bad1f0d,0x18143d13dd2dc2d0,0xad26207371293d15,0x93d217dad242370c,0xd10bd6fadead1825,0xb9251813bd42bd1b,0x912097091bb1b5a,0x94bd06021e2d2097,0xd75024595bd04064,0x9bd58bd7807bd86b,0x3762d91d0730731,0xb2b6ac9092121737,0x980d56abd5dc6cc,0xd54bbd512da1d01d,0x285751cbd553d7f2,0xec7c09db3b7ad957,0x2db1d09dbd262097,0x21773debd8420972,42098621]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8_2 : List (List Nat) := decS s13_W 2 [0x3142029631420096]
set_option maxHeartbeats 0 in
theorem s13_l_8_2 : LevelN true s13_T 8 s13_d_8_2 := levelStep_fast (nl := 260) (nx := s13_x_7) (decH s13_P_8 62 [0x512cd241cd260cd2,0x7fc8c09eb4b8ae92,0x5209732dc1d09209,0x44cd863cd825283d,0x9fb5b9af95815cd8,0xd11d90d09700d9c0,0x2863d03d09742dd1]) s13_cfg s13_l_7 s13_n_7 rfl (by decide +kernel)
def s13_d_8 : List (List Nat) := ((s13_d_8_0 ++ s13_d_8_1) ++ s13_d_8_2)
theorem s13_l_8 : LevelN true s13_T 8 s13_d_8 := (LevelN_append (LevelN_append s13_l_8_0 s13_l_8_1) s13_l_8_2)
def s13_x_8 := toC16 s13_d_8
theorem s13_n_8 : 40 = s13_d_8.length := by decide +kernel
def s13_P_9 : List (List Nat) := [[31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46],[47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62],[63,64,65,66,67,68,69,70]]
def s13_d_9 : List (List Nat) := decS s13_W 1 [3228165]
set_option maxHeartbeats 0 in
theorem s13_l_9 : LevelN true s13_T 9 s13_d_9 := levelStep_fast (nl := 40) (nx := s13_x_8) (decH s13_P_9 40 [0x9291909876543210,0x9a99989796959493,0xa2a1a0af9e9d9c9b,0xaaa9a8a7a6a5a4a3,246262955]) s13_cfg s13_l_8 s13_n_8 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def s14_T : Nat := 7990070607710678754
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3855,3,[3,0,1],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (255,3,[2,0,1],false) := mkSlice (w := 0) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (34952,3,[2,3],false) := mkSlice (w := 3) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (61440,3,[0,1],false) := mkSlice (w := 12) s14_B s0_B s0_L (by decide +kernel)
def s14_Z : List SliceD := [(3855,3,[3,0,1],false),(255,3,[2,0,1],false),(34952,3,[2,3],false),(61440,3,[0,1],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_3
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(3,[]),(0,[]),(2,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,5,6,7,9,10,11,13,14],[0,2,3,4,8,12,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384]
def s14_QM : List Nat := [1,4,8,16,256,4096,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 4 4 127 9 7 128 72624976668147841 9223372036854775807 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xff00ff00ff00ff00,0xf0f0f0f0f0f0f0f0,0xc0c0c0c0c0c0c0c0,0xcc00cc00cc00cc00,0x3f003f003f003f00,0x30f030f030f030f0,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c,0xcc00cc00cc00cc]]
def s14_P_4 : List (List Nat) := []
def s14_d_4 : List (List Nat) := decS s14_W 2 [54221632258149]
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s14_P_4 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 2 = s14_d_4.length := by decide +kernel
def s14_P_5 : List (List Nat) := [[0,2,1,3,4,5]]
def s14_d_5 : List (List Nat) := decS s14_W 8 [0x4052310095231085,0x521019421404231,0x310294315042315]
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 2) (nx := s14_x_4) (decH s14_P_5 44 [0x2010131010121010,72340173897076752,17661258039555]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
theorem s14_n_5 : 8 = s14_d_5.length := by decide +kernel
def s14_P_6 : List (List Nat) := [[2,0,4,5,6,7,8,9,10,11]]
def s14_d_6 : List (List Nat) := decS s14_W 1 [143620]
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 8) (nx := s14_x_5) (decH s14_P_6 18 [0x9187061540130120,256]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 9404222468949967490
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (170,3,[1,2],true) := mkSlice (w := 1) s15_B s0_B s0_L (by decide +kernel)
def s15_Z : List SliceD := [(170,3,[1,2],true)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,7],[0,2,3,4,5,6])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,128]
def s15_QM : List Nat := [1,4,8,16,32,64]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 63 2 6 64 65 4095 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s15_P_3 : List (List Nat) := [[0]]
def s15_d_3 : List (List Nat) := decS s15_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s15_P_3 1 [0]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 11065513130780039568
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (3855,4,[3,0,1],false) := mkSlice (w := 0) s16_B s15_B s15_L (by decide +kernel)
def s16_Z : List SliceD := [(3855,4,[3,0,1],false)]
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := by
  intro s hs
  unfold s16_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s16_s_0
  exact absurd hs (by simp)
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [16,128,256,2048,4096,32768]
def s16_QM : List Nat := [1,2,4,8,32,64,512,1024,8192,16384]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s16_P_4 : List (List Nat) := [[0]]
def s16_d_4 : List (List Nat) := decS s16_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s16_P_4 1 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 2893606913523066920
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (170,3,[1,2],false) := mkSlice (w := 1) s17_B s0_B s0_L (by decide +kernel)
def s17_Z : List SliceD := [(170,3,[1,2],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [8,32]
def s17_QM : List Nat := [1,2,4,16,64,128]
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

def s18_T : Nat := 504119492972838402
def s18_R : List Nat := [0,1,2,3,4]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s18_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (1431655765,6,[1,2,3,4],false) := mkSlice (w := 0) s18_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s18_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s18_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (2863311530,5,[3,4,1,2],true) := mkSlice (w := 1) s18_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_6 : SliceProp true s18_R s18_T (1145324612,4,[3,4,2],false) := mkSlice (w := 2) s18_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_7 : SliceProp true s18_R s18_T (4278190080,4,[0,1,2],false) := mkSlice (w := 24) s18_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_8 : SliceProp true s18_R s18_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
def s18_Z : List SliceD := [(252645135,7,[0,1,3,4],false),(1431655765,6,[1,2,3,4],false),(4294901760,6,[0,1,2,3],false),(4278255360,6,[0,1,2,4],false),(858993459,6,[0,2,3,4],false),(2863311530,5,[3,4,1,2],true),(1145324612,4,[3,4,2],false),(4278190080,4,[0,1,2],false),(286331153,4,[2,3,4],false)]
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
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(4,[]),(0,[]),(3,[]),(2,[]),(0,[(1,0,1)]),(8,[]),(3,[(1,0,1)]),(0,[(3,0,2)]),(6,[]),(0,[(3,0,3)]),(0,[(3,1,2)]),(0,[(3,1,3)]),(1,[(0,2,3)]),(4,[(0,2,3)]),(0,[(0,2,3)]),(5,[]),(7,[]),(2,[(1,0,1)]),(1,[(3,2,3)]),(0,[(3,0,2),(2,3,4)]),(0,[(3,0,3),(2,2,4)]),(1,[(2,2,3)]),(0,[(3,1,2),(2,3,4)]),(0,[(3,1,3),(2,2,4)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26],[0,2,3,4,5,6,7,8,16,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,67108864]
def s18_QM : List Nat := [1,4,8,16,32,64,128,256,65536,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 25 25 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xeeeeeeeeeeeeeeee,0xff000000ff000000,0xaaff0000aaff0000,0xaa00ff00aa00ff00,0xccff0000ccff0000,0xcc00ff00cc00ff00,0x5500550055005500,0x5555000055550000,0x3300330033003300,0x3333000033330000]]
def s18_P_6 : List (List Nat) := [[9,17,16,6,23,24,19,20,21,22,18]]
def s18_d_6 : List (List Nat) := decS s18_W 5 [0x6432170643625107,0x643209106432108,4399385]
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s18_P_6 51 [0x1730362621901320,0x8092092128303172,0x505014014040401,1377537]) s18_cfg (LevelN_nil true s18_T 5) rfl rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 5 = s18_d_6.length := by decide +kernel
def s18_P_7 : List (List Nat) := [[9,17,16,6,8,10,5,0,4,11,12,15,25,3,1,18],[7,26,27,28,29,13,14]]
def s18_d_7 : List (List Nat) := decS s18_W 6 [0x6432102964325106,0x6432104964321039,0x43621064321059]
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 5) (nx := s18_x_6) (decH s18_P_7 108 [0x3030303630202060,0x2120430279693960,0x214013494724789,0x1351257209921253,0x9a901030901580,0xb901019010904959,0xd939c91198590193,0x2910131291210129,385]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
def s18_x_7 := toC16 s18_d_7
theorem s18_n_7 : 6 = s18_d_7.length := by decide +kernel
def s18_P_8 : List (List Nat) := [[0,1,2,3,4,25,26,27,28,29,30]]
def s18_d_8 : List (List Nat) := decS s18_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s18_l_8 : LevelN true s18_T 8 s18_d_8 := levelStep_fast (nl := 6) (nx := s18_x_7) (decH s18_P_8 21 [0x4183127406302150,54628873]) s18_cfg s18_l_7 s18_n_7 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 9 := lowSearch s18_B s18_l_8 (by decide +kernel)

def s19_T : Nat := 3237242608391356160
def s19_R : List Nat := [0,1,2,3,4]
def s19_E : List (Nat × Nat × Nat) := [(0,20,21),(1,16,18),(2,17,21),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (2863311530,7,[3,4,1,2],false) := mkSlice (w := 1) s19_B s14_B s14_L (by decide +kernel)
def s19_Z : List SliceD := [(2863311530,7,[3,4,1,2],false)]
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := by
  intro s hs
  unfold s19_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s19_s_0
  exact absurd hs (by simp)
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[8,9,10,11,12,13,14,15,18,19,21,22,23,26,27,29],[0,1,2,3,4,5,6,7,16,17,20,24,25,28,30,31])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912]
def s19_QM : List Nat := [1,2,4,8,16,32,64,128,65536,131072,1048576,16777216,33554432,268435456,1073741824,2147483648]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s19_P_7 : List (List Nat) := [[0]]
def s19_d_7 : List (List Nat) := decS s19_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s19_l_7 : LevelN true s19_T 7 s19_d_7 := levelStep_fast (nl := 0) (nx := []) (decH s19_P_7 1 [0]) s19_cfg (LevelN_nil true s19_T 6) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 8 := lowSearch s19_B s19_l_7 (by decide +kernel)

def s20_T : Nat := 7668058320836127338
def s20_R : List Nat := [0,1,2]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (204,3,[0,2],false) := mkSlice (w := 2) s20_B s0_B s0_L (by decide +kernel)
def s20_Z : List SliceD := [(204,3,[0,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,32,64]
def s20_QM : List Nat := [1,4,16,128]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s20_P_3 : List (List Nat) := [[0]]
def s20_d_3 : List (List Nat) := decS s20_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s20_P_3 1 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 1880844493789993498
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (51,3,[0,2],false) := mkSlice (w := 0) s21_B s0_B s0_L (by decide +kernel)
def s21_Z : List SliceD := [(51,3,[0,2],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,8,16]
def s21_QM : List Nat := [1,4,32,64,128]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 3 5 32 1057 32767 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]]
def s21_P_3 : List (List Nat) := [[0]]
def s21_d_3 : List (List Nat) := decS s21_W 1 [8451]
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s21_P_3 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 1941081057943100144
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s22_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (34952,3,[2,3],false) := mkSlice (w := 3) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(13107,4,[2,0,3],false),(65280,4,[0,1,2],false),(34952,3,[2,3],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(2,[]),(1,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [16,32,64,128,512,2048,4096]
def s22_QM : List Nat := [1,2,4,8,256,1024,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 3 3 511 7 9 512 18049651735527937 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s22_P_5 : List (List Nat) := [[1,2,0]]
def s22_d_5 : List (List Nat) := decS s22_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 0) (nx := []) (decH s22_P_5 5 [66064]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T : Nat := 9406474303123915402
def s23_R : List Nat := [0,1,2,3]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (43690,4,[3,2,1],true) := mkSlice (w := 1) s23_B s1_B s1_L (by decide +kernel)
def s23_Z : List SliceD := [(43690,4,[3,2,1],true)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,7,9,15],[0,2,4,5,6,8,10,11,12,13,14])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,128,512,32768]
def s23_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s23_P_4 : List (List Nat) := [[0]]
def s23_d_4 : List (List Nat) := decS s23_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s23_P_4 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 9870352142957185274
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
def s24_Z : List SliceD := []
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := fun _ h => by cases h
def s24_C : List (Nat × List (Nat × Nat × Nat)) := []
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,64,128,2048,32768]
def s24_QM : List Nat := [1,4,256,512,1024,4096,8192,16384]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s24_P_3 : List (List Nat) := []
def s24_d_3 : List (List Nat) := decS s24_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s24_P_3 0 []) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 11065541855521321904
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (4278255360,6,[4,2,1,0],true) := mkSlice (w := 8) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (16711935,5,[2,0,1,4],false) := mkSlice (w := 0) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (65535,4,[2,0,3,1],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (168430090,4,[3,1,4],false) := mkSlice (w := 1) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (252641280,4,[3,0,1],false) := mkSlice (w := 16) s25_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (15728880,4,[4,1,0],true) := mkSlice (w := 4) s25_B s1_B s1_L (by decide +kernel)
def s25_Z : List SliceD := [(4278255360,6,[4,2,1,0],true),(16711935,5,[2,0,1,4],false),(65535,4,[2,0,3,1],false),(168430090,4,[3,1,4],false),(252641280,4,[3,0,1],false),(15728880,4,[4,1,0],true)]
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
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(5,[]),(0,[(0,0,3)]),(0,[(3,0,3)]),(4,[]),(0,[]),(3,[]),(2,[]),(1,[(0,1,3)])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[4,5,7,8,9,12,13,15,20,23,24,27,28,31],[0,1,2,3,6,10,11,14,16,17,18,19,21,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,128,256,512,4096,8192,32768,1048576,8388608,16777216,134217728,268435456,2147483648]
def s25_QM : List Nat := [1,2,4,8,64,1024,2048,16384,65536,131072,262144,524288,2097152,4194304,33554432,67108864,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 8 8 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_W : List (List Nat) := [[0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xaaaa0000aaaa0000,0x8888888888888888,0xeeeecccceeeecccc,0x4444cccc4444cccc,0x2222222222222222,0x2222aaaa2222aaaa,0x8888aaaa8888aaaa,0xaaaa0000aaaa,0xcccc0000cccc0000,0x3333000033330000,0xf000f000f000f00]]
def s25_P_4 : List (List Nat) := []
def s25_d_4 : List (List Nat) := decS s25_W 3 [0x5685107565410765,16]
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decH s25_P_4 0 []) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
theorem s25_n_4 : 3 = s25_d_4.length := by decide +kernel
def s25_P_5 : List (List Nat) := [[5,3,6,8,9,10,1,0,7]]
def s25_d_5 : List (List Nat) := decS s25_W 9 [0x5410256641026096,0x2386410723610256,0x235861072356410,0x1023296410231961,4]
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 3) (nx := s25_x_4) (decH s25_P_5 24 [72412143608479793,538989190]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
theorem s25_n_5 : 9 = s25_d_5.length := by decide +kernel
def s25_P_6 : List (List Nat) := [[6,3,5,1,0,8,9,10,11,12,13,14,2,15,16]]
def s25_d_6 : List (List Nat) := decS s25_W 8 [0x6410230964102366,0x3395102355410235,0x2359641024936102,275472012304]
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 9) (nx := s25_x_5) (decH s25_P_6 79 [0x4345765201043425,99697158140350480,0x2372322919013201,0x4301049202392121,0x1010430159201010,74768]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
theorem s25_n_6 : 8 = s25_d_6.length := by decide +kernel
def s25_P_7 : List (List Nat) := [[4,5,3,8,9,10,11,12,0,13,14,15]]
def s25_d_7 : List (List Nat) := decS s25_W 1 [4260405]
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 8) (nx := s25_x_6) (decH s25_P_7 19 [0x9209018172650413,141569]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 768629787012544696
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (4278255360,6,[0,1,2,4],false) := mkSlice (w := 8) s26_B s4_B s4_L (by decide +kernel)
def s26_Z : List SliceD := [(4278255360,6,[0,1,2,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4,5,7,11,12,13,15,17,19,21,23,25,27],[0,1,2,6,8,9,10,14,16,18,20,22,24,26,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16,32,128,2048,4096,8192,32768,131072,524288,2097152,8388608,33554432,134217728]
def s26_QM : List Nat := [1,2,4,64,256,512,1024,16384,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s26_P_6 : List (List Nat) := [[0]]
def s26_d_6 : List (List Nat) := decS s26_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s26_l_6 : LevelN true s26_T 6 s26_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s26_P_6 1 [0]) s26_cfg (LevelN_nil true s26_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 7 := lowSearch s26_B s26_l_6 (by decide +kernel)

def s27_T : Nat := 465839978463035134
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,20,28),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s27_B s6_B s6_L (by decide +kernel)
def s27_Z : List SliceD := [(4294901760,6,[0,1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1)]),(0,[(3,0,1)]),(0,[(0,0,2)]),(0,[(1,0,2)]),(0,[(2,0,2)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,1,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,20,21,22,25,26],[0,8,16,19,23,24,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def s27_QM : List Nat := [1,256,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 24 24 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]]
def s27_P_6 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[16,17,18,19,20,21,22,23]]
def s27_d_6 : List (List Nat) := decS s27_W 1 [4399365]
set_option maxHeartbeats 0 in
theorem s27_l_6 : LevelN true s27_T 6 s27_d_6 := levelStep_fast (nl := 0) (nx := []) (decH s27_P_6 24 [0x9291909876543210,0x9a99989796959493,245210267]) s27_cfg (LevelN_nil true s27_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 7 := lowSearch s27_B s27_l_6 (by decide +kernel)

def s28_T : Nat := 3381691970726276846
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (61680,3,[0,1,3],false) := mkSlice (w := 4) s28_B s5_B s5_L (by decide +kernel)
def s28_Z : List SliceD := [(61680,3,[0,1,3],false)]
theorem s28_Z_ok : ∀ s ∈ s28_Z, SliceProp true s28_R s28_T s := by
  intro s hs
  unfold s28_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s28_s_0
  exact absurd hs (by simp)
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s28_QM : List Nat := [1,16,256,4096,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
def s28_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s28_P_3 : List (List Nat) := [[0]]
def s28_d_3 : List (List Nat) := decS s28_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s28_P_3 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 12298392341016521388
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s29_B s3_B s3_L (by decide +kernel)
def s29_Z : List SliceD := [(3855,3,[0,1,3],false)]
theorem s29_Z_ok : ∀ s ∈ s29_Z, SliceProp true s29_R s29_T s := by
  intro s hs
  unfold s29_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s29_s_0
  exact absurd hs (by simp)
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s29_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
def s29_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]]
def s29_P_3 : List (List Nat) := [[0]]
def s29_d_3 : List (List Nat) := decS s29_W 1 [205060]
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decH s29_P_3 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def stop_T : Nat := 5353208662133271040
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,12,14),(2,10,14),(3,1,9),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (17361641481138401520,10,[4,5,3,1,0],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (14757395258967641292,9,[4,5,3,0,2],false) := mkSlice (w := 2) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (71777214294589695,8,[1,0,2,4,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (18446462603027742720,8,[2,0,5,3,1],true) := mkSlice (w := 16) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,3,4,2,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12297829382473034410,7,[4,5,3,1,2],false) := mkSlice (w := 1) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (57421771435671756,7,[4,5,0,2],false) := mkSlice (w := 2) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (225176545447116,6,[5,3,0,2],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (264913582878960,6,[5,3,0,1],false) := mkSlice (w := 4) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (18374686483949813760,6,[1,5,0,2],false) := mkSlice (w := 24) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3435973836,6,[4,3,0,2],false) := mkSlice (w := 2) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (18374966855136706560,6,[1,4,0,2],false) := mkSlice (w := 40) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (11574427654092267680,6,[4,5,3,1],false) := mkSlice (w := 5) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3472328296227680304,6,[0,3,4,5],false) := mkSlice (w := 4) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (9838263505978427528,6,[4,5,3,2],false) := mkSlice (w := 3) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (187647121205930,4,[5,3,1,2],false) := mkSlice (w := 1) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (868082074056920076,4,[0,4,3,5],false) := mkSlice (w := 2) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (17293822573129236480,4,[1,5,0],false) := mkSlice (w := 28) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (264913582817280,4,[0,1,3],false) := mkSlice (w := 36) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374686479671623680,4,[1,0,2],false) := mkSlice (w := 56) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (50529027,3,[0,4,3],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (1145324612,3,[2,4,3],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (19140590478557252,3,[2,4,5],false) := mkSlice (w := 2) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (61440,3,[0,1],false) := mkSlice (w := 12) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (52224,3,[0,2],false) := mkSlice (w := 10) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (3422552064,3,[0,2],false) := mkSlice (w := 26) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (224300372066304,3,[0,2],false) := mkSlice (w := 42) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (57420895248973824,3,[0,2],false) := mkSlice (w := 50) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (36029346783166592,3,[4,5],false) := mkSlice (w := 7) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (9007336695791648,3,[4,5],false) := mkSlice (w := 5) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(17361641481138401520,10,[4,5,3,1,0],false),(14757395258967641292,9,[4,5,3,0,2],false),(71777214294589695,8,[1,0,2,4,5],false),(18446462603027742720,8,[2,0,5,3,1],true),(3689348814741910323,7,[0,3,4,2,5],false),(12297829382473034410,7,[4,5,3,1,2],false),(57421771435671756,7,[4,5,0,2],false),(225176545447116,6,[5,3,0,2],false),(264913582878960,6,[5,3,0,1],false),(18374686483949813760,6,[1,5,0,2],false),(3435973836,6,[4,3,0,2],false),(18374966855136706560,6,[1,4,0,2],false),(11574427654092267680,6,[4,5,3,1],false),(3472328296227680304,6,[0,3,4,5],false),(9838263505978427528,6,[4,5,3,2],false),(187647121205930,4,[5,3,1,2],false),(868082074056920076,4,[0,4,3,5],false),(17293822573129236480,4,[1,5,0],false),(264913582817280,4,[0,1,3],false),(18374686479671623680,4,[1,0,2],false),(50529027,3,[0,4,3],false),(1145324612,3,[2,4,3],false),(19140590478557252,3,[2,4,5],false),(61440,3,[0,1],false),(52224,3,[0,2],false),(3422552064,3,[0,2],false),(224300372066304,3,[0,2],false),(57420895248973824,3,[0,2],false),(36029346783166592,3,[4,5],false),(9007336695791648,3,[4,5],false)]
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
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(1,[]),(0,[]),(0,[(0,3,4)]),(14,[]),(0,[(2,3,4)]),(0,[(3,2,4)]),(0,[(0,2,4)]),(0,[(1,2,4)]),(0,[(2,2,4)]),(0,[(0,0,4)]),(0,[(2,0,4)]),(0,[(3,0,4)]),(0,[(3,1,4)]),(0,[(0,1,4)]),(0,[(2,1,4)]),(0,[(0,2,3)]),(0,[(3,2,3)]),(0,[(0,0,3)]),(0,[(0,1,3)]),(0,[(3,1,3)]),(0,[(2,0,2)]),(0,[(1,0,2)]),(0,[(2,1,2)]),(0,[(3,1,2)]),(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(1,0,1)]),(0,[(3,0,1)]),(0,[(0,3,4),(1,2,5)]),(0,[(3,2,4),(2,3,5)]),(0,[(0,0,3),(2,4,5)]),(0,[(0,1,3),(2,4,5)]),(0,[(0,3,4),(1,1,5)]),(0,[(3,1,3),(2,4,5)]),(0,[(0,3,4),(2,1,5)]),(0,[(0,3,4),(0,0,4)]),(0,[(0,3,4),(3,0,4)]),(0,[(0,3,4),(0,1,4)]),(0,[(3,1,4),(0,3,4)]),(0,[(0,3,4),(2,0,2)]),(0,[(0,3,4),(1,1,2)]),(0,[(0,3,4),(2,1,2)]),(0,[(0,3,4),(0,0,1)]),(1,[(1,0,1)]),(0,[(0,3,4),(1,0,1)]),(0,[(0,3,4),(2,0,1)]),(0,[(0,3,4),(3,0,1)]),(0,[(2,3,4),(1,2,5)]),(3,[]),(0,[(2,3,4),(1,1,5)]),(0,[(2,3,4),(2,1,5)]),(1,[(3,0,3)]),(1,[(3,1,3)]),(0,[(2,3,4),(2,0,2)]),(0,[(2,3,4),(1,1,2)]),(0,[(2,3,4),(2,1,2)]),(0,[(2,3,4),(0,0,1)]),(0,[(2,3,4),(1,0,1)]),(0,[(2,3,4),(2,0,1)]),(0,[(2,3,4),(3,0,1)]),(0,[(2,0,2),(2,4,5)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(2,1,5)]),(0,[(0,2,4),(0,0,4)]),(0,[(1,0,4)]),(0,[(0,2,4),(3,0,4)]),(0,[(0,2,4),(0,1,4)]),(0,[(2,1,4),(0,2,4)]),(0,[(1,1,4)]),(0,[(0,2,4),(3,1,4)]),(0,[(0,2,4),(0,0,1)]),(0,[(0,2,4),(1,0,1)]),(0,[(0,2,4),(2,0,1)]),(0,[(0,2,4),(3,0,1)]),(0,[(1,2,4),(0,1,5)]),(0,[(1,2,4),(3,1,5)]),(0,[(3,2,4),(1,3,5)]),(0,[(2,1,2),(0,4,5)]),(0,[(3,2,4),(1,1,5)]),(0,[(3,2,4),(2,1,5)]),(0,[(3,2,4),(1,1,2)]),(0,[(3,1,2),(3,2,4)]),(0,[(2,2,4),(1,0,5)]),(0,[(2,2,4),(2,0,5)]),(0,[(2,2,4),(1,1,5)]),(0,[(2,2,4),(2,1,5)]),(0,[(2,2,4),(0,1,4)]),(0,[(2,2,4),(0,0,1)]),(0,[(2,2,4),(1,0,1)]),(0,[(2,2,4),(2,0,1)]),(0,[(2,2,4),(3,0,1)]),(0,[(0,0,4),(1,2,5)]),(0,[(0,0,4),(1,1,5)]),(0,[(2,0,1),(2,4,5)]),(0,[(0,0,4),(2,1,5)]),(0,[(0,0,4),(0,2,3)]),(0,[(0,0,4),(1,0,2)]),(0,[(0,1,2)]),(0,[(0,0,4),(1,0,1)]),(0,[(1,0,4),(3,2,5)]),(0,[(1,0,4),(0,1,5)]),(0,[(1,0,4),(3,1,5)]),(27,[]),(0,[(3,0,4),(1,2,5)]),(0,[(3,0,4),(1,1,5)]),(0,[(3,0,4),(2,1,5)]),(0,[(0,1,4),(3,0,4)]),(0,[(3,0,4),(3,1,4)]),(0,[(0,2,3),(3,0,4)]),(0,[(0,1,3),(3,0,4)]),(0,[(3,1,3),(3,0,4)]),(0,[(2,0,2),(3,0,4)]),(0,[(3,0,4),(0,1,2)]),(0,[(3,1,2),(3,0,4)]),(0,[(2,0,1),(3,0,4)]),(0,[(2,0,4),(1,2,5)]),(0,[(2,0,4),(1,1,5)]),(0,[(0,1,4),(3,1,4)]),(0,[(0,1,4),(1,2,5)]),(0,[(0,1,4),(1,1,4)]),(0,[(0,1,4),(0,2,3)]),(0,[(3,0,3)]),(0,[(3,0,3),(0,1,4)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(2,1,2),(0,1,4)]),(0,[(1,1,4),(3,2,5)]),(0,[(3,1,4),(2,3,5)]),(0,[(2,1,4),(3,1,4)]),(0,[(0,2,3),(3,1,4)]),(0,[(3,0,3),(3,1,4)]),(0,[(0,1,3),(3,1,4)]),(0,[(3,0,2),(3,1,4)]),(0,[(3,1,4),(1,1,2)]),(0,[(2,1,2),(3,1,4)]),(0,[(2,1,4),(2,2,5)]),(0,[(0,2,3),(2,4,5)]),(0,[(0,2,3),(2,0,5)]),(0,[(0,2,3),(1,1,5)]),(0,[(0,2,3),(1,1,2)]),(0,[(0,2,3),(0,0,1)]),(0,[(0,2,3),(1,0,1)]),(0,[(2,0,1),(0,2,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(3,2,3),(1,1,2)]),(0,[(0,0,3),(1,2,5)]),(0,[(0,0,3),(1,1,5)]),(0,[(0,0,3),(2,1,5)]),(0,[(3,0,3),(2,4,5)]),(0,[(3,0,3),(1,2,5)]),(0,[(3,0,3),(1,1,5)]),(0,[(3,0,3),(2,1,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(3,1,3),(1,2,5)]),(0,[(0,0,2),(2,4,5)]),(0,[(0,0,2),(1,1,5)]),(0,[(0,0,2),(2,1,5)]),(0,[(1,0,2),(0,4,5)]),(0,[(0,0,1),(1,2,5)]),(0,[(3,1,2),(1,0,2)]),(0,[(1,0,2),(0,1,5)]),(0,[(3,0,2),(2,4,5)]),(0,[(3,0,2),(1,1,5)]),(0,[(3,0,2),(2,1,5)]),(0,[(3,0,2),(1,1,2)]),(0,[(2,0,2),(2,1,5)]),(0,[(0,1,2),(2,4,5)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2),(1,1,2)]),(0,[(3,1,2),(2,4,5)]),(0,[(3,1,2),(1,0,5)]),(0,[(3,1,2),(2,0,5)]),(0,[(3,1,2),(2,1,2)]),(0,[(2,1,2),(1,4,5)]),(0,[(2,1,2),(0,0,1)]),(0,[(2,1,2),(2,0,1)]),(0,[(0,0,1),(2,2,5)]),(0,[(0,0,1),(1,0,1)]),(0,[(1,0,1),(0,4,5)]),(0,[(2,0,1),(1,2,5)]),(0,[(2,0,1),(3,0,1)]),(0,[(2,3,4),(1,0,2)]),(0,[(0,3,4),(1,0,2)]),(3,[(3,1,4),(0,1,4)]),(6,[]),(7,[]),(0,[(2,3,4),(0,3,4),(1,0,1)]),(4,[(1,2,4)]),(5,[(1,0,1)]),(4,[(2,2,4)]),(0,[(2,3,4),(0,3,4),(2,0,1)]),(3,[(0,1,4)]),(0,[(0,3,4),(2,1,5),(1,2,6)]),(6,[(0,0,2)]),(0,[(0,3,4),(0,0,4),(1,1,6)]),(0,[(0,3,4),(0,0,4),(1,0,1)]),(0,[(0,3,4),(3,0,4),(1,1,6)]),(0,[(2,0,1),(0,3,4),(3,0,4)]),(6,[(2,1,2)]),(0,[(3,1,4),(1,2,5)]),(0,[(0,3,4),(1,0,2),(1,1,2)]),(0,[(0,3,4),(0,0,1),(1,0,2)]),(0,[(0,3,4),(1,0,2),(3,1,6)]),(0,[(0,3,4),(2,0,2),(1,1,6)]),(0,[(3,0,1),(2,0,2),(0,3,4)]),(0,[(0,3,4),(1,1,2),(0,4,6)]),(0,[(1,1,2),(0,3,5)]),(6,[(0,1,3)]),(0,[(0,3,4),(0,0,1),(1,1,2)]),(0,[(0,3,4),(2,0,1),(1,1,2)]),(0,[(2,1,2),(2,4,5)]),(0,[(2,1,2),(0,3,4),(2,0,1)]),(0,[(0,0,1),(2,4,5)]),(0,[(0,3,4),(0,0,1),(2,4,6)]),(0,[(0,3,4),(0,0,1),(1,2,6)]),(0,[(0,3,4),(1,0,1),(0,4,6)]),(0,[(0,3,4),(1,0,1),(3,2,6)]),(0,[(0,3,4),(2,0,1),(2,4,6)]),(0,[(0,3,4),(2,0,1),(1,2,6)]),(0,[(3,0,1),(2,4,5)]),(0,[(0,3,4),(3,0,1),(2,4,6)]),(0,[(0,3,4),(3,0,1),(1,2,6)]),(0,[(2,3,4),(0,0,4),(1,1,6)]),(0,[(0,0,4),(2,3,4),(1,0,1)]),(0,[(2,3,4),(3,0,4),(1,1,6)]),(0,[(2,0,1),(3,0,4),(2,3,4)]),(0,[(2,3,4),(0,2,3),(1,1,2)]),(0,[(2,3,4),(0,2,3),(1,0,1)]),(0,[(2,0,1),(2,3,4),(0,2,3)]),(0,[(2,3,4),(1,0,2),(3,5,6)]),(0,[(2,3,4),(1,0,2),(1,1,2)]),(0,[(2,3,4),(0,0,1),(1,0,2)]),(0,[(2,3,4),(1,0,2),(3,1,6)]),(3,[(3,1,4)]),(0,[(2,0,2),(2,3,4),(1,5,6)]),(0,[(2,3,4),(2,0,2),(1,1,6)]),(0,[(3,0,1),(2,0,2),(2,3,4)]),(0,[(2,3,4),(1,1,2),(0,4,6)]),(0,[(2,3,4),(0,0,1),(1,1,2)]),(0,[(2,3,4),(2,0,1),(1,1,2)]),(0,[(2,1,2),(2,3,4),(1,5,6)]),(0,[(2,1,2),(2,3,4),(2,0,1)]),(0,[(2,3,4),(0,0,1),(1,5,6)]),(0,[(2,3,4),(0,0,1),(2,4,6)]),(0,[(2,3,4),(0,0,1),(1,2,6)]),(0,[(2,3,4),(1,0,1),(0,4,6)]),(0,[(2,3,4),(1,0,1),(3,2,6)]),(0,[(2,0,1),(2,3,4),(1,5,6)]),(0,[(2,3,4),(2,0,1),(2,4,6)]),(0,[(2,3,4),(2,0,1),(1,2,6)]),(0,[(2,3,4),(3,0,1),(2,4,6)]),(0,[(2,3,4),(3,0,1),(1,2,6)]),(0,[(0,1,4),(0,2,4),(1,1,6)]),(0,[(3,1,4),(0,2,4),(2,1,6)]),(19,[]),(0,[(0,2,4),(0,0,4),(1,2,6)]),(0,[(0,2,4),(3,0,4),(1,2,6)]),(0,[(2,0,4),(2,1,5)]),(0,[(0,2,4),(0,1,4),(1,2,6)]),(0,[(0,2,4),(3,1,4),(1,2,6)]),(0,[(0,2,4),(3,1,4),(1,1,2)]),(0,[(2,1,4),(1,2,5)]),(0,[(0,2,4),(2,1,4),(1,2,6)]),(0,[(2,1,4),(1,0,5)]),(0,[(2,1,4),(2,0,5)]),(0,[(1,1,2),(0,2,4),(2,5,6)]),(0,[(0,2,4),(1,1,2),(0,3,6)]),(0,[(0,2,4),(0,0,1),(1,1,2)]),(0,[(0,2,4),(2,0,1),(1,1,2)]),(0,[(0,2,4),(0,0,1),(1,5,6)]),(0,[(0,2,4),(0,0,1),(1,2,6)]),(0,[(2,0,1),(0,2,4),(1,5,6)]),(0,[(0,2,4),(2,0,1),(2,4,6)]),(0,[(0,2,4),(3,0,1),(2,4,6)]),(0,[(0,2,4),(3,0,1),(1,2,6)]),(12,[]),(0,[(1,1,2),(3,2,4),(2,3,6)]),(0,[(3,1,2),(3,2,4),(2,3,6)]),(0,[(1,1,2),(2,4,5)]),(0,[(0,1,4),(2,2,4),(1,1,6)]),(0,[(2,2,4),(0,0,1),(1,5,6)]),(0,[(2,2,4),(0,0,1),(1,2,6)]),(0,[(2,0,1),(2,2,4),(1,5,6)]),(0,[(2,2,4),(2,0,1),(2,4,6)]),(0,[(2,2,4),(3,0,1),(2,4,6)]),(0,[(0,2,3),(0,0,4),(1,2,6)]),(0,[(0,0,4),(0,2,3),(1,5,6)]),(0,[(0,2,3),(2,1,5)]),(18,[]),(0,[(0,1,4),(3,0,4),(1,1,6)]),(0,[(3,1,4),(3,0,4),(2,1,6)]),(0,[(3,0,4),(2,1,5),(1,2,6)]),(0,[(3,0,4),(0,2,3),(1,5,6)]),(0,[(3,0,4),(0,2,3),(1,1,6)]),(0,[(3,0,4),(0,2,3),(2,1,6)]),(0,[(3,0,4),(0,1,3),(1,5,6)]),(0,[(3,0,4),(2,0,2),(1,1,6)]),(3,[(3,2,3)]),(0,[(0,2,3),(0,1,4),(1,2,6)]),(0,[(0,1,4),(1,1,4),(3,5,6)]),(0,[(0,1,4),(0,2,3),(1,5,6)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,1,4),(0,2,3),(1,0,6)]),(0,[(0,1,4),(0,2,3),(1,1,6)]),(0,[(0,1,4),(0,2,3),(1,1,2)]),(0,[(3,1,4),(0,2,3),(1,5,6)]),(0,[(3,1,4),(0,2,3),(1,0,6)]),(0,[(3,1,4),(0,2,3),(2,1,6)]),(0,[(0,2,3),(3,1,4),(1,1,2)]),(26,[]),(0,[(3,1,4),(3,0,2),(2,1,6)]),(0,[(2,1,4),(1,2,5),(0,3,6)]),(0,[(2,1,4),(1,2,5),(3,3,6)]),(0,[(1,1,2),(0,2,3),(2,4,6)]),(0,[(1,1,2),(0,2,3),(1,0,6)]),(0,[(0,2,3),(2,1,5),(2,4,6)]),(0,[(1,1,2),(0,2,3),(2,1,6)]),(0,[(0,2,3),(1,1,2),(0,4,6)]),(0,[(0,2,3),(1,1,2),(3,4,6)]),(0,[(0,2,3),(0,0,1),(1,1,2)]),(0,[(2,0,1),(0,2,3),(1,1,2)]),(0,[(0,2,3),(0,0,1),(1,5,6)]),(0,[(0,2,3),(0,0,1),(1,2,6)]),(0,[(2,0,1),(0,2,3),(1,5,6)]),(0,[(0,2,3),(3,0,1),(1,2,6)]),(13,[]),(0,[(3,0,3),(1,1,5),(0,4,6)]),(0,[(3,0,3),(2,1,5),(2,4,6)]),(0,[(3,0,3),(2,1,5),(1,2,6)]),(0,[(1,1,2),(1,0,2),(0,4,6)]),(0,[(3,1,2),(1,0,2),(0,4,6)]),(0,[(1,0,2),(0,0,1),(2,4,6)]),(0,[(3,0,2),(1,1,5),(0,4,6)]),(0,[(3,0,2),(2,1,5),(2,4,6)]),(0,[(1,1,2),(3,0,2),(2,1,6)]),(8,[]),(0,[(0,1,2),(1,1,2),(3,5,6)]),(0,[(1,1,2),(3,4,5)]),(0,[(1,1,2),(3,4,5),(3,3,5)]),(2,[(0,2,4),(0,1,5)]),(0,[(0,1,4),(1,1,2)]),(0,[(2,1,3),(1,1,2)]),(0,[(1,1,2),(2,1,2),(2,4,6)]),(0,[(1,1,2),(0,0,1),(2,4,6)]),(0,[(1,1,2),(2,0,1),(2,4,6)]),(0,[(3,1,2),(2,1,2),(2,4,6)]),(0,[(2,1,2),(0,0,1),(2,4,6)]),(0,[(2,1,2),(2,0,1),(2,4,6)]),(0,[(1,0,1),(0,0,1),(2,4,6)]),(0,[(0,0,1),(1,2,5),(0,4,6)]),(0,[(0,0,1),(1,2,5),(3,4,6)]),(0,[(0,0,1),(1,2,5),(0,3,6)]),(0,[(0,0,1),(1,0,1),(3,5,6)]),(0,[(1,0,1),(3,2,5),(2,4,6)]),(0,[(2,0,1),(1,2,5),(0,4,6)]),(0,[(3,0,1),(1,2,5),(0,4,6)]),(0,[(1,0,2),(1,1,2)]),(4,[(1,1,4)]),(0,[(0,0,1),(1,0,2)]),(0,[(1,0,2),(3,1,5)]),(0,[(2,0,2),(1,1,5)]),(0,[(3,0,1),(2,0,2)]),(0,[(0,0,1),(1,1,2)]),(0,[(2,0,1),(1,1,2)]),(14,[(0,0,1),(1,2,4)]),(0,[(1,0,1),(3,2,5)]),(0,[(3,0,1),(1,2,5)]),(0,[(0,3,4),(0,0,1),(1,0,2),(1,1,2)]),(0,[(1,1,2),(0,4,5),(0,3,6)]),(0,[(0,0,1),(1,2,5),(0,3,4),(2,6,7)]),(6,[(0,1,2)]),(10,[]),(21,[]),(24,[]),(0,[(0,2,3),(2,3,4),(1,1,2),(3,6,7)]),(0,[(2,3,4),(0,2,3),(1,1,2),(0,4,7)]),(0,[(2,0,1),(2,3,4),(0,2,3),(1,1,2)]),(0,[(1,1,2),(2,3,4),(1,0,2),(3,6,7)]),(0,[(2,3,4),(0,0,1),(1,0,2),(1,1,2)]),(22,[]),(0,[(1,1,2),(2,3,4),(2,5,6)]),(0,[(2,3,4),(0,0,1),(1,2,6),(3,5,7)]),(0,[(1,1,2),(0,4,5),(0,2,4),(2,5,7)]),(0,[(0,2,4),(1,1,2)]),(0,[(0,2,4),(1,1,2),(3,4,6)]),(0,[(0,2,4),(1,1,2),(0,4,6)]),(0,[(0,2,4),(1,1,2),(3,3,6)]),(0,[(0,2,4),(1,1,2),(2,0,1),(2,4,7)]),(11,[]),(0,[(2,2,4),(0,0,1),(1,2,6),(0,4,7)]),(15,[]),(9,[]),(0,[(0,1,4),(1,1,4),(3,5,6),(1,0,7)]),(0,[(0,1,4),(1,1,4),(3,5,6),(3,0,7)]),(0,[(0,1,4),(1,1,2),(0,2,3),(1,0,7)]),(0,[(1,1,2),(3,1,4),(0,2,3),(1,6,7)]),(0,[(3,1,4),(1,1,2),(0,2,3),(1,0,7)]),(0,[(2,1,3),(0,2,3),(1,1,6)]),(0,[(0,2,3),(1,1,5),(0,4,6)]),(0,[(1,1,2),(0,2,3),(2,1,6),(2,4,7)]),(0,[(0,2,3),(1,1,2),(0,4,6),(2,3,7)]),(0,[(0,2,3),(1,1,2),(3,3,6)]),(0,[(1,1,2),(0,2,3),(0,0,1),(1,6,7)]),(0,[(1,1,2),(2,0,1),(0,2,3),(1,6,7)]),(0,[(1,0,2),(1,1,2),(0,0,1),(2,4,7)]),(0,[(1,1,2),(3,0,2),(2,1,6),(2,4,7)]),(0,[(1,1,2),(0,4,5),(3,4,5)]),(0,[(1,1,2),(1,3,4),(0,5,6)]),(0,[(1,1,2),(0,4,5),(0,3,5)]),(0,[(1,1,2),(0,4,5),(3,3,6)]),(0,[(1,1,2),(0,4,5),(2,3,6)]),(29,[]),(1,[(1,1,2),(0,4,5),(2,3,6)]),(0,[(1,1,2),(3,3,5),(0,3,5)]),(17,[]),(0,[(0,0,1),(1,2,5),(0,4,6),(3,4,6)]),(0,[(0,0,1),(1,0,2),(1,1,2)]),(0,[(1,1,2),(3,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(3,3,5),(0,4,5)]),(0,[(1,1,2),(3,4,5),(0,3,5)]),(0,[(0,2,4),(0,1,4),(1,1,2)]),(23,[]),(16,[]),(20,[]),(0,[(1,1,2),(0,4,5),(0,3,5),(1,6,7)]),(0,[(1,1,2),(0,4,5),(3,3,6),(0,3,5)]),(28,[]),(25,[])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[9,11,13,14,16,17,18,19,20,21,22,23,25,27,29,30,33,35,37,38,39,41,43,45,46,49,51,54,57,59,62],[0,1,2,3,4,5,6,7,8,10,12,15,24,26,28,31,32,34,36,40,42,44,47,48,50,52,53,55,56,58,60,61,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [512,2048,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,33554432,134217728,536870912,1073741824,8589934592,34359738368,137438953472,274877906944,549755813888,2199023255552,8796093022208,35184372088832,70368744177664,562949953421312,2251799813685248,18014398509481984,144115188075855872,576460752303423488,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,1024,4096,32768,16777216,67108864,268435456,2147483648,4294967296,17179869184,68719476736,1099511627776,4398046511104,17592186044416,140737488355328,281474976710656,1125899906842624,4503599627370496,9007199254740992,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 430 430 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_W : List (List Nat) := [[0xaaaaaaaaaaaaaaaa,0xffff0000ffff0000,0xffffffff00000000,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xcccccccccccccccc,0xffffffffff00ff00,0xf0f0f0f0f000f000,0x4444444444444444,0xaaaaaaaaaa00aa00,0xaaaaaaaa00000000,0x8888888888888888,0xaa00aa00aa00aa00,0xc0c0c0c0c000c000,0x5555555555005500,0xaaaa0000aaaa0000],[0xcc00cc00cc00cc00,0xffff000000000000,2863311530,0x5555555500000000,0xcccccccccc00cc00,4294901760,0xffffff00ffffff00,0xaaaa0000ffff0000,0xaaaa0000aaaa,0xa0a0a0a0a000a000,0xffffff00ff00ff00,0xff55ff55ff00ff00,0x5555000055550000,0xcccccccc00000000,0xff00ff00000000,0x5500550055005500],[0xffffffffffff0000,0xffffffffaaaaaaaa,0xaa00aa00aa00aa,0xffffffffcc00cc00,0x8888888888008800,0xcc44cc44cc44cc44,0xff000000ff0000,0x33ff33ff00000000,0xffff00000000,0x5050505050005000,0xbbbbbbbbbb00bb00,0x4444444444cc44cc,0xaaaa0000aaff0000,0xaaaaaa00aaaaaa00,0xcccc0000cccc0000,4278255360],[0xeaeaeaeaeaaaeaaa,0xaa00aa00ff00ff00,0xffffaaaaffffaaaa,0x33ff000033ff0000,0xffff5555ffff0000,0x2a2a2a2a2aaa2aaa,0x55555555aaaaaaaa,0xaaaaaaaaaaaa,0xaaaaaaaa0000aaaa,0xffffffff55005500,0xcc44cc44cc00cc00,0xff00ff00ff00,0x55550000ffff0000,0xffff000000ff0000,0xffaaffaaff00ff00,0x4444444444004400],[0x5555ffff00000000,0xffaaffaaffaaffaa,0xaaff0000aaff0000,0xaaffaaff00000000,0xcc00cc00cc00cc,0xff000000ff00,0xffaaff00ffaaff00,0x5555aaaa5555aaaa,0xffffcc00ffffcc00,0xf0f0f0f0c000c000,0x3030303030003000,0x3333333333003300,0xaa00aaaaaa00aaaa,0xaa00aa00aaaaaaaa,0xb0b0b0b0b000b000,0x3f3f3f3f3f003f00],[0x7777777777007700,0x4040404040004000,0x8080808080008000,0xffffffff00ff0000,0xff00ffffff00ff00,0xf0f0f0f0f050f050,0xaaaa000000000000,0xaaaaaa00aa00aa00,0xffffffffaaaa0000,0xffff000055550000,0xffffffff0000ff00,0xaaaaaaaaaaaa0000,0xaaaa0000aaaaaaaa,0xffff00ff00000000,0x7070707070007000,0xf0f00000fff0000],[0xa0a0a0a0aaa0aaa,0x55aa55aa55aa55aa,0x5555550055005500,0xbbbb0000bbbb0000,3435973836,0xff00ff0000000000,0x88008800aaaaaaaa,4294967040,0xff00ff00ff0000,0xff00ff00ffffff00,0x22aa22aa22aa22aa,0xaaaaffff00000000,0x55ff55ff55005500,0x55555555ff00ff00,0x33330000ffff0000,0x8888888888cc88cc],[0xbbbbbbbb00000000,0xcccc0000cccc,0xff000000ff000000,0xa0a0aaaaa000aaaa,0xffffcc00cc00cc00,0xa0a0a0a080008000,0xaf00af00af00af00,0xf0f00000f0000000,0x7777777700000000,0xffff555500000000,0xff00ffaaff00ffaa,0xffffffff0000aaaa,0xff00ff00ffaaffaa,0xffffffff44444444,0xffffffff55550000,0xffffaaaaaaaaaaaa],[0xc0c0c0c0c040c040,0x8c8c8c8c8ccc8ccc,0xeaeaeaeaea00ea00,0xc8c8c8c8c888c888,0x3f3f3f3f00000000,0xafaf0000afff0000,0xbbbbbb00bbbbbb00,0x8800aaaa8800aaaa,0x33bb33bb00000000,0xffffaaaaffff0000,0xffff0000ffffaaaa,0xaa00aaaaaaaa,11141290,0xcccccccc44444444,0xff44ff44ff44ff44,0xffff4444ffff4444],[0x55ff000055ff0000,0xffffffffaa00aa00,0x55ff55ff00000000,0xaaaaaaaaffffaaaa,0xffff5500ffff5500,0xff55ff00ff55ff00,0xff00aa00ff00aa,4294945450,0xaaffaaaaaaffaaaa,0xffff0000ffffff00,0xeeeeeeeeaaaaaaaa,0x3333ffff00000000,0x3fff3fff3f003f00,0xaaaa880088008800,0x2a2a2a2a2a002a00,0xc000c000c000c000],[0x5a5a5a5a5aaa5aaa,0xffffffffc000c000,0xbbbbbb00bb00bb00,0xcccccc00cc00cc00,0x5555ffff5500ff00,0xaa00aa00ffffaa00,0x55005500ffff5500,0xcc00cc00eeaaeeaa,0xff00aaaaffaa,0x33bb000033ff0000,0x5050505040004000,0xcc00cc00ffffcc00,0xaaaaaa0000000000,0xff00ffffff00,0x4c4c4c4c4ccc4ccc,0xfafafafafaaafaaa],[0xc0c0c0c0ccc0ccc,0xc4c4c4c4c444c444,0x7777000077770000,0x44ff444444ff4444,0x44ff44ff44444444,0xffff444444444444,0xbbbbbbbbbbbb0000,0x44444444ffff4444,0x4444ffff44444444,4289396650,0x5555555555550000,0xffffffff00aa00aa,0xff0000ffff0000,0xff00ff00aa00aa,0xffffffffff000000,0x5555550055555500],[0xffffff00000000,0xaaaaaaaa88008800,0xaaaaaaaaaa22aa22,0xcccccc00cccccc00,0xaaaa00aaaaaa00aa,0xaaaaaaaa0000aa00,0xaaaaaaaaaa00aaaa,0xaaaa0000aa000000,0x5555000055ff0000,0x2222222222aa22aa,0xffffff00ff00,0xaaaaaa00aaaa,0xffff0000aaaa0000,0xeeeeaaaaeeeeaaaa,0x2222aaaa2222aaaa,0xffccff00ffccff00],[0xffffffffcccc0000,0x22222222aaaaaaaa,0xffccffccff00ff00,0xaaffaaffaaaaaaaa,0x8f8f80808fff8000,0x4f4f40404fff4000,0x7f7f7f7f7f007f00,0xbfbfbfbfbf00bf00,0x2aaa2aaa2aaa2aaa,0x8080808080aa80aa,0xcacacacacaaacaaa,0x8888880088008800,0x7777770077007700,0xf0f0f0f0f040f040,0x4444440044004400,0x55aa000055aa0000],[0x55aa55aa00000000,0x50f050f050005000,0x3030303030103010,0xaaaa0000ffffff00,0x5555aaaa00000000,0xffffffff5555aaaa,1431677610,0xaaaa555500000000,0xffff555500ff0000,0x55550000aaaa0000,0xffff5555ffffaaaa,93823560624810,0xaaaa000055550000,0xaaaa000000ff0000,0x33ff115533ff0000,0xeeaacc00ffffcc00],[0xaaaa8800ffffcc00,0x77ff555533ff0000,0xffff5555ffff4400,0xaaaa0000bbff0000,0xe0e0e0e0e0a0e0a0,0x8888aaaa8800aaaa,0x5f5f5f5f5f005f00,0xafafafafaf00af00,0xff50ff50ff00ff00,0xffff5050ffff5000,0xffffffff50005000,0xafafafaf00000000,0xaeaeaeaeaeeeaeee,0xa2a2a2a2a222a222,0xafafaaaaafffaaaa,0xc0c0ccccc000cccc],[0x444444cc44cc44cc,0x888888cc88cc88cc,0xaaaaaaff00000000,0xff77ff77ff00ff00,0xffffffffff44ff44,0xff004400ff0044,4294919236,0xffbbff00ffbbff00,0xffffffffbbbb0000,0xff44ff44ff00ff00,0xbbbb0000ffff0000,0xff00ff00440044,0xffbbffbbff00ff00,0x55ff00aa55ff00aa,0x55ff55ff00aa00aa,0xffffaa00aa00aa00],[0x55ff55ff55ff0000,0xaa00ffffaa00aa00,0x5500ffaa5500ffaa,0x55005500ffaaffaa,0x3322ffaa3322ffaa,0x33223322ffaaffaa,0xcccccccccc88cc88,0xf0f0f0f0f0a0f0a0,0xffaa0000ffff0000,0xffaaffaaffaa,0x33bb000033bb0000,0xcc44cccccc44cccc,0xcc44cc44cccccccc,0xcccccccccc44cc44,0xccee00aaccee00aa,0xcceeccee00aa00aa],[0xffff00aa00aa00aa,0xffffffffaaff0000,0x5500ffff00000000,0xffff000055000000,0xffff00005500,0xffffaaffffff0000,0x55000000ffff0000,0xffff550055005500,0xaaffaaffaaff0000,0x5500ffff55005500,0xffffffff5500ff00,0xaaff00ff00000000,0x4444cccccccccccc,0xffaaff00ff00ff00,0x5555ffff0000aaaa,0xffff5555aaaa0000],[0xeeaacc00eeaacc00,0xeeeeccccaaaa0000,0x5555ff005555ff00,0xaaaa0000ffaaff00,0xaaff00ffaaaa0000,0x5555ffff55550000,0x55550000ffffaaaa,0xffffaaaa55550000,0x33ff22aa33ff22aa,0x33332222ffffaaaa,0xffffaaaa00ff00aa,0xffffff55ff00ff00,0xcc00eeaacc00eeaa,0xcccceeee0000aaaa,0xaaaaff00ffaa,0xaaaaffffaaaa],[0xff55ff00ff00ff00,0xdd55cc00dd55cc00,0xddddcccc55550000,0xaaaaffffaa00ff00,0x55550000ff55ff00,0x55ff00ff55550000,0xffff5500ffffff00,0xaaff000000ff0000,0xeeaaeeaacc00cc00,0xeeeeaaaacccc0000,0x55555500ffffff00,0xaaaaffaa0000ff00,0xaaffaaaa00ff0000,0xaaaaaaaaff00ff00,0x55555555ffff0000,0xaaaaaaaaffff0000],[0x33ff33ff22aa22aa,0x3333ffff2222aaaa,0xffff00ffaaaa00aa,0xffffaaaaaaaa,0xffff0000aaaaaaaa,0xcccc0000eeeeaaaa,0x3311331133003300,0xffaaff00ffffff00,0x5500ff000000ff00,0xdd55dd55cc00cc00,0xdddd5555cccc0000,0xaaaaaa00ffffff00,0x5555ff550000ff00,0x55ff555500ff0000,0xbbffaaaabbffaaaa,0xffffffff33ff0000],[0xcc00ffff00000000,0x5555555544004400,0xffff0000cc000000,0xffff0000cc00,0xbbffbbffaaaaaaaa,0xffff33ffffff0000,0xcc000000ffff0000,0x33ff33ff33ff0000,0xcc00ffffcc00cc00,0xaa22aaaaaa22aaaa,0xaa22aa22aaaaaaaa,0xaaaaaaaaaaeeaaee,0xf0f0f0f0f030f030,0xaa88aa00aa88aa00,0x2222aaaaaaaaaaaa,0xffccff00ff00ff00],[0xaaaaaaaa88880000,0xaaaaaaaa2222aaaa,0x88880000aaaaaaaa,0x3333ffff3300ff00,0xccff00ffcccc0000,0xaa00aa88aa00aa88,0xaaaaaaaa00008888,0x8888aaaaaaaa,0xffffff33ff00ff00,0xaa88aa88aa00aa00,0x8888aaaa0000aaaa,0x33333300ffffff00,0xccffcccc00ff0000,0xaa00aa00aa88aa88,0xaaaa8888aaaa,0xaaaaaaaaaa000000],[0xaa000000aaaaaaaa,0x8888880088888800,0x444444cc444444cc,0x555555ff00000000,0x222222aa222222aa,0xaaaaaaaa000000aa,0x5555555500005500,0xffffaaffaaaaaaaa,0xaa00aaaaaaaaaaaa,0xaaaaaaaa00aa0000,0xaaaaaaaaaaffaaaa,0xcccccccccc00cccc,0xf0f0f0f0f000f0f0,0xaa00aaaa0000aaaa,0xff00ffff00ff00,0xffff5555ffff5500],[0xeeeeeeeeeeaaeeaa,0x3333000033ff0000,0xffffaaaaaaffaaaa,0xffffffff0000,0x222222222222aaaa,0xaa00aa00aa00aaaa,0xaa00aa00aaaaaa00,0xaa00aaaaaa00aa00,0xff88ff88ff88ff88,0x88008800880088,0x8888000088880000,0x8888888800000000,0xffffffff88888888,2290649224,0x44004400440044,0x4444000044440000],[0x4444444400000000,1145324612,0xcc88cc88cc88cc88,0xffaa0000ffaa0000,0x55000000550000,0xffaaffaa00000000,0xffffffffffaaffaa,0x55005500000000,0xcceecceecceeccee,0xaa000000aa0000,0xff550000ff550000,0xaa00aa00000000,0xff55ff5500000000,0x4444cccc4444cccc,0x5500ff005500ff00,2863267840],[0xcccc8888cccc8888,0xffffaaaa00000000,0xcccc4444cccc4444,0x8888cccc8888cccc,0xaa00ff00aa00ff00,0x5555000000000000,1431633920,0x44444444cccccccc,0x55005500ff00ff00,0xcccccccc88888888,0xffff0000aaaa,0x88888888cccccccc,0xeeaaeeaaeeaaeeaa,0xcc000000cc0000,0xcc00cc00000000,13369548],[0xcccc000000000000,3435921408,0xaaaaeeeeaaaaeeee,0xaaaa2222aaaa2222,0xff00ffccff00ffcc,0xffffffff0000cccc,0xffff333300000000,0xffffccccffff0000,0xaaaaaaaaeeeeeeee,0xaaaaaaaa22222222,0xff00ff00ffccffcc,0xffff000033330000,0xffaaaaaaffaaaaaa,0xaaaaaa00aaaaaa,0xffffff0000000000,0xaaaaffaaaaaaffaa],[0xcc00cccccc00cccc,0xff000000000000,16711680,0xff00ffff00000000,0xffaaffaaaaaaaaaa,0xaa00aaaaaaaaaa,0xffff0000ff000000,0xaaaaaaaaffaaffaa,0xaaaaaaaa00aa00aa,0xcc00cc00cccccccc,0xff000000ffff0000,0xcccccccccccc,0xcccccccccccc0000,0xcccccccc0000cccc,0xaaaaffffaaaaaaaa,0xcccc0000cccccccc]]
def stop_P_5 : List (List Nat) := [[374]]
def stop_d_5 : List (List Nat) := decS stop_W 8 [0xd096214490951d6,0x140a60dcb6214495,0xb8d62177b035d62,0x2147b49a2d621449,0xc8d621449a2dcb6,136265]
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decH stop_P_5 1 [0]) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
theorem stop_n_5 : 8 = stop_d_5.length := by decide +kernel
def stop_P_6 : List (List Nat) := [[412,374,423,102,425,428,430,431,289,426,427,373,432,433,415,435],[436,208,434,437]]
def stop_d_6_0 : List (List Nat) := decS stop_W 60 [0xb02976d989302987,0x7214709298721471,0x70d721430970d2b,0x14709292b7214749,0x9297214750951d72,0x1449051d72147490,0xb59621449051d662,0x6217791b06213791,0x471b0ba76b2d1308,0xba872147491b0721,0x14750980d7214709,0x9872147550d0972,0x147550d597214749,0xd0662144950d072,0x1751939596214495,0x390a59727503b396,0x962753b395962175,0x490390a721749395,0x62174903960d7621,0x73d00a6613ca0d1d,0x2d6214490c2d6214,0x50959ea6aa14490c,0x45d662177b790713,0x214750983d761350,0x50972175d2d090b7,0x2147509cb721477b,0x55d7214793d4907,0x47490990d7214749,0xcb721477b4909721,0x490980d721474909,0x7214709ba2b72147,0x9092b721474909ba,0x214793d509721474,0x55d7214793d49097,0x4490a59621474909,0x90a762147b50a721,0x14490acb762147b4,0xd72144900a60d762,0x90d60d72147490d8,0x62177b65d0721470]
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 8) (nx := stop_x_5) (decH stop_P_6 152 [72415349284474915,0x3131021412914101,0x3010202010570772,81382905416262402,0x4294030308018018,0x9321202323141291,0x7032121013619100,0x1932109723623131,0x95400954020102,0x5101395201939019,300113]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1 : List (List Nat) := decS stop_W 22 [0xe8d072147060dcb7,0x217490f8d7214749,0x9d721749035d66,0x14500a75d7214749,0x3d00a62145075d62,0xa62147b50a6214a,0x14490acb62147b49,0xb3d685d144900a62,0x1419d4906144900a,0x61d7275c3dd2d062,0xd7b490721449090d,0x147b49061d7214e2,0x1d7214e2d490cb72,0x80d61d7214490cb6,0x214490a2d6214490]
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 8) (nx := stop_x_5) (decH stop_P_6 59 [0x4493054040139521,0x402040420389232,0x3695913992501048,0x1313131a97935931,1603945]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
theorem stop_n_6 : 82 = stop_d_6.length := by decide +kernel
def stop_P_7 : List (List Nat) := [[374,412,423,102,425,289,428,373,415,310,429,371,424,409,391,389],[208,430,432,446,452,407,369,383,454,388,463,476,431,433,380,440],[392,453,455,456,482,413,365,435,436,437,438,439,441,375,442,445],[447,448,449,450,451,382,457,386,402,403,405,471,472,475,186,368],[434,370,358,379,185,443,381,444,458,459,460,189,393,394,395,397],[461,326,398,462,400,464,465,404,406,466,467,408,468,469,470,473],[474,477,478,483,484,485,486,488,489,490,414,496,497,498,499,500],[501,502,504,422,505,506,507,508,509,510,511,199,376,377,378,266],[387,390,396,399,401,479,410,480,481,411,420,419,487,491,492,493],[494,495,503,416]]
def stop_d_7_0 : List (List Nat) := decS stop_W 58 [0x298862d91302988,0x30298e1d82d98943,0x8a0d214302988214,0xb02982430298dafa,0x21431b0297621431,0x9298762143092988,0x7621470298821430,0x9430298821470298,0x9861430298c98618,0x30298814302985ac,0x821a130298721a14,0x298821430298f1d,0xd43029882102d43,0x297143509f2d621b,0x89350297214c0d50,0x70d7214750ba76d9,0x43b9070d72143509,0x929821475070d721,0x4309292b82147500,0x972143b909297621,0x309292b721475092,0x2972147529597214,0x1475090d82147b90,0x298621475051d862,0x475090d762147490,0x71d821475051d721,0x4749029721475029,0x9d721a135029d721,0x449d508721a13503,0x9087214c0d508721,0x215c37908721dc37,0x9089976137901987,0x762130812d76137,0x13791b066213791b,0x987621379009882,0x6213795987621379,0x9379087621779087,0x876137908c97618,45273411]
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 358 [0x96135c08965c8910,0x1099629101763a12,0x891361409963a406,0x41263da4040da13,0x4306c389036c8901,0x604a30306060103,0x630124060130123d,0xea14a2919901037c,0xa03fa2d999010310,0x3401062101010be,0xfa10301391d96034,0x7c0103031b2641b6,0x64163103141610b,0x102b460303036061,0x41030312b4216210,0xda0408c040340340,0x5a1010104610408c,72438093932675088,72340380490699009,0x10406a3102930309,0x32904b013b04303,0xb9c30304b3070301,0x90333d3013031704,0x316a01010903102,0x3034010303b3409,0x343d3041901935b,6254550516483]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1 : List (List Nat) := decS stop_W 44 [0x37908721a1379087,0x762135d3d0721b0d,0x35096c76d9893508,0xb0882147506c7214,0x214351b597214751,0x91b07621431b0ba8,0xa7214751b072143b,0x4750098821431b0b,0x9876214309ba8821,0x2147509872143b90,0x755987214309ba87,0x80d82147b9087214,0x147550d086214750,0x80d7621474908862,0x2147550d07214750,0x49087214750871d8,0xd72143595d072147,0x3595d0721a135059,0x721a13a5d08721a1,0xd79d72135081d69d,0x8935081d72135081,0x5d761350d0d39721,0x6939c972135039b,0x972435069c5d7635,0x50393c7613522d03,0x2d712a3519396613,0x5193959761350193,0x97613b9019397613,1635058067]
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 308 [0x53d3043040404040,0xbc0ac38903ac8930,0x930406100930130,0x36a106104013a014,0x19c101010cc1296,0x1713bec01dccc3a,0x2931016b62919901,0x18b6b07b2a99901,72972457263964417,0x39b7b641a9dc0303,0xc0103ab21394ab10,0x10131310416318be,0x1041394020261013,0x42121039bb403030,0xb30cb301314031bb,0xb04042740370340c,0x901210119404040c,0x323192032027326,0x3272323232303203,0x3469212303232321,0x2316910313229202,0x3101232031b9261,49695294002]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_2 : List (List Nat) := decS stop_W 28 [0x3942d661351932d6,0x6613b91939613519,0x350e939761751939,0x32d722a35e939662,0x1350932d62135009,0xb397213509395972,0x2175039597623503,0x3959662353b39597,0xd7217539596213b9,0x750390a862175089,0x97621750390b8621,0x350fb39762174903,0x81d66135fb39661,0x96613ca0196213ca,0x43ca0e3d7243ca0e,0x3d62143ca0d1d721,0x4c0d500a7613ca0f,9372294413354785]
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 168 [0x2130312323210123,0x373e93293e927321,0x7317ae93e93293e9,0x18a2130317a13131,0x61b931312f9318a3,86019356201386243,0x3d230aab99a3f921,0x303dbf9241243246,0xaa3132db34012eb0,0x1930a7279273dfc2,0x1190a1930a30a30a,0x3123101212069169,0xd42421200d00d010,8464]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_3 : List (List Nat) := decS stop_W 31 [0x99d6214c0d73d06,0x435069d5d7214c0d,0xd0d621350e0d6a72,0xd24350ec76d9350,0xa9d6243507cec7f,0x724350ecb9d72435,0xecd9d7c9d24350ec,0x24350e9dec724350,0x3d435062f9d43506,0x704d14350db7a0d0,0x31c019614350db3c,0xb714350db0ad712a,0xdb2ad71ad14350d,0x6143503addb71435,0x350194b76fc35019,0x4ad66135194b661,0x9714350942d66435,0x5019597143509195,0x596143b919596147,0x4d14350db7147519,1]
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 172 [0x3230919202310d21,0xd03202bc0383d369,0x9273152750520220,0x3019353559359525,0x2107a27590559535,0x593120220d03201,0x3727271012190192,0xd17330d330d0370,0x72059701940d0734,0x7050d01050d02932,0x9012120212020232,0xb912101050121016,0x7037219b92132132,1659731]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_4 : List (List Nat) := decS stop_W 23 [0xe5d06101d4350db7,0x5d66fc3509966135,0x62131c08b661350f,0xa31c0e962431c0e9,0x6d622a350ab622,0x22a31c006d622a35,0x5ad612a31c0f3d6,0xe97aabb435062435,0x1d4350e96243504b,0x350e962436ad5061,0xe962435009e97aa4,0x6243b90e96243509,0x243507ad624750e9,9719286486]
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 61 [0x3d03103202593030,0x212360d31360d309,0x1010101010101010,0x5201202101012010,4112]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_5 : List (List Nat) := decS stop_W 26 [0x16d721400d50c2d7,0x400d490621400d50,0xaad6aa9ad4350621,0x400d50c2d7aa4350,0xaa1400d5016d7aa1,0xd1d6aa1400d4906,0xa66135009ea76135,0x135059ea7613509e,0xb90ea6613559ea66,0x92b861750ea6613,0x3579095976213790,0x6c7621379092b721,0x1779490762137959,0x26d066b2d1350662,0xd721435045d76135,0x4b36d7243504b52,0x6d9350eb66135]
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 218 [0x10414570d4153045,0x95170d5151015313,0x1031379590d080d7,0x104145a0d4153045,0xa0d5151a3d515313,0x3079590d580d7951,0x232903b0d313b0d,0x31a20231a212012,0x231231a212010313,0x31702023021231a,0xa07a101010931013,0x3102903b3d309011,0xc0d30316a0101090,0x2020803fb0432404,0x30c00cd0d00c5b0,0x930430e0d030e0d,0xc31c324232d0d040,203825]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_6 : List (List Nat) := decS stop_W 34 [0x5024d668935046d6,0xb821475009ba8613,0x47502b7214750092,0x62d724350093b721,0x35093b5972143509,0x9ba72435093b624,0x143b9096c72143b9,0x90b7214750090b82,0x1475490098214750,0x910d721474900972,0x14309ba2b8214700,0x72143509ba70d862,0xb9092b72147509ba,0x9721475092b72143,0x1474909621475490,0xba2b721470910d62,0x3509baf2d7214309,0xb59721475062d714,0x6243b903b6247503,0x47500a598247503b,0x597214750a59721,0x14705910d7214749,2]
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 254 [0x3f0d313f0d32320,81347388886838017,0x201010510131031,0x1010093010103102,0x1d0a92c91030320,0x1d12c9258311d2c9,0xba941d31dd910162,0x92c51d1032498b00,0x2494c71d61d3c24,0x102a14a291202025,0xa03fad92a03034a0,0xb2a92a01293181d2,0x9d3dc3dd991d2a07,0x3c02324991d081da,0x25232494cf3de3d,0x1040101731010202,94744994367803923,0xc912f915821258a2,0x1ba2121012528f92,0xa1ba212581249212,0x303253202021052a]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_7 : List (List Nat) := decS stop_W 42 [0x62d59721475596c7,0x6243b93b59621475,0x4754959724753b59,0x910d621474959621,0x72147b90ba721475,0x7b900a72147b906c,0x9062147b900b7214,0x43b90cad7214badb,0xd7214700a20d721,0x475056d8214700b2,0xd86214500a0b8621,0x4900a82147500ada,0x862144900a762145,0x2d00b8621475083d,0x475ead00b862175d,0xcb8621477b50821,0x47549060d8621475,0x86214749090d821,0x7490cb8621477b49,0x6214749080d86214,0x60d762174965d07,0x21475056d7214749,0xd500a7214500a0b7,0x721454900a721466,0x44900a621474900a,0xd7214500a76d721,0x475a3d07214700a1,2286973421089]
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 367 [0x1062101009309b21,0x10231259a2130213,0x32020252325aaba8,0x2010093041403405,0x1412583121449124,0x2392623949391020,0x3901032625836039,0x82c961c91394104d,0x2546149a1d101215,0xbc1db1d124023921,0xd1d254ba2124952d,0x6101d6010693214d,0x24d26111deb23230,0xd231da1d12528eb2,0x30321021d30361c0,0x46032021ca41d106,0xe1d13c34d03031b6,0xd303206f1d61db1d,0x1dc1d12c30320151,0x4c44d03030ab02d7,0x38032f1d54d41641,0x2c2792fb34264d32,0xd6e1d124212d74d1,0x52fb3405fc2d1d02,0x12141403141212d2,0x404232d122d84d2,0x242424242842d101,0x2d14282121047941,0x2d428151281262d5,0x24494024916282d7,13642049060]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_8 : List (List Nat) := decS stop_W 35 [0x786d062147586d07,0xd7214500b71d7214,0x49071d6214549071,0xb721475083d7214,0x5d2d00b721fad750,0xb720bd47500b7217,0x75c3d062475c3d00,0xb71bd147500b724,0x474900b714752bd0,0x507214700b10d721,0x7214750cb721477b,0x9090d71475490b3d,0x721477b490721474,0x49080d72147490cb,0xd685d14749062147,0x4e2d4906147490b3,0xbd0721449061d621,0x2147504bd7214753,0x50a2d7214755bd07,0x2c721476bd062147,0x13507bd721350e0d,0x721350e0d91d721a,144438528189]
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 298 [0x1212121222d12121,0x1252194d249212ca,0x6912831214630314,0x2d213192d2134212,0x811921312318141a,0x169420212592d104,0x191a2d1045125313,0x4125879124921212,0x2d41262583604242,0x213030121061214,0x2465ca141303012,0xb2d4121510312b41,0x301217916152d41,0x30301210d2dc2d13,0x4f2de2d1ca162d41,0x61215121817912bb,0x525795172d5103d4,0x2dc2d42682d21252,0x2d0313d05808080e,0x91209803df2dd2db,0x5080312123923923,0x93205a2013d2020,0x4d19769590470472,3408906]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_9 : List (List Nat) := decS stop_W 2 [0x91d721a3503b91d7,6999612368]
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 82) (nx := stop_x_6) (decH stop_P_7 17 [0x1920325900959203,2461808]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (((((((((stop_d_7_0 ++ stop_d_7_1) ++ stop_d_7_2) ++ stop_d_7_3) ++ stop_d_7_4) ++ stop_d_7_5) ++ stop_d_7_6) ++ stop_d_7_7) ++ stop_d_7_8) ++ stop_d_7_9)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 stop_l_7_1) stop_l_7_2) stop_l_7_3) stop_l_7_4) stop_l_7_5) stop_l_7_6) stop_l_7_7) stop_l_7_8) stop_l_7_9)
def stop_x_7 := toC16 stop_d_7
theorem stop_n_7 : 323 = stop_d_7.length := by decide +kernel
def stop_P_8 : List (List Nat) := [[374,102,412,423,389,392,429,371,289,372,276,310,373,185,186,428],[425,336,3,208,358,194,326,391,199,415,255,380,207,419,184,188],[206,238,386,409,338,369,411,215,492,381,245,422,540,298,586,430],[431,434,441,442,443,248,318,420,350,432,433,437,438,439,440,444],[445,446,447,448,521,527,529,269,273,284,564,630,649,192,451,452],[214,365,234,476,477,485,486,491,493,523,537,266,542,544,545,268],[277,567,572,587,588,589,604,605,399,316,317,330,333,334,407,656],[664,690,707,343,345,749,435,436,187,449,195,197,201,203,204,453],[454,456,458,459,461,462,463,466,470,216,217,218,219,221,222,474],[223,225,475,478,227,481,482,483,484,488,489,230,231,233,236,495],[497,500,502,503,505,506,507,510,243,244,515,247,249,250,251,252],[520,525,526,530,531,534,535,261,536,541,543,385,267,550,551,270],[271,272,274,275,553,281,282,563,283,285,297,576,581,582,583,593],[595,315,622,322,417,639,332,641,335,645,646,647,648,650,651,652],[670,671,424,340,344,347,348,349,747,351,352,354,355,356,189,43],[191,450,196,198,202,205,455,457,460,465,468,469,209,210,212,190],[473,224,226,479,480,487,228,229,490,232,235,237,494,498,501,504],[509,512,513,239,240,241,242,517,246,253,254,256,522,524,259,528],[532,533,538,539,547,548,549,552,554,557,562,565,566,48,287,290],[291,573,292,293,294,295,574,575,300,301,303,304,305,585,590,591],[306,592,307,308,309,594,311,596,597,598,603,607,608,609,610,611],[314,623,624,625,626,627,628,629,631,632,319,633,320,634,635,321],[323,324,325,327,328,329,637,638,331,640,337,642,643,644,653,654],[655,658,659,660,661,662,663,666,667,668,669,672,673,674,675,676],[677,678,679,680,681,682,683,684,687,688,692,693,418,708,709,710],[711,712,713,718,719,720,729,730,740,741,346,353,193,52,464,467],[471,472,496,499,508,511,514,516,518,519,257,260,263,546,384,555],[556,278,558,279,559,560,561,280,286,568,569,570,571,296,299,577],[578,579,580,584,599,312,600,601,313,602,606,612,613,614,615,616],[617,618,619,620,621,139,636,657,665,421,339,685,686,689,691,694],[695,696,697,698,699,700,701,702,703,704,705,706,714,715,716,717],[413,721,722,723,724,725,726,727,728,341,731,732,733,342,734,735],[736,737,738,739,742,743,744,745,746,748,750,751,752]]
def stop_d_8_0 : List (List Nat) := decS stop_W 22 [0x98da82d914302988,0x6214302988214302,0x2988214302985a8,0xa214302988218943,0x8fa821430298c987,0x9435096d72143029,0xf2d721abd35062d,0x143502934d861435,0x298621350299a82,0x21435029821dc435,0x82d9435069298f0d,0x502987a243506929,0x2143502982113d43,0x82435029daf9823d,0x502982435029f9c9,2186307]
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 268 [0xa095a7b26b596920,0x91c592592690c5,0xe2dd2d208b592592,0x96b5c4c3c2c69249,0x2695a595a59ab9b0,0x9209249595a09209,0x2129979179079bb0,0x7b5920927c6c7939,0xaf2d09590959099b,0xa2f2d5ad6a1f2d06,0x92e9299e95a098c5,0xade906ad5929c597,0xbbab79e917ad0397,0x96ad092ac793959,0x9069098b5a179079,0x96934535e9959906,0x26903d9003d36904,0x691208ad20269720,0x2069029202b9049,0x33902061c90c9229,89228930078277949,0x902026906906940d,0xd39079390299ad33,0x623d33902010209a,0x1259123d123d3961,0x9793912162121259,0x70721aad391aad33,41325201]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_1 : List (List Nat) := decS stop_W 19 [0x2999861435019298,0xd4350298214344d0,0x8614350299982133,0x4b29814350295a99,0x2d91350298214350,0x1d82d98943502986,0x30d29821435029e,0xd21435029821435,0xba82435029dafa8a,0x1435070d86214350,0x9862143500929962,0x3509298214350092,0x9821435092976214,26327863957]
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 293 [0x9207202716907207,0x1023912120945e06,0x6929121269069169,0x2121209120929121,0x9249396940d6940d,0x9020133d6b039263,0x3d033d103916b01b,0xb01bad7b05950d03,0x101050d1210bad17,0xc043d0c02043d02,0x24939591259143d1,0x11c01053d1c02021,0x2959053d053d010,0xcad8b0cad8b29029,0x60d0272702692912,0xd0692f9106906902,0x69dad06973d06963,0x2102c12026902041,0x6902690120783d69,73115813867047225,0x1690702917a2c021,0x793d07a20ead63d,0xc20707a02a3d07a1,0x690169101077a73,0xa2101077afad703d,0x9020291270207a77,11606714662]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_2 : List (List Nat) := decS stop_W 19 [0x5029862143b90298,0x9821475029762147,0x5029c98618943502,0x21435040d2986143,0x9eb814350295ac98,0xa143502982143502,0xd29821a135029721,0x5029f1d821435021,0x8214350fb2982143,0x1d2982102d435029,0xd43502982143503,0x8862154d3508821b,0x3508da8bbd214350,156884]
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 323 [0xd0273d0202029120,0x3d4c02c3d0249293,0x6960d02029155e3d,0x2a3d83d104cdad1,0xc2020a9c3d0bdb3d,0x5e7932379e3d2a95,0xd2795ca901010a96,75033686282604571,0x1019b01013bd9b01,0x2606050d621013bd,0x4bd101ab014bdab0,0x6120212091209101,0x5bd1bb05bdbb6060,0x9170d339170d2109,0x101ea6c170d070d3,0x39106c1990990202,0x59ea7c090ea1ea20,0x7c0975e80d0f3d79,0x59ea0980d03959ea,0x39004d339040d0ea,0x1004d039004d2049,0xc014d8c014d12010,0x9624d33959614d18,0x9c624d62a624d265,0x134d10109c10134d,0x92944d339092934d,0x944d6392944d2390,75084553866500802,0x202912054d154d1,0x70202020692b9239,0x26285e0692b92702,34611489]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_3 : List (List Nat) := decS stop_W 20 [0x8c982143508cbd8,0x43508dbd8264d435,0x8821ebd43508821,0x35a1d088fbd21435,0x7a2435a1d0882d94,0xa1d072d9435a1d07,0x6210cd35067a2435,0xd143508824351cd0,0x843d1435085a8643,0x43508821435082cd,0x6143572d088213cd,0x72d0721437972d07,0x214350834d861435,421230840232]
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 208 [0x3912121020269010,0x7916bd3901390ae9,0x398e939621390591,0xc90c90216bd3961,0x901013936a390692,0x39102020210106a3,0x6a793990d03936a,0x5190383010302021,0x1201420d989990d9,0x21209121692b922a,0x2021020269010201,0x229692b927207070,0x692b92022a020720,0x207210343023020,0x697207203d903019,0x2b904920207bd202,2818095196448]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_4 : List (List Nat) := decS stop_W 21 [0x43508821dc435088,0x21437906988f0d21,0x69882d943506988,0x113d4350887a2435,0x8f9823d214350882,0x3508daf982143790,0x88243508f9c9824,0x437901988215c435,0x5088614350198821,0x4379089982133d43,0xa998614350899821,0x1430812d71435085,0x3790886213790872,0x7a21437908821894]
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 233 [0x906964d20c90c902,0x4d074d39010174d3,0x2020264d022a2017,0x108bd39102020210,0x921010208bd39079,0x84d39616184d3906,0x120122a2622984d1,0x19bd397901e92126,0xd27207070219bd39,0x294d022a20296994,0x2072021a0d07920,0x210102069a0d2072,0x20b0d122a2292069,0x120291b0d22a1421,0x94b90a4d24921229,0xdbbdabdb90b9b4db,0x4d0b0d1a0d0102a4,0x949b4d49e4d2d4dc,0x2d0dc0d0f4db4d0,0x792cbd0791079179,75924696910136784,0xdbd0101010101]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_5 : List (List Nat) := decS stop_W 19 [0x8fa821437908c98,0x1435d3d088214379,0x4b8821435d3d072,0x862d913508821435,0x8e1d82d98943508,0x214350a6d8821435,0x30d88214350a6d7,0xa0d2143508821435,0x506c8243508dafa8,0x6214351b08962143,0x351b08214351b088,0x989214351b076214,1645491456]
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 286 [0xebd10ebd6202060,0x929279d0d1010101,0x1207901790215d07,0xd290d3923969239,0x25d010c925dc9399,0x239120fbdc925dc9,87211820164987241,0x5d103916b0fbd139,0xb059e0d035d0b903,0x4900cd17b010cd7,0x45d021010e0d121,0x45d10c0145d0c02,0x211cd59239259126,0x2023969212011cd1,72369859657585088,0x2902959055d055d,0x202cd8b02cd8b29,0x92b92fa027020291,0x270201d2d02f0d06,0x1e2d203cd69b9201,0x2d17b92010692739,0x10b95e65d020710d,0xb10775dabd00b20,0x2e2d70700b024cd0,0x101070b7a5e39010,0x27020100bbbd70b2,0x5d69c4d21012c201,8]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_6 : List (List Nat) := decS stop_W 17 [0x3509882143500988,0x9882143509876214,0x2143b90886214355,0x4750876214750886,0x8c98618943508821,0x14350b6d88614350,0x40d88214350b6d72,0x435085ac98214350,0x35072c6d14350881,0x2143508eb82c6d14,144439464072]
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 303 [0x273c201069239120,0xa020108a2c021010,0x95dd4d08a205cd7f,0xc208a02a5d08a107,0x78a6cd7101078a73,0x2010208a78a21010,0x69e4d270265d020,0x75d0202010202b5d,0xc5d0249049295d02,0x12010b5e3d5d4c02,0x85d104c4cd3cdf0d,0x5df4d7cdb5d02a5d,0x9e5d2a95c2020a9c,72350735730815543,0x7910108cd2795ca9,0xacd9b01010a99cd,0x49c0d0acd1019b01,0xab026060e0d62101,0xd1bcd101ab010bcd,0xccd09212091260d0,0x216921201ccd121,0xbb01dcdbb6060612,0x979390917910dcd1,0x1f5d091f5d179210,0xd39106d092101f5d,0x6c106d039e939106,0xcd5e13902021011b,0x905d01b2039106,110738]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_7 : List (List Nat) := decS stop_W 17 [0x5d6d08821a135087,0x8821435d6d072143,0x508f1d821435021d,0x7214350e6d882143,0x350fb88214350e6d,0x882102d435088214,0x350f6d7214350f6d,0x8821435031d88214,0x74df9721b0d4350,0x72435074dfa72435,0x94350784d1435019,544024]
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 201 [0x39016d79591b7c09,0xe9039591b7c09e5e,0x6a3911becd591b09,0x90d06a07923902a3,0x792390fcd3913030,0x491201010fcd0390,0x18c0126d8c026d20,0x96cb596cb391026d,0x6cb6cb6cb596cb3,0xd62a636d59636d39,0x19c010146d9c636,0x79046d592046d101,0x929793929790929,0x956d390298298298,0x2956d6392956d092,0xd1010ac101066dac,0x159166d09215d066,0x3032918912159189,0x401042808040dd71,0x1298129814870dd0,329]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_8 : List (List Nat) := decS stop_W 18 [0x4dc971435094d997,0x72135081d6143509,0x350398213503907d,0xdc3506939821898c,0xd39821dc35039721,0x350397c8214350d0,0x9862135069398214,0x939c987a24350693,0x2143504cd7243506,0xd03982113d350397,0x1350393a82143522,0x3982143500919862,8955056153]
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 218 [0x1dd1210911dd1091,0x6e25f5e23130361,0x9915476d19491924,0x3911a76d01011914,0x233902a30501303,0x514245c942ddc932,0x61311a4014302dd4,0x4bc310143201029,0x5310106130201431,0x21013dd01bc31531,0x31051301d2903190,0x10813020204dd131,0x6e1421020201d313,0x4023920292029211,0x21386d012586d31,0x9433930430301321,0x3901301339039077,115]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_9 : List (List Nat) := decS stop_W 14 [0x393c8215c350397,0x14351939a9721435,0x1939762135019398,0x7214350919761350,0x519397215c351939,0xcd76135193966213,0x33d3503972143505,0x397613503999721,0x2bb4350397212a35]
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 162 [0xdd4514245745dd70,74330366447076101,85923727380409649,0x730319020130231,0xc02b716dd71612b7,0xc20270102b7296db,0x2bb6d37a6d02b19d,0x9014737073430301,0x2bf98dd37dd7303f,0x49202bd6d37c6d0,0x1e6d17126e142102,0x1e6d12121e6d1449,0x21242cc425192452,289]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_10 : List (List Nat) := decS stop_W 15 [0xe9397214350e9398,0x62135039a9824350,0x35396212a3539a97,0x72bb43539a97212a,0x539a972435e939a9,0x9862135032d76213,0x3509397621350093,0x9762135039598621,0x1353959662135395,6739802995058]
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 190 [0x2060231231062061,82462075040178217,0x502321312707f6d,0x4536e119232cc11d,0x7013211d02310523,0x6dd121d121d13170,0x21d121dadd9dd7dd,0xa12719a9dd19a101,0x1013919a3b121719,0xa193b1719aadd19a,0x70207d1212019a19,0x923b12dc12121242,0x7dc17d1201231d16,0x9941d127d127d3b1,0x99941191251d127d,0xd12137d10119119f,0x7d137d41d12c6da6,19]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_11 : List (List Nat) := decS stop_W 14 [0x9350397621750397,0x5076135039c97618,0x1a135039726cd143,0x1d3982143507cd72,0x43521d3972143502,0x5d7214353917d721,0x435a4d397214350c,0x397214350fb39821,0x143508cd721435fb,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 137 [0xb6d1cdd3bdd46e10,0x6ea9ddd51d31dd6d,0x61d15149161d1015,0x7d47d161d161dbc1,0xc01d1ec1ec101ec5,0xd101411a67d1ec1e,0x77d131014167d167,0x30304177d12177d1,0x2314313143131431,0x87d4dd187d631431,0x641fc314261487d1,0x147d4fc14fc14fc1,0x1818181557d1fc6]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_12 : List (List Nat) := decS stop_W 15 [0x39721435031d398,0x143509cd721b0d35,0xbcd7214350acd72,0x6214350ccd721435,0x14ecd5062143dcd0,0x500dd72fcd435062,0x7213ca06a9a72143,0x3ca012d762135ca0,0x3a72143ca0697214,34880672]
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 102 [0x1597d1295197d315,0x4a7d1a7d10197d15,0x990190493991a7d1,0xd919020212021193,0x4930101301931190,0x94902424edd23130,0x71d0090b9402b90b,0x4905305020229040,52437792]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_13 : List (List Nat) := decS stop_W 16 [0xca0a972143ca0197,0x72143ca01dd72143,0x13ca062143ca0f3d,0x3ca07213ca06b662,0x621432dd0621894,0xd1435019721433dd,0xd50621434dd0627,0x62135081d9a7214c,0x3506a9a80c13509a,0x61350199a72189]
set_option maxHeartbeats 0 in
theorem stop_l_8_13 : LevelN true stop_T 8 stop_d_8_13 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 145 [0x42b7d34304904304,0x6e02032fdd050490,0x4904376e02035236,0x71db90490ed03430,0x71d0ed4071db7d45,0xa303086e40520245,0xd945920549043031,0xd0d945204d909520,0x6e45a6e396e7bd8a,0xedd2493d6e13c6eb,0x4194919449424245,0x339411ae91076d1,0x3202304193b7d073]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_14 : List (List Nat) := decS stop_W 13 [0x5dd50724350e99a7,0x721436dd5072143,0xd435019727dd1435,0x972b4d43509972b4,0x24359c0724359c0f,0x19724359c0fa77a,0x24359c099724359c,0x9dd78dd24359c07,2373020]
set_option maxHeartbeats 0 in
theorem stop_l_8_14 : LevelN true stop_T 8 stop_d_8_14 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 80 [0x342352020fdd2990,0x1961962619615492,0x1199911911911916,0x9023031305119119,0x9181319023083032,0x9023031312989911,12338]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_15 : List (List Nat) := decS stop_W 14 [0x4351960c14350197,0xfa70c189435070c1,0xc143506970c14350,0x355960c14350f970,0x70c1add435070c14,0xac09970c14350bdd,0x977a1435ac071435,0x35ac06971435ac0c,22220752525076]
set_option maxHeartbeats 0 in
theorem stop_l_8_15 : LevelN true stop_T 8 stop_d_8_15 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 127 [0x4719998018041971,0xe193041971941910,0x14829812918187e6,0x9182918182912149,0x1191191298192982,0x119f919419119119,0x1214914829812918,0x9119991829181829,0x3602303101311911,0x1911913193063130,18422161]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_16 : List (List Nat) := decS stop_W 15 [0xddd7cdd1435ac07,0x4350d0d6a81435ac,0x6a82143507c6a821,0x696ac987a2435069,0x2143503c6a824350,0x3506a72edd143507,0xa821435fdd0721a1,0x21d6a721435021d6,0x8214350d5d721435,0x5fb6a7214350fb6a,8515]
set_option maxHeartbeats 0 in
theorem stop_l_8_16 : LevelN true stop_T 8 stop_d_8_16 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 193 [0x3130360230310130,90951671263342874,0x1023102961302931,0x2013105081315310,0x1081315e9201ed13,0x1013102961306313,0x1c7d12101a1c7d13,0xd131014149141c7d,0x1d7d1091415915d7,0x9049313041d7de7d,0x3130310405131434,0x1491496314341514,0x1f7d1f7d1ed1f7d,0xd1645916100d31,0xd64591400d6100d1,256]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_17 : List (List Nat) := decS stop_W 16 [0x31d6a82143500ed7,0x21dc357907214350,0xd06971ed14350697,0xc4d435069714352e,0x3ed653d243506972,0xd7214ed350621430,0x350d0d72d94350d0,0xf0d29b4350698614,0x697c8f0d14350197,0x43507c99729b4350,3132160506993]
set_option maxHeartbeats 0 in
theorem stop_l_8_17 : LevelN true stop_T 8 stop_d_8_17 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 142 [0x182918141491815,0x8d1091295108d31,0x90264d0c9108d291,0xc923010f6e04590c,0x90202323060c9320,0x909309592d901909,0x493490130890958,0xbc30493490110d3,0x3390592ed13110d3,0x2339343031818130,0x980986803ed6068,0x81d329029829829,12947]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_18 : List (List Nat) := decS stop_W 14 [0x69ec7243507cda7,0xd4d724350ec62435,0x35069e4d72435069,0x35072143505ed724,0x212a35069726ed14,0x7ed50721350698b7,0xa7aa143506972143,0x438ed5071435069e,636962601883425]
set_option maxHeartbeats 0 in
theorem stop_l_8_18 : LevelN true stop_T 8 stop_d_8_18 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 117 [0x219594ed38303290,0xd592589995908020,0x252199930193ed2e,0x991937e27e17e07e,0x9929202020525219,0x9992982919299929,0x9019301961961961,0x1c93193990195239,0xc910c95ed05ed062,0x2301082049048d90,3307161530627]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_19 : List (List Nat) := decS stop_W 13 [0x696b762d9350697,0x2435069e1d72d935,0xb5d7a0d24350697,0x2143500969821435,0x5695972143509697,0x972143b906972143,0x435069c972147506,0xbed07214350aed76,136245]
set_option maxHeartbeats 0 in
theorem stop_l_8_19 : LevelN true stop_T 8 stop_d_8_19 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 109 [0x323013083010d301,0x538303130312981d,0x53083dd30401930,0x730535305307043,0x9053013995191353,0x3530a90530103204,0xc930c93001d3031,0x493293010c936c92,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_20 : List (List Nat) := decS stop_W 14 [0xac972143506940d8,0x35069ced74350695,0x6972435069f1d724,0x4350ded7202d4350,0xab72eed14350721,0x214350fed729b435,0x350ea7aa9b143507,0x72135790d4d79b14,0x4a0e4d72143500fd,5173]
set_option maxHeartbeats 0 in
theorem stop_l_8_20 : LevelN true stop_T 8 stop_d_8_20 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 73 [0x4ed3031313105315,0x3230313031023050,0x2621230196196899,0x1414916921212049,0x1212121240526212,2]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_21 : List (List Nat) := decS stop_W 14 [0x14350729b4c43507,0x723d1435019721fd,0x350da703d1435099,0x9722fd13506203d4,0x503cf9753d24350f,0x97201d4350f97243,0x350e9f97213508bf,0xbf97214353fd0724,0xaa14350f9724350a]
set_option maxHeartbeats 0 in
theorem stop_l_8_21 : LevelN true stop_T 8 stop_d_8_21 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 108 [0x6ed0466ed6140212,0x1d1417ed0917ed16,0x9ed0910310138ed9,0x6119135059ed4095,0x5968968965968959,0x1911999189121891,0x1962659619596191,0xaed0490aed012016,0x1210189126189591,30705024375789]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_22 : List (List Nat) := decS stop_W 14 [0x4fd50714350eaf97,0x72435052df972143,0x37df97a0d24350f9,0x72143505fd724350,0x6fdc9724c4350f9,0xd07217fd35062435,0x1438fd5076143522,0x3aea7aa143503a72,0x21439fd50714350]
set_option maxHeartbeats 0 in
theorem stop_l_8_22 : LevelN true stop_T 8 stop_d_8_22 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 106 [0xced12121ced12101,0x68915912647e1216,0xd8ed118d10189121,0x89159118d2118d91,0x404b302189121a1,0x89612189104b3512,0x191891896159561,0x23030190286d3293,617934261067849]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_23 : List (List Nat) := decS stop_W 15 [0x93a821435afd07,0x721435093a721435,0x47503a72143b903a,0xcfd7214350bfd721,0x435040d3a8214350,0x197215c35790721,0x35efd01972dfd435,0x88a04d1435019824,0x503c78a14350193c,5687789851468099]
set_option maxHeartbeats 0 in
theorem stop_l_8_23 : LevelN true stop_T 8 stop_d_8_23 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 107 [0x301320230213025,0x423530301032023,0x7313025310230502,0x57e0905070294d0,0x3132023083202301,0xe91303ded5ad009,0xd303683eede90293,59580695459478]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_24 : List (List Nat) := decS stop_W 14 [0x35019612a4350197,0x9db7214350db712a,0xd714350db6143501,0x1435db6143501947,0x501972143ffd5072,0x72435019ab72fc43,0x5790197aa1435019,0x5076135019bc7613,34877454]
set_option maxHeartbeats 0 in
theorem stop_l_8_24 : LevelN true stop_T 8 stop_d_8_24 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 161 [0xcc190940219cc204,0x9901041909328d09,0x9419091941910419,0x4060202190940940,0xeedded0924091909,0x7e67e24219993019,0x24219991997e87e7,0x90104fed09201204,0xfd02921731fed0,0x501fdd90710700fd,0x138d01fd02020490,0x202fd0201320230,0x703fd07090102fd2,0x703fd38d0702a0d0,3311691509779]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_25 : List (List Nat) := decS stop_W 13 [76127423782257047,0x214350194b821435,0x1967d721435194b7,0x76d9135019721435,0x43501972143520e0,0x76135019cc711d1,0x35f4d1972143530e,0x72143501930d8214,142863340301]
set_option maxHeartbeats 0 in
theorem stop_l_8_25 : LevelN true stop_T 8 stop_d_8_25 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 100 [0x4363049304362301,0x33930c9043390430,0x3619158d3430448d,0x358d48d63010d301,0x230137362921730,0x6304323013070932,0x310431431013493,51655571]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_26 : List (List Nat) := decS stop_W 13 [0x51959721435042d7,0x972143b901972143,0x3501942d72147501,0x919861435042d714,0x1435091976143500,0x9597614350195986,0x7143519596614351,0x1920d76143b9019,24899]
set_option maxHeartbeats 0 in
theorem stop_l_8_26 : LevelN true stop_T 8 stop_d_8_26 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 154 [0x232f920590500924,0x2301303041961910,0x901934303010340,0xf92a7e0208dd2020,0x20730231304fd32,0x304fd37305b32073,0x672021303195b07,0x36925b320dc20242,0x35b067dc02102a1d,0x994019c1d399b1d0,0xc6d0a6d230130193,0x99073103030b1d32,14736]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_27 : List (List Nat) := decS stop_W 13 [0x3540e07614750197,0x97205d4350197214,0x435050e724c43501,0x35072143560e0721,0x8a24350ab78a2fc4,0x5070e78a14350ea7,0x721435080e72143,0xe1435078a41d1435,656]
set_option maxHeartbeats 0 in
theorem stop_l_8_27 : LevelN true stop_T 8 stop_d_8_27 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 75 [0x1da1dd6db6d30301,0x301073093072430c,0x930434023013402,0x2121230936304363,0x2120490229212921,88317436193]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_28 : List (List Nat) := decS stop_W 15 [0x50a0e78a213502c7,0x9821b0e435072143,0xa999814d14350a99,0x1d43507101d4350,0x997101d43505a761,0xbb4350997213508b,0xdb99724350e99972,0x712a35099614350,0xc435099721435e5d,39810231801647]
set_option maxHeartbeats 0 in
theorem stop_l_8_28 : LevelN true stop_T 8 stop_d_8_28 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 135 [0x9298181818091212,0x1396485fd6182980,0x303e9416fd01818,85643791390740499,0x9119119119091031,0x2980981191191190,0xd419990982919819,0x119818419396fd5f,90522328882582553,0x8fd07fd4907fd012,0xd19fd121219fd121,1658160943208]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_29 : List (List Nat) := decS stop_W 13 [0x79099714350ea997,0x9721435c0e076135,0x350f5d71435077d9,0x9741d14350997214,0x3502c99761350cc9,0xe97212a3508b721,0x21431c0a9722a435,0xa350e972bb2a3506,530]
set_option maxHeartbeats 0 in
theorem stop_l_8_29 : LevelN true stop_T 8 stop_d_8_29 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 110 [0x1afd12291afd091,0x912b0d291bfd8fd1,0x818292129bfd68d2,0x2493021821a18091,0xd2121dfd121cfd31,0x1818291810cfd1df,0x319202480981809,0xefd01911d230978d,0x32efd0578d042309,0x190239930519520,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_30 : List (List Nat) := decS stop_W 15 [0x31c0a9722a350e96,0x6212a357907212a,0x7212a3559621431c,0x2a31c06212a351c0,0x5b07212a30d0e621,0x2bb43508b7212a35,0x3508b724350e98b7,0x8b72bb3508b62bb1,0x2350e98b621350e9]
set_option maxHeartbeats 0 in
theorem stop_l_8_30 : LevelN true stop_T 8 stop_d_8_30 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 96 [0xd23ffd0911d19399,0x5203228dffd05078,0xd9452009209400e0,0x4b7e052345195194,0x9c7e28d452009209,0xf7e0943e7e4d7e50,0x202032399599509,0x9930190230190202,0x9193990230193]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_31 : List (List Nat) := decS stop_W 13 [0x8bc977a213508b7,0x72bb4350e972135,0xb43506b72bb43579,0x9cc72d94350e972b,0x7a24350e9724350e,0x9f0e72e0e4350e97,0x2435790e9724350e,0x350e9724350e9bc7,1572]
set_option maxHeartbeats 0 in
theorem stop_l_8_31 : LevelN true stop_T 8 stop_d_8_31 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 106 [0x3130360230310130,0x8e0523031902399,0x60291d052120910e,0x9e1d023032d1d023,0x2363038083036300,0x9e1d023032d1d0,0x20220e0925918e03,0x240e30e8f6d3020,0x1960e30950e0319]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_32 : List (List Nat) := decS stop_W 13 [0x1e50724350e96b7,0xb72fc4350a972143,0x14350a9724350a9a,0x21e7214311e507aa,0x143504ba98214350,0x31e7214354ba972,0x11d14350a9721435,0x30da9821435041e7,2179920]
set_option maxHeartbeats 0 in
theorem stop_l_8_32 : LevelN true stop_T 8 stop_d_8_32 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 125 [0x96924202025981d0,0x50490520f9590500,0xe205938e020228e0,0x10e0490423204900,0x904930400920220e,0x50c904213036301,0x2305040134023d1d,0x5049042020f91904,0x130190493042e1d0,0x3102305901424303]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_33 : List (List Nat) := decS stop_W 13 [0x9a982143530da97,0x2143509a97214350,0x750a972143b90a97,0x97205d4350a97214,0x135012d724c4350a,0x50e3d762fc350662,0xa77a24350ab72143,0x551e0ab724350abf,579]
set_option maxHeartbeats 0 in
theorem stop_l_8_33 : LevelN true stop_T 8 stop_d_8_33 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 144 [0x507042130590404,0x70430102402330e,0x490423032340e05,0xa90430103250e05,0x504904234360e05,0x991d04904234381d,0x9070e0404934305,0x4929070e2902a4d0,0x8d5068d138d0588d,0x91895949588d5498,0x1303101891591214,0x212123032902303]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_34 : List (List Nat) := decS stop_W 14 [0x50ab724350e3dab7,0x43571e0ab761e243,0xd50621435087d72,0xa7aa189435072140,0x435087d7aa14350f,0x6aa1435081e7aa1,0xa1400d506aa143b9,0xa1e7aa191e43507a,0x14350d1d7aa14350,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_34 : LevelN true stop_T 8 stop_d_8_34 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 174 [0x1018912189591591,0x1d70303083031303,0xd24010420240104f,0x458e848ea9487f1,0x804d948468ea9401,0x829020490480810,0x42020104f1d70808,0x92424840f1d24210,0x2024288e0278e124,0xea9484d940102469,0xb8ea940104a8e898,0x490480810804d984,0x2d1210808080101,0x98d102d0912091]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_35 : List (List Nat) := decS stop_W 13 [0x14350ea761350ea6,0xea714350eac977a,0x350d1dea71435b1e,0xea7c1e14350ea714,0x315d79071435d1e0,0x9862134a7907214,0x1357909762135790,0x5976213579059862,102839673]
set_option maxHeartbeats 0 in
theorem stop_l_8_35 : LevelN true stop_T 8 stop_d_8_35 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 157 [84804271309688073,0x2db0ea0e90e80e01,0x13012dd0e3c0e491,0x2123130360230310,0x2102d0998d109121,0x13063031013102d1,0xe01349101312123,0xbd4dc4d0120dbb9e,0xdb80e05020d1210d,0x20d10dbf0e01070,0xb9210db70db90e05,0x210e4d2012029120,0x106902a0e05020d1,0xe050120d0291201e,18823113678512]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_36 : List (List Nat) := decS stop_W 13 [0x7579076213b97907,0xc976189357907621,0xb2d1435076135790,0xe1e721a13579072,0x72143526d0721435,0xd35790721435f1e0,0xe721435002e721b0,0x143522e621435012,2]
set_option maxHeartbeats 0 in
theorem stop_l_8_36 : LevelN true stop_T 8 stop_d_8_36 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 154 [0x909c0e050102b901,0x79379f4d010490b,0x8e10a921ed0e0501,0x541e01031ec0d01c,0xd016051e61031e0,0xbd1061e0501061ed,0x8d0a8d02d8e0a8dc,0xd101404941e0090a,0x1e09459503171e05,0x1313049049310107,0x1e49049031081e10,0x404908181051e108,0x9050191e15d0108,0x121212021212091e,55577]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_37 : List (List Nat) := decS stop_W 14 [0x3597d621435097d7,0x42e721432e506214,0x21435052e7214350,0x35072e72162e3506,0x2e721435082e7214,0x1435025d72143509,0xb097214355b00986,0x214355b597214355,142863278823]
set_option maxHeartbeats 0 in
theorem stop_l_8_37 : LevelN true stop_T 8 stop_d_8_37 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 86 [0x520d945202452452,0x2121242424520d94,0x6232301d90959209,0x2902982298290262,0x323010213d903123,0x3235021320303010,0]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_38 : List (List Nat) := decS stop_W 14 [0x3b2e507214755b07,0x2e7214350c2e7214,0x14350e2e7214350d,0x5003e72f2e135062,0xd721435013e72143,0x54a04b82d9435052,0x721435023e72143,0x354a0098214333e5,585169061376532]
set_option maxHeartbeats 0 in
theorem stop_l_8_38 : LevelN true stop_T 8 stop_d_8_38 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 102 [0x2121230310303010,0xe1216a1e626a1e59,0x95c1e091b1e121b1,0x602424524595c1e0,0xd1e3236068962689,0xe350c90420392130,0x13131031023021d1,847727812608258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_39 : List (List Nat) := decS stop_W 15 [0x754a07214354a597,0x3e721435043e7214,0x1435063e72143505,0xb83e821435073e72,0x3504b93e82143504,0x82143504b36d8214,0x504b72143504ba3e,0xe7213504b6b76213,0x135a7d07214350b3,7531379623522]
set_option maxHeartbeats 0 in
theorem stop_l_8_39 : LevelN true stop_T 8 stop_d_8_39 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 152 [0x921212030301032,0x2181323018912189,0x926392c939695218,0x3926392c92391203,0x4e1e3430c904301,0x34043d1d050c9043,0x1e4522db9390b939,0xd58d48d4522d339e,0x1ec94522d5c94022,0xd9230f1e44b244bf,0x490b9102b90b9020,0x8de0d50d10b90090,0x90b8d40c8d110d0b,0x44b02e4b8d44904]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_40 : List (List Nat) := decS stop_W 14 [0x4350eb72d94c3506,0xd72d9893502c72d9,0x350c3e7289435046,0x7d7621350b7d7214,0x14350c7d7214350c,0x711d14350d3e711d,0x1d1350621435024d,0xd7e3e41d14350764,0x50f3e741d1435024,8515]
set_option maxHeartbeats 0 in
theorem stop_l_8_40 : LevelN true stop_T 8 stop_d_8_40 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 125 [0x8d10494598948949,0x304c8d1d8d1d8d1d,0x3002e1431303031,0x6263032930093493,0x260632d24624632d,0x242632d2462632d6,0x2102462e1d651249,0xd142d091209142d1,0x8d5e8d095f8d49e8,0xd091212495f8d50f,0x9e8d142d0912142,6595056009]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_41 : List (List Nat) := decS stop_W 16 [0x3514e621435004e7,0x7d6214350d7d7214,0x6214324e0621435d,0x350daeb721434e50,0x4e72435031dda724,0x2135054e62143504,0x92b9621435009ba9,0x143502b862143500,0x5972143500959862,0x435b900982143509,33]
set_option maxHeartbeats 0 in
theorem stop_l_8_41 : LevelN true stop_T 8 stop_d_8_41 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 203 [0x9458959311930301,0x9458959318945895,0x4589590d94592318,0x1891891891593189,0x9129829829829029,72389961181631000,0x2020690413012e09,0x2010222e72105cd1,0xe0e2101ead201270,0x70276901020232e7,0x52420242e0272b92,0x4253b25202409d02,0x2d19d20fa254525b,0x2025b439d29d3b55,0xd4195b05193b152d,0x754552d69420d552,0xd2093dfa20720202,30105673877]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_42 : List (List Nat) := decS stop_W 15 [0x920d72143b90097,0xa821475009721430,0x50092b821435009b,0x21435009e7d82143,0x9821435009f7d8,0x143509ba82189435,0x97621435092b862,0x2143b909621435b9,0x47509621430920d6,36572998903585]
set_option maxHeartbeats 0 in
theorem stop_l_8_42 : LevelN true stop_T 8 stop_d_8_42 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 254 [0x9d2030d245aa2020,0x7eb753740aa45aa4,0x60d22e345eb45eb0,0x45ba59d4a42e32e0,0x34aa5d85d0a3d83d,0x1362e52e4569d59d,0x273969701205372e,0x70210106cd272010,0x27fad20102723912,0x3053070430121010,0x861303530530305,0x1ca62d0704303813,0xa20162d63de8e029,0xd0ca82e0ca730d0c,0x62d7fa02010da62,0xda10792ef0e0da2,0xe30dfa070da02a2e,0xd070aa70aa0aa92,0x753740aa45aa49d3,0xaa2e082e345eb7eb,0x2e13c2eb2e4569d4,0xe070107ca72d753d,0x10107ca72d703df8,13270178]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_43 : List (List Nat) := decS stop_W 13 [0x9e7d721435092b7,0x2143509f7d721435,0x5062d82189435097,0x6243503b59862143,0x3b905976243503b7,0x3b6214750597214,0x8218943505982435,0x62d598621435596c,6427701]
set_option maxHeartbeats 0 in
theorem stop_l_8_43 : LevelN true stop_T 8 stop_d_8_43 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 215 [0xda72d70107da72d7,0x5301da7da210107,0x6130353030135307,0xf920291207043038,0x212e2e069219d02,0x17d209d020807d2,0x302f2e369229d328,0x3190239d09d807d,0x524201913e35903e,0xd42541d202403e02,0xdbae2e20f0d252b1,0xd413ef2e31d54a79,0x9d79db5d20b3d2a1,0xa1d451d31d5ba238,0x595333e1323e2c1d,0x1013086101303019,0x291020402043080,0x6901e2fa0265d02,0x20291219d020243e,1259466035961]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_44 : List (List Nat) := decS stop_W 15 [0x5b9597624353b597,0xd62143b95962143,0x6214755962143592,0x353b597264e43559,0x559724353b596214,0x721475b907218943,0x3b90ba821435008d,0x662143b906c86214,0x4374eb9072147b90,33]
set_option maxHeartbeats 0 in
theorem stop_l_8_44 : LevelN true stop_T 8 stop_d_8_44 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 165 [0xe039d29d317d2921,0x2f90201973e39963,0xb1d463e41d520f90,0x9919e9953f94009e,0x1d589dba53e043e3,0x1393e83ec1d473e5,0x1911911951953a3e,0x3019399519303995,0x40f9043038610130,0x379c5dc3df0d60d0,0x920a9033aa903a02,0x273d0202912020d,0x10202b3e0270230d,0xb9249d0275d02029,0xc3eb3e02c3e02990,0x940a93a45e3e3d3e,3643400762]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_45 : List (List Nat) := decS stop_W 14 [0x84e72143b9008d7,0x218943b9072143b9,0x47500a82147020d6,0x90862147500b8621,0x6214749076214754,0x7500a762147010d7,0x1d721466d7507214,0x2147500b72147507,8933165319]
set_option maxHeartbeats 0 in
theorem stop_l_8_45 : LevelN true stop_T 8 stop_d_8_45 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 333 [0xd93102339e020202,0x3aa9049043080130,0xd3d34504e3f3ea9,0xa59e83179382d49e,0xd79d34a8bdd82d3b,0xe379387924e14e89,0xd5d34af3e399dd3,0xe380a179e382d69e,0xd59d8cdd382d4a89,0x69e3e3269793ba69,0xda9e99ed3d3204e3,0x101314e7cd00bdd5,0xe029183e32b2e52e,0x3a038321e0334eb9,0xee9ed9ec9e320a93,0xec2e62e8ddd24ef9,0xe1ae3830ae193e23,0x133a0303d933a334,0xeba3e33ed2e72e80,0xd2ae790790e3d793,0x830a3a9d3179ba92,0x2d7944e37999d793,0xe79830a3a9d3a9d9,0xd394e84e74e64e54,0xba44e3237930a399,0x34a3a9304ae3ae3,0xd7ae1bd6ae5ae3a9,0xe5d2c4eb4ea4e38c,0x124a92d798ae2020,0xa3a91aae2349ae3,0xae8daecae3125bae,0x2d7920befae3124e,0xe798230a232a4e39,0xe3d237930a2e4ed4,0xcda92bde5d2be1be,0x310102b4e354e799,0xa94be3be0a9010a9,847738548402835]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_46 : List (List Nat) := decS stop_W 13 [0x475076d721474906,0x2d5072147010d621,0x721475061d72147e,0x135040d721894750,0xeb721435018d762,0x761893502c761435,0x350fb7189435018d,585167862068756]
set_option maxHeartbeats 0 in
theorem stop_l_8_46 : LevelN true stop_T 8 stop_d_8_46 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 166 [0xe64e8be7be6be5be,0xa3a93a9d4ec4e374,0xbe830a3a93a93830,0xd933a05ef4eabe39,0x984e3233acbebbe3,0x9e4e394ea93aa93a,0x5f4e3030a031010a,0xbe0a90ebedbe3a90,0x8013005e305303f,0x91a2d1a2d10a9043,0x930101a2d1a2d10,0x91b9d104b0131304,0x8d1a1b9d1a1b9d14,85902851438564108,0x7d6b2d6b2d604b05,0x18916b2d6b2d57d4,105517748756]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_47 : List (List Nat) := decS stop_W 14 [0xc4350724c4350fa7,0x24c435028d7294e4,0x5aeb72135040d6b7,0x714350fb5a714350,0x3502c721a63d1350,0x721a1350eb7263d1,0x50ebc97213502ceb,0xd87a24350eb7243,0x35091d821894350e,137364]
set_option maxHeartbeats 0 in
theorem stop_l_8_47 : LevelN true stop_T 8 stop_d_8_47 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 124 [0x9591201230329020,0x15e1091891591218,0x9d1c9d109115e121,0x6d9d6d9d641c9d1c,0x8918918918916d9d,0x918918918909121,0x9189109189189189,0xd1091e9d10918918,0x9610131e9d1091e9,0x305f9d0430313902,0x2043031010296101,1]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8_48 : List (List Nat) := decS stop_W 13 [0x50e0d721a13502c7,0x1a189350e0d82143,0xd721a18935091d82,0x35091d721a1350e0,0x621a135a5d0721a1,0x4350b4e724350a4e,0xd4e7214350c4e721,0x435031dc97214350,2285812731506]
set_option maxHeartbeats 0 in
theorem stop_l_8_48 : LevelN true stop_T 8 stop_d_8_48 := levelStep_fast (nl := 323) (nx := stop_x_7) (decH stop_P_8 170 [0x32f9d30905930101,0xfb23902390490430,0xb4e7d5fb3394e7d5,0x90101e906130431f,0x139061305f9d3033,0x90f3d3902303e910,0xfb3394c2d5fb0ce3,0x16de9430fb4c2d5,0x4592ce50ad1ce80d,0xd50ad80d093cec2d,0xd16df3d0300ad4c2,0xd0945951ad01adec,0x25e425e09360801a,0x12ad12ad13102124,0x13ad13ad131012ad,0x98298098092913ad,0x14ad14ad14ad1312]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_d_8 : List (List Nat) := ((((((((((((((((((((((((((((((((((((((((((((((((stop_d_8_0 ++ stop_d_8_1) ++ stop_d_8_2) ++ stop_d_8_3) ++ stop_d_8_4) ++ stop_d_8_5) ++ stop_d_8_6) ++ stop_d_8_7) ++ stop_d_8_8) ++ stop_d_8_9) ++ stop_d_8_10) ++ stop_d_8_11) ++ stop_d_8_12) ++ stop_d_8_13) ++ stop_d_8_14) ++ stop_d_8_15) ++ stop_d_8_16) ++ stop_d_8_17) ++ stop_d_8_18) ++ stop_d_8_19) ++ stop_d_8_20) ++ stop_d_8_21) ++ stop_d_8_22) ++ stop_d_8_23) ++ stop_d_8_24) ++ stop_d_8_25) ++ stop_d_8_26) ++ stop_d_8_27) ++ stop_d_8_28) ++ stop_d_8_29) ++ stop_d_8_30) ++ stop_d_8_31) ++ stop_d_8_32) ++ stop_d_8_33) ++ stop_d_8_34) ++ stop_d_8_35) ++ stop_d_8_36) ++ stop_d_8_37) ++ stop_d_8_38) ++ stop_d_8_39) ++ stop_d_8_40) ++ stop_d_8_41) ++ stop_d_8_42) ++ stop_d_8_43) ++ stop_d_8_44) ++ stop_d_8_45) ++ stop_d_8_46) ++ stop_d_8_47) ++ stop_d_8_48)
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 stop_l_8_1) stop_l_8_2) stop_l_8_3) stop_l_8_4) stop_l_8_5) stop_l_8_6) stop_l_8_7) stop_l_8_8) stop_l_8_9) stop_l_8_10) stop_l_8_11) stop_l_8_12) stop_l_8_13) stop_l_8_14) stop_l_8_15) stop_l_8_16) stop_l_8_17) stop_l_8_18) stop_l_8_19) stop_l_8_20) stop_l_8_21) stop_l_8_22) stop_l_8_23) stop_l_8_24) stop_l_8_25) stop_l_8_26) stop_l_8_27) stop_l_8_28) stop_l_8_29) stop_l_8_30) stop_l_8_31) stop_l_8_32) stop_l_8_33) stop_l_8_34) stop_l_8_35) stop_l_8_36) stop_l_8_37) stop_l_8_38) stop_l_8_39) stop_l_8_40) stop_l_8_41) stop_l_8_42) stop_l_8_43) stop_l_8_44) stop_l_8_45) stop_l_8_46) stop_l_8_47) stop_l_8_48)
def stop_x_8 := toC16 stop_d_8
theorem stop_n_8 : 733 = stop_d_8.length := by decide +kernel
def stop_P_9 : List (List Nat) := [[374,102,389,372,276,185,186,412,392,423,326,3,429,48,336,289],[371,310,194,234,192,419,199,338,207,52,211,43,341,51,158,29],[428,60,262,298,213,93,265,288,208,255,138,85,162,163,430,431],[432,433,434,435,436,437,45,46,58,59,600,66,604,607,72,89],[117,441,35,36,37,38,39,41,42,44,508,53,55,56,57,62],[591,384,70,71,73,279,80,84,705,87,88,90,727,728,94,111],[114,133,134,894,916,139,140,141,156,157,360,164,1063,1064,418,169],[364,176,1150,366,220,442,445,446,449,450,452,455,456,183,458,459],[463,40,464,474,475,477,488,509,512,513,514,517,518,519,521,522],[524,525,526,528,529,530,531,532,182,536,537,543,54,544,557,558],[562,61,588,63,593,594,595,65,599,605,606,609,610,69,613,614],[618,619,620,623,625,626,627,628,629,632,633,77,674,675,682,689],[690,698,707,708,91,723,724,92,95,96,748,749,758,762,98,99],[101,103,104,105,106,107,785,108,109,110,112,113,118,818,819,120],[829,830,122,837,840,846,851,852,853,854,855,125,127,200,129,887],[130,131,132,892,921,941,942,136,302,137,967,975,980,982,983,142],[143,144,30,146,147,148,150,151,31,33,154,155,357,1035,1036,159],[359,1038,160,1046,361,165,362,166,167,168,1129,363,1132,171,1136,172],[173,175,1146,177,178,179,180,181,367,28,438,32,34,440,443,444],[447,448,451,453,454,457,460,461,462,466,467,468,469,470,471,472],[473,476,478,479,480,481,482,483,484,485,486,487,47,489,491,495],[496,497,498,501,502,49,505,50,506,507,510,511,515,516,520,523],[527,535,538,541,542,549,550,551,552,553,554,555,556,561,565,566],[567,570,571,574,575,578,579,580,581,582,583,584,585,586,587,589],[590,592,596,597,598,601,602,603,608,611,612,615,616,617,621,622],[630,631,635,637,638,639,641,642,643,645,646,647,648,74,75,76],[655,656,657,658,659,660,661,664,665,666,669,78,79,673,676,81],[680,681,82,683,684,685,686,83,691,692,693,694,695,699,700,701],[702,706,709,711,713,714,716,717,719,720,729,730,731,732,733,734],[736,737,738,739,740,741,742,744,745,750,751,753,754,755,756,757],[761,764,765,766,767,768,770,771,772,774,775,100,777,778,779,781],[782,783,784,787,788,789,791,792,793,795,115,116,258,798,800,801],[804,805,806,807,810,811,814,815,816,817,820,822,823,824,119,826],[827,828,832,834,835,836,839,842,843,844,845,847,848,856,857,858],[859,860,861,862,863,864,865,866,869,126,871,872,873,874,875,876],[877,878,879,880,882,884,885,886,889,891,893,895,897,898,899,901],[903,907,908,909,910,911,912,913,135,914,915,264,917,918,919,920],[924,925,926,927,929,930,931,934,935,937,939,940,943,944,945,946],[947,948,950,951,958,959,962,968,969,974,976,977,978,979,981,985],[989,145,1002,1003,1004,1005,1007,149,152,1015,1016,1019,1020,1021,1022,153],[1031,1032,1034,1037,161,1041,1056,1057,1059,1065,1066,1067,1068,1073,1076,1077],[1078,1079,1084,1088,1089,1091,1095,1096,1097,1098,1102,1103,1107,1111,1112,1128],[1130,1131,1134,170,1139,174,1140,1141,1142,1143,1144,1145,1147,1157,1161,439],[358,465,490,492,493,494,499,500,503,504,533,534,539,540,545,546],[547,548,559,560,563,564,568,569,572,573,576,577,373,67,624,634],[636,640,644,649,650,651,652,653,654,662,663,667,668,670,671,672],[677,678,679,687,688,696,697,703,704,86,710,712,715,718,721,722],[725,726,735,743,746,747,752,759,760,763,769,773,776,780,786,790],[794,796,797,799,802,803,808,809,812,813,821,825,831,833,838,841],[13,849,850,867,868,870,881,128,883,888,890,896,900,902,904,905],[906,922,923,928,932,933,936,938,949,952,953,954,955,956,957,960],[961,963,964,965,966,970,971,972,973,984,986,987,988,990,991,992],[993,994,995,996,997,998,999,1000,1001,1006,1008,1009,1010,1011,1012,1013],[1014,1017,1018,1023,1024,1025,1026,1027,1028,1029,1030,1033,1039,1040,1042,1043],[1044,1045,1047,1048,1049,1050,1051,1052,1053,1054,1055,1058,1060,1061,1062,1069],[1070,1071,1072,1074,1075,1080,1081,1082,1083,1085,1086,1087,1090,1092,1093,1094],[1099,1100,1101,1104,1105,1106,1108,1109,1110,1113,1114,1115,1116,1117,1118,1119],[1120,1121,1122,1123,1124,1125,1126,1127,1133,1135,1137,1138,1148,1149,1151,1152],[1153,1154,1155,1156,1158,1159,1160,1162]]
def stop_d_9_0 : List (List Nat) := decS stop_W 12 [0x4e43507214302987,0x5e721435005e721f,0x1435096d72143501,0x4350721435025e72,0x721435045e735e21,0x50299a8214350f2d,0x8214350692982143,142863247865]
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 218 [0xb7b6b5b742919545,0xd50ed29cbbbab9b8,0x28728196a525280e,0x73626562194a6219,0x5625929019769706,0x61ed09659293626,0x70736383532190a3,0xed292ed290193039,0x7296282193282622,0xf233ed2911927169,0x33ed293638353660,0x7b9767197534ed09,0x2d7a890397528c73,0x909979c29862960c,0xc196296089062962,0x2962936ed675ed69,0x4a6e2d0d2d69c09c,0x77edb9ac197b9296,0xb91391ac2938edb9,0xac1ac29b92913929,265098833337]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_1 : List (List Nat) := decS stop_W 8 [0x2999821435019298,0xd914350298214350,0x29821435029da82,0x14350295a8621435,0x298218943502982,128062517]
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 358 [0x90290797bc292293,0x9ed3bc1932932903,0xbc329792963b937,0x9aed2930a313d0bc,0xb916178cbed17cc1,0x6971891cc2961b91,0xc1cc293291293291,0x9543d5b533d23d1c,0x29b919b971ed07ab,0xd2db975b501029b9,0x6543d543d7107ced,0x6dedb9363db953d5,0xdc17eed676197629,0x7a65dc6b53fed656,0x10f2d676b5010681,0xd7b573d656dc5dc7,0x27a101012760f583,0x901993d74ed07a01,0x77b529860f7a2722,0xd723d113d010c2d5,0xd78c03fd2fd1fd0f,0x3d5195fd583d294f,0xa3d353d57fd6fd8,0x2937b9060b906b3d,0x53ec178fd3731973,0xa10105ec8b563b93,0x5ec33d301078b327,0x101fc9bc3d3535ec,0xc9b3619171291293,0xfc3fc39fd673101f,0xd363d6537bfdafd3,0x10100dab2a3636a3,0x29029b91907010b9,0xe2db910100dab2a,0xd2a00d7b9cfd01,7392678754672]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_2 : List (List Nat) := decS stop_W 10 [0x29fa821435029c98,0x154d435088214350,0x55e72154d435072,0x821435065e721435,0xa1d088264d143508,0x721435a1d0721435,8928954206]
set_option maxHeartbeats 0 in
theorem stop_l_9_2 : LevelN true stop_T 9 stop_d_9_2 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 235 [0x6dbefd6761976296,0x6101dbbb6b967ffd,0x3d6101dbbb6010,0x36c3db3d0db1db01,0xe3eb00e373197329,0x3b9101ebcb3b9710,0x9eb1eb3b9101ebcb,0x89039754736373db,0x67a920e751971970,0x2530e2852703d3d7,0x542842928230e56a,0x194342654242909,0x9293941464139429,0x960fa9740ea94291,0x864a60fa9350ea91,0xf642908946997019,0xe646193c60f67b60,0x409946865670e060,0x2656259606940646,0x690e0680e0965936,0xf6449454d60f2429,39486504544]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_3 : List (List Nat) := decS stop_W 10 [0x4350743d21435088,0x821435085e743d21,0x572d072143572d08,0x8821435089a82143,0x43508f9821435069,0x8998214350198821,2179920]
set_option maxHeartbeats 0 in
theorem stop_l_9_3 : LevelN true stop_T 9 stop_d_9_3 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 260 [0x9293469414189429,0xd3d17b0ea0e14291,0x9a9161a916f60f17,0xac0e0a3424169242,0x262824298262c0e0,0x3947970192341194,0x63a937070f342930,0x79432353d0e04319,0x3e0e094340394040,0x9f0e3e0e36383532,0x37a97671975301e0,0x40e3d708903910d7,0x60894699704294a6,0x629321e6711e6429,0x9614d004d64f3d64,0x29341ea9731ea942,0x4a92939414a91394,0x4da9134da9424d29,0x39479704290a344,0x2963a93751e34293,0x9364d0454d343479,0xa9161710d61e1742,0x6941418942961a91,0x4d1474d294329314,38104]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_4 : List (List Nat) := decS stop_W 8 [0x1435088214379087,0x882143508da82d9,0x21435085a8621435,0x4350882189435088,9362687466699297]
set_option maxHeartbeats 0 in
theorem stop_l_9_4 : LevelN true stop_T 9 stop_d_9_4 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 356 [0x71ef0e195196a195,0x51974d54d24df3d7,0xdd4dc4db4da4d519,0x80e60ea95f4d5be4,0x10270f170fa94a97,0x10781e04da975b50,0x565f4d519a95f4d7,0xf691ea9315da905d,0x65a1e6764470f370,0xd6b53b1e65620d19,0x76b50106840e6520,0x5620d520d71034d6,0x5220e535d7b525d6,0x1ed0e012a0e1010,0x570f272d3d0445d7,0x77b5870f770f670f,0xe784d164d010e3d5,0x710d0f1ee1ed1ec1,0x1912ea4d535d402e,0xd305d532e22e35d5,0x7a9060a90665d055,0x42e3734a70f970f3,0xb563a935330d1935,0x8b32b0e1010530d8,0x530d530d94d30107,0xf310140d9b75d353,0xd9b36417c70fb70,0xd340d352e6731014,0x2e62e340d31935b4,0x363655d315d65377,0xe70ea910150dab2a,0xfd70fa940701090,0x4da910150dab2ae7,0xd2a50d7a982e0101,0x6a9392ea97050dc4,0xba2e6764080ff70f,0x1fbbb6a967b2e6f,0xfbbb601064950e61,0xd4d6fb01044d6101,3742483468539]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_5 : List (List Nat) := decS stop_W 10 [0x5074d72143508fa8,0xd784d21435072143,0x8c35039721435094,0x3982143506939821,0x35039f9829b14350,0x98214350393a8214,8928952723]
set_option maxHeartbeats 0 in
theorem stop_l_9_5 : LevelN true stop_T 9 stop_d_9_5 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 270 [0xc2e3734280f180f3,75658746274177804,0xc3a91010ccb3a91,0x4636325da90ce4d3,0x65595362655968a6,0xf2e6559559010e2e,0xc903e269169285d5,0x3e285d585d242c92,0x835360d31a328261,0xd23e3010560d563,0xe45233e353560d56,0x98295d53e4294543,0x4999a5d709998499,0xe99a5d9910890699,0xe380f170d0773e63,0x99a5d01071799483,0x17d5dc5d1b5d9909,0x1588a1817171793e,0x1815a3e1e5d17199,0xd1714e2e181e5d14,0x908b3e71799781e5,0xc91c791f5d701708,0x791039792c709792,0xe792c791379003e2,0x97e3e0170d0d3ec3,0xc3c07170107942c7,401351130519442]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_6 : List (List Nat) := decS stop_W 9 [0x3503982143519397,0x214350399988a214,0x39a9721435039a98,0x9862135039721435,0x4350398218943503,0x21435039c987a21]
set_option maxHeartbeats 0 in
theorem stop_l_9_6 : LevelN true stop_T 9 stop_d_9_6 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 233 [0xf3e0979279c94c79,0xd7909792cd93c079,0xd971704e17136d26,0x171791521a121417,0x46d14121514e146d,0x6d146d171423e121,0x34e724e17566d725,0x710470203977944e,0x986d72076d7173c0,0x9793c64e54e096dd,0xd9a6d09d9480f02d,0xd580f5358180d520,0xd16d06df5d1b5d80,0x6da6d76d56d36d26,0xf6de6d4d6d14c6db,0x7d184e80d74e580d,0x15190d10910517d0,0x13e161491315680f,0xd1770d95d190d13,0x1007d1594e190d19,0xd780f1251a0d109,0x4e17b4ea4ec5d12a,0x2880f121a0d1a0dc,0x15cf4ee4e1d4e715,0x25c33e1215c10910,419007368582609]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_7 : List (List Nat) := decS stop_W 11 [0x509a721435039fa8,0x218c4350698218c3,0x95e07218c4350198,0x218c4355b0821435,0x43507218c4354a08,0x7214350b5e721a5e,0x214350721c5e4350,3422]
set_option maxHeartbeats 0 in
theorem stop_l_9_7 : LevelN true stop_T 9 stop_d_9_7 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 153 [0xd05e17158980f18,0x1b0d109101515e1b,0x251b0d18b0df2e18,0x425e092902429405,0xe092904040900940,0x4040900947940435,0x9292329819519290,0x80f0986701951951,0x190b80f09237090a,0x5902048686846095,0x9042842968268596,0x45e3208405232430,0xf294e942323245e3,717558054673536]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_8 : List (List Nat) := decS stop_W 13 [0x50e5e721435007d7,0x721898c435082143,0xca09a82143f5e09a,0x72143ca09a721435,0x2143ca0621435ca0,0xe4350721435006e7,0x721435026e72116,0x435034d727d21435,33]
set_option maxHeartbeats 0 in
theorem stop_l_9_8 : LevelN true stop_T 9 stop_d_9_8 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 245 [0x8255e1902923042,0x55e4201053e24296,0xf84929a24292091,0x195d0900904873e8,0xf0230502090090b0,0x72865e6a52508f80,0x7525209565e2852,0xa275e87286a50707,0x870719519520906,0x9302196081951902,0xe519521951951951,0x5e5256a1995e5085,0x256ad5e2c5eb5e8a,0xa190f219090f8195,0x68a806ef5ee5e286,0x9285962859290f65,0x9659720868670905,0x7d390f3531a82685,0x7209027d3827d382,0x19026e425216e010,0x19252c9826226e52,0x8590fc0d2c0d490f,0x1c0d28c0d10d08c2,9]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_9 : List (List Nat) := decS stop_W 10 [0x6a9a72136e43507,0x8214350699a82135,0x199a82143503a9a,0x214350a99a821435,0xa09a8214355b09a8,0x76213509a7214354,8913984107]
set_option maxHeartbeats 0 in
theorem stop_l_9_9 : LevelN true stop_T 9 stop_d_9_9 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 185 [0xe336e23087042327,0xe690f5232329a236,0x45446e2528775e43,0xa5e060998508237d,0x9050809080604909,0x70b5e72993e09840,0xc5e0307925020970,0x905020902316e09,0x29d9704e47d09204,0x756e08050270d5e7,0x9190568790f08709,0x532890f02700970,0xe85e250095270919,0xe3d0c2d9a28d0de5,0x520d0d2447d28d0d,0xe2f5e5252428d0d8,0x66e2087072aa066,9]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_10 : List (List Nat) := decS stop_W 12 [0x43506218943509a8,0xc06214359c072b4d,0x60c214350724359,0x621435ac070c1435,0x4350696a81435ac0,0x6a82143506af9821,0x435196a721435019,33]
set_option maxHeartbeats 0 in
theorem stop_l_9_10 : LevelN true stop_T 9 stop_d_9_10 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 273 [0x2990f020906e0301,0x2090090b37d0903,0xe86e476e49545085,0x654584649596e596,0x3626559601057d64,0xd29b6ea6e6559559,0x65596d6e4c6e5457,0x5e6e5e6eb90fa90f,0x2477d67d24169254,0x6e2e0d5e0de92423,0x17e46e54582607ef,0xd37e4277d67d27e4,0xd90f2c90f5e0d5e0,0x487d343010545243,0x352b52b5638352b1,0x67e5487d2957e47e,0xfe90f352b4377e4,0x4999429852b52bf9,0x29167e0417e89464,0x40487e01f0d07994,0x7d97d19909994041,0x57d18429142925ea,0x479214141477e27e,0x7d24c6e0476e3979,0xe01f0d0794791346,0x9794141047942997,0x2097977d27920790,414556569079616]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_11 : List (List Nat) := decS stop_W 9 [0xa96a72143506a998,0x218943506a821435,0x6ac987a2143506a8,0x143506afa8214350,0x5069821435046e72,0x21dc4350721dc43]
set_option maxHeartbeats 0 in
theorem stop_l_9_11 : LevelN true stop_T 9 stop_d_9_11 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 220 [0x6e142914179435e1,0xe94141487d12d6e8,0x9109d94794d942d9,0x13151a0f15101d10,0x7d101d13f6e16149,0x7e101d101d17f0d3,0x6e18111d1091015a,0x11d2a0f12547e12a,0xd407c7eb7e197d81,0x1523a0f12111d111,0x1091016ce7ed7e14,0x216c57e12614916c,0x4a0f1816c16ca7d1,0x910121df7e17158,0xd1307eb6e18121d1,0x1965619121d18121,0x8970676196263626,0x905059080196197,0x906090098404963e,0x73e2b7d11e5ed064,0x21908e2b7d285249,10780114214]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_12 : List (List Nat) := decS stop_W 11 [0x93a72143506956e8,0x214350d0d7243506,0x3507f0d214350698,0x21435066e7f0d214,0x507c7214350697c8,0x9829b43506972143,0x4350698214350196,35361]
set_option maxHeartbeats 0 in
theorem stop_l_9_12 : LevelN true stop_T 9 stop_d_9_12 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 235 [0xf5a0f0649090998,0x97099706059016a,0x29d7dc7d64906099,0x97a0f353ba309046,0x70d5936538a0f25,0xd3631d0905936f0d,0x918e090306090141,0xed64906090096906,0x9228e0102e7d21e6,0x62e7d52190e7d424,0x596262596ca23262,0x8904020209159262,0xe096060903964909,0x51d3493236096938,0x3e51d3da63235323,0x51d48e303987e08,0x46836368e58e051d,0xe18e678e9a0f4787,0x8e4878788e429438,0x903903020490309,0x906049090690328e,0xa8e8969891094040,0x6948969894694694]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_13 : List (List Nat) := decS stop_W 9 [0x69a9821435069998,0x1435790698214350,0x69821435069bc82,0x35069b1d8214354a,0xda72d94350697214,0xc1d3506982435069,532]
set_option maxHeartbeats 0 in
theorem stop_l_9_13 : LevelN true stop_T 9 stop_d_9_13 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 213 [0x6989036981496961,0x8969891696694989,0x969469489448e892,0x9d8ec8e0929b8e08,0x1094040709290604,0xf7d190996aa0f06,0xd07f3d990990508e,0xf7df8ee8e06490f7,0x9010999290689960,0xba0f061009705080,0x9649090708909036,0x690406962030600,0x9080697069190501,0x49ca0f0505008d09,0x8d04dd2d58e31d0,0x8d089044999099,0x609e4928d18d0609,0x65596819e6496465,0x590690990995968e,0x9099202050901090,0x60490900970890]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_14 : List (List Nat) := decS stop_W 9 [0x696b86214350698,0x214350695a821435,0x69c977a24350697,0x829b143501982435,0x35790829b1435099,0x2143576e0729b14]
set_option maxHeartbeats 0 in
theorem stop_l_9_14 : LevelN true stop_T 9 stop_d_9_14 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 199 [0x860241d05080901,0x29e6908b5d09da0f,0x9659e049e09439e,0x604938d18d05969e,0x4069699ea0f0990,0x7050209010604909,0xf0828d099097099,0x60490979e04068fa,0x9890809020309010,0x303058d0848d0900,0x8d14d0e2d490b0f0,0x8d44906997d0c5d5,0xe646da689e490905,0x7d0d5d5963594999,0x148d38d09059069a,0x94394397a9e39439,0x414b9e1413943943,0x185c9e1871714141,0xe157a7e9ed9e1b0f,0x19219492981929f9,15327334803]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_15 : List (List Nat) := decS stop_W 11 [0xb1d829b14354a08,0x14350d4d729b1435,0x6b829b14c1d35082,0x6e14350729b14350,0x6e07214350e4d728,0x2113d43507214359,0x14350723d2143507,8253]
set_option maxHeartbeats 0 in
theorem stop_l_9_15 : LevelN true stop_T 9 stop_d_9_15 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 221 [0x17172b0f12931717,0x712931292170ae13,0x9029251420213171,0x8d288e84272868d1,0x517172868d1f9e86,0xb0f1821ae1871218,0x4910143121517173,0x302ae32ae3432143,0x1292324249383502,0x8e49242949278d19,0x8278d20ae178d429,0x1971394974a194a6,0x94a1931921949518,0xaa3e288d31e7ed11,0x8d15219088d28528,0x49298d41e18ed288,0x5219198d42ca3ae2,0x349101a8d349298d,0x9a8d3a8d4ae3ba12,0x835354b0f3235ae4,55129235]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_16 : List (List Nat) := decS stop_W 9 [0x19f98243503af97,0x8a214350f9821435,0xa9f98214350f9998,0x1435790f98214350,0xb1d8214354a0f982,0x350daf97214350f9,36]
set_option maxHeartbeats 0 in
theorem stop_l_9_16 : LevelN true stop_T 9 stop_d_9_16 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 217 [0x6ae48749678e4494,0x921ca39318787429,0xae39b8d390939033,0x39839b8d09439133,0x39b8d394043947ae,0x14141414b8e14291,0x1413913121ba1214,0x8d141698ae181c8d,0xc8d1414144ae121c,0x9842939429a8e391,0x414397d8d3989ae3,0x1914a585b0f18039,0x8d171724d1391e8d,0xe8dcaebaeaae181e,0xd1713186b0f13101,0x1f8d3971739139f8,0x31213121f8ddae18,0x9d1710109d39291,0x1d86168109d17171,0x4d1f2deae845ae86,0x1d161d39139861d3,22]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_17 : List (List Nat) := decS stop_W 11 [0x96b8214c1d350f98,0x4350f9c97214350f,0x503a8214350a6e72,0x1c4d4350721c4d43,0x6e7214350b6e3a82,0x2143503a8214350c,0x6e753d214350753d,34878733]
set_option maxHeartbeats 0 in
theorem stop_l_9_17 : LevelN true stop_T 9 stop_d_9_17 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 202 [0xb171582819d1710,0xfae18119d119d171,0x9d391418127b0f12,0xaa29d17100be1812,0xaa39129d17817121,0x939414391498b0f1,0x3d34971d49649185,0x3913918171d44d10,0x61929818171d171d,0x470196192926362,0x25742707097c7d05,0xe2621901be2c7d84,0x970706047828281b,0x43da6549b0f24290,0x694304d7d0929090,0x6ae1d7d024290904,0xe521902be4230420,0x142624293262622b,9]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_18 : List (List Nat) := decS stop_W 9 [0x2d072143522d03a8,0x14350193a8214352,0x3a82143503a9982,0x43503abc82143579,0x1d8214354a03a821,0xd3503a82143503ab,136385]
set_option maxHeartbeats 0 in
theorem stop_l_9_18 : LevelN true stop_T 9 stop_d_9_18 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 134 [0x4309069404090204,0x340394040b3e4323,0xbe632353233be094,0x929b9e0634be0903,0x9e69094040709290,0x469489429896929a,0x7070756ab0f02989,0x506076be5be06490,0xf02900970707298,0x20306009070736bb,0x2020570697070729,118059088]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_19 : List (List Nat) := decS stop_W 9 [0x3a6b862143503a8,0x2143503a5a821435,0x1999721435019998,0x8214350e6e721435,0xc43507215c435019,0x21435019f6e8215]
set_option maxHeartbeats 0 in
theorem stop_l_9_19 : LevelN true stop_T 9 stop_d_9_19 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 206 [0x844be0205080901,0x7be6908f5d09cb0f,0xe0969be0094078be,0x907402db0f0204ab,0x807097050270604,74797441459219215,0x900989080730209,0x327c0943403927c3,0x7c3201027c346901,0x1920917c32532091,0x3193193632319353,0x193193193039707,0xf3ec3e0905030902,0xa030900920794c1c,0x9d3e239d51e9ed33,0x9cbe239d2852c92c,0x9079282839d0521,0x9090133a0c0ffb0f,0x30790970797037]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_20 : List (List Nat) := decS stop_W 10 [0x93c8204d14350198,0x2143503c72143501,0x3501981435019a97,0x78a143501978a214,0x57901988a2143519,0x821435019bc82143,142863609881]
set_option maxHeartbeats 0 in
theorem stop_l_9_20 : LevelN true stop_T 9 stop_d_9_20 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 192 [0x9390390906030901,0x909390408090dbe0,0x9ebe39093030906,0x63626562596ca646,0x6907ae697e0e3e59,0x5360cefbe0590590,0x903c4329359d49d4,0x1ce2936901324310,0x9203232434241024,0xf4ebedbe37274323,0xce427274292ce1c0,0x325ce15ce4ce233,0xbe069d1907932c0f,0xd070754d7907905c,0x69d38ce7ce6ce069,0x97907903279279d0,0xd009209050209010,0x39090633c0f03189,9466000]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_21 : List (List Nat) := decS stop_W 9 [0x1982143501982d8,0x1435019821492d35,0xa821435019cc82d9,0x435019821435019d,0x96b8614350197621,0x4350195a72143501,1]
set_option maxHeartbeats 0 in
theorem stop_l_9_21 : LevelN true stop_T 9 stop_d_9_21 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 241 [0x1099d04039380603,0x99d0707099d19050,0x9090793080509010,0x901039ce09009703,0xc0f0230831d05020,0xcce24bceace39094,0x95c0f079a9d09009,0x9013dce090407937,0xf02b9d0970905080,0xdefce0ece40326c0,0x2390908060901090,0x91de023090109009,0x944c1c0226d06d0,0xc0f3de0932de0c9d,0x533a07902030307,0xf8c0ffbe41d0503,0xd16d793a64d13d9c,0xdd9d03907947d036,0x3a1ad0ad4f9d04e9,0xe3a5de4de89d79d0,0x27de03b9da9d06d,0x9013a9de8de0902,0x5307909207970279,0xce3532ad3233a343,0x2ad0390790792ad0,144]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_22 : List (List Nat) := decS stop_W 10 [0x19c987a214350198,0x8a14350997214350,0x3579088a21435a97,0x8a214355b088a214,0x4a088a21435082d8,0x143507e078a21435,0x8a21492d35082]
set_option maxHeartbeats 0 in
theorem stop_l_9_22 : LevelN true stop_T 9 stop_d_9_22 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 124 [0x23909ade03030901,0x93904bde0900920,0x92390903030901,0x1452324145229209,0xde12ddecde171724,0x89751191ac0f725e,0x7171bc0f72961717,0x1717171717612981,0x296292192917170a,0x7171192919323619,1577553]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_23 : List (List Nat) := decS stop_W 10 [0x47d78a214350cc8,0x8a21894350821435,0x435088a214350fa8,0x138d435078a2138d,0x9988a21435017e82,0x3544d072143544d0,584103796699668]
set_option maxHeartbeats 0 in
theorem stop_l_9_23 : LevelN true stop_T 9 stop_d_9_23 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 180 [0x171cc0f725fde127,0x7280ee1902925142,0x9120910ee3ce2842,0x2698969313691896,0x1698917122ee1ee1,0x41691693131693ee,0x6101461281698941,0x259659010646814,0x1429120302626265,0xd172123216914146,0x3ad1717aed0a313a,0x18970a190a313ad1,0xa619819512197137,0x61ebed1190a19290,0x4ad28521a14e24ad,44137987776912]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_24 : List (List Nat) := decS stop_W 10 [0x998214d14350998,0x1d435072101d435,0x997214350a999821,0x1435a999714350a9,0x998214357909982,0x35082d998214355b,9362704982180372]
set_option maxHeartbeats 0 in
theorem stop_l_9_24 : LevelN true stop_T 9 stop_d_9_24 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 219 [0x9189691612691391,0x6910169894ee6916,0xee16918969121281,0x4610159616989695,0x2596590108ae6ba1,0x30267ee6ee262650,0x429039241ce32020,0xee6949ee148ee142,0x432324343410243a,0xe4ee242932cedc0f,0x327274294bee245e,0xf120091ec0f324ce,0x8915ad1910a52fc0,0xecee15ad171774d1,0x106ad15adeee12de,0x91896916120d0f12,0x1612169169897172,0xd892917ad1710812,0x1291317ad171717a,0x18ad31731318ad17,6317]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_25 : List (List Nat) := decS stop_W 11 [0xc99821492d350998,0x614350997214350c,0x350998143505a997,0x214350fa99821894,0x350a9821435027e7,0x7212a350a97212a4,0x212a3506212a4350]
set_option maxHeartbeats 0 in
theorem stop_l_9_25 : LevelN true stop_T 9 stop_d_9_25 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 236 [0x710b691528126910,0x1d0f12fee1269169,0xad891419ad171052,0xd19ad17170fe1219,0x56ee281d2513a2aa,0x6956d281d84d123d,0xd216ad281d242691,0xee291d2313aad281,0x89291d94d133d247,0xe1693191d191d891,0x698969369189693e,0x891416932ee1fe12,0x2319291693169169,0x4701931929319363,0xd749d2fe0805a1d0,0x932d0f0094d90486,0xfe33fe845a1d4290,0xf34386d459d5fe4,0x2d9496d266d7093d,0x36fe29a49d28e924,0x289a05254d0f2190,0x7fe4296d66d42928,0xf9abee259d348c8e,0x8fe7d0f326d0f5d0,13474765368]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_26 : List (List Nat) := decS stop_W 11 [0x8ba972143508ba98,0xa98213508b621350,0xb4350a972bb14350,0xe9a982bb435062b,0x724350e9a9721435,0x24350e96214350e9,2285819726488]
set_option maxHeartbeats 0 in
theorem stop_l_9_26 : LevelN true stop_T 9 stop_d_9_26 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 221 [0x9afe9fe04a1d0472,0x1d407094d970929d,0xedfecfebfe4299aa,0x904340929d973ef,0xffe8ee439aed8e45,0x929100f000f3ffe5,0x40906b1d04bfe080,0x9fe43fe842909009,0x4354e43dab1dcfe,0xee43494824e42909,0xf349383300f200f9,0x298049400f838200,0x293b1d04dfe4fe09,0x49b1d40900940709,0x3efeafe5fe2fe429,0x6460904364e40929,0x34e4636265625968,0x96da6940d8d64640,0x63bad60600f500f5,0xd9d0f8d0f596d8d4,0xee4356e44e4293ba,0xf3da800f3700fdaa,0x53ad0f029a00f900,0xf300f056fe7d9190,0xfc00fb00f0707700,474368]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_27 : List (List Nat) := decS stop_W 8 [0xb0a98214350a9bc8,0x4350a982d8214355,0x9821492d350a9821,0x50a9cc82d914350a,0x8214350a9da82143,26327863465]
set_option maxHeartbeats 0 in
theorem stop_l_9_27 : LevelN true stop_T 9 stop_d_9_27 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 178 [0x80502709d9292d92,0xbd0f0290097800f0,0x90706049058fe763,0x508707298060300,0xd940805707070608,74038297134911616,0xf024500f08050209,0x7f00fe00f3909cd0,0xdd0f0d9090092040,0x8050873010f074d9,0x42ed0f02097600f0,0x90109210f110f040,0x923909060805020,0xf0805020901090,0x2a6d76d097de03a9,0x310f009407dadcad,1141960851]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_28 : List (List Nat) := decS stop_W 13 [0x50a98214350a96b8,0x14350a9c987a2143,84849399078735986,0xab72fc4350621435,0x724350ab6214350,0x7aa143506aa21435,0x14350ea6214350ea,142862874887]
set_option maxHeartbeats 0 in
theorem stop_l_9_28 : LevelN true stop_T 9 stop_d_9_28 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 292 [0x10f510f072721de7,0x97a00f400f050276,0xf02090107097d,0x92023909bdebad08,0x1093907ade030900,0x906049100f02090,0x6054042952909239,0xad6a95e504243484,0x202030608080605e,0x897039705771e530,0xd50710f5ead5ead7,0xfceecde6ce495fa,0x49810f5fad5fadb0,0x953626559fd0f646,0x9559010aaec9e655,0xf0e0fa10f910f655,0x53e0f2e0f65591e0,0xfdeedde7ce50bd,0xe01021b50bd50bdc,0x251b44e0fd00f28c,0xf21b5e0f21b5f925,0x8e51b5826c10fb10,0xf26e0f5bebaed9ee,0x8e0f1bd10f51b7e0,0xe0f343ae0f29e0f5,73722624952581803,0xbd35ea5eaeeeede3,0xfce0ff10fe10f351,0xee0f31bd5ea19de0,0xaee9ef8e5ea5fe0f,0x20f195ea5ea6bec,0x92519f9195010107,1454870450257]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_29 : List (List Nat) := decS stop_W 10 [0x4357908621357907,0x87a2143579082189,0x790fa821435790c9,0x721435047e721435,0x35067e721435057e,0xbc8621350bc7214,35165237]
set_option maxHeartbeats 0 in
theorem stop_l_9_29 : LevelN true stop_T 9 stop_d_9_29 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 226 [0x9d010c1da4d710f5,0xf220f120f06ad17,0x810f85c1d5420f32,0xd3bd2bd5c1d1bd35,96191100373569473,0xf03d1d010d1db4d1,0xd3b10f06490650f0,0x4bd15620f0d1d0d1,0xe1d01010e1dc4d10,0x25e10f02910f080,0xe1d50190e1d1f0f,0x9050522f0f023907,0x9106bdd4d1016bd1,0x106bdf10f0264900,0x533f0f0389075bd,0xde4d1015720f07bd,0xc10fa10f0800917b,0x7284f0f194207bd3,0x87585f0f19421926,0xf0f26f0f42095193,0xf19c942f958f0f7,0xd52525219287589f,0x8bd5258bd89d288b,0x1090625020910128,35704049673]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_30 : List (List Nat) := decS stop_W 11 [0xd507214348d55b08,0x4355b058d8214348,0x5b0821435058d721,0x68d435072168d435,0x5b082143577e0721,0xd214350778d21435,0x25d821435087e778,558060976]
set_option maxHeartbeats 0 in
theorem stop_l_9_30 : LevelN true stop_T 9 stop_d_9_30 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 160 [0x96291717174a1296,0x4243484542454142,0x1917171197617471,0xa29512121519bd4a,0x961674a312121314,0x956719bd19bd713,0x820f2842af0f7090,0xbf0f1943258820f5,0x193653cf0f219367,0x900936090101910,0xd4df0f20102abd2a,0x94232a262abd2aab,0x97019267262ef0f1,7090269871675686]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_31 : List (List Nat) := decS stop_W 11 [0x355b0821435025d7,0x7214355b05a86214,0x350a7e72143597e0,0x50721b7e43507214,0xd7e143507c7e2143,0x507214315d54a082,0x354a088d8214315d,532]
set_option maxHeartbeats 0 in
theorem stop_l_9_31 : LevelN true stop_T 9 stop_d_9_31 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 202 [0x235323bbdff0f343,0xbbd3010101bbd363,0x101701063920f093,0x9c20f07b20fa20f,0x1f0986920f02058,0x17019d20f0951900,0x9090109063101f03,0x5429629100932098,0xcbd6190404243624,0x7897067636265086,0x642201f70cbd0cbd,0xdbd628e20f5e20f2,0x2dbd6dbd4301f262,0x401f346101ebd349,0x35501f326ebd3ebd,0x717170a129363835,0x454020f294293291,0x3174714245484642,387387799]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_32 : List (List Nat) := decS stop_W 10 [0xa0b1d721435088d7,0x198d4354a0821434,0x54a082198d435072,0x354a052d82e7e143,0xa0821435052d7214,0x354a0da82d914354,0x6214354a08214]
set_option maxHeartbeats 0 in
theorem stop_l_9_32 : LevelN true stop_T 9 stop_d_9_32 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 198 [0x151212151fbd0a19,0x718970a296181816,0x319531fbd1fbd313,0x9505370921930107,0x84601f2570931901,0x28f20f5f925f20f2,0x9630901010191028,0x9019101983970900,0x701f646100936093,0x6101596562656259,0x30f59659010dae,0x907130f10901036,0x1f0923030f08052,0x2901f02170951908,0x8093909010919053,0x230f101701090096,0x502509430f07330f,0x9530f095192bd009,1]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_33 : List (List Nat) := decS stop_W 12 [0xa0c987a214354a08,0x21435f7e07214354,0xe4350721435008e7,0x72128e435072118,0x435048e72138e435,0x77d757d214350721,0x72143504b7214350,8928953981]
set_option maxHeartbeats 0 in
theorem stop_l_9_33 : LevelN true stop_T 9 stop_d_9_33 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 217 [0x9009609010109010,0x3909010902a39070,0x6425434d92910091,0x230cd3190404384,0x3970797797363835,0x2a01f700cd00cd30,0x9382630f5630f384,0x93593b01f6431015,0x8454857326265025,0x398738281cd58243,0x2cd581cd51cd70b7,0xcd52cd4c01f9ce28,0xd58f1dd01f343282,0xf8f1d5f1dfee38f1,0x2d19f01f9919e01,0x11f23011f4999299,0x29902d81e99ced31,0xfe00f2bceace4999,0x92130f499902df00,0x49830f730f2802d9,0x2434246449572429,0x4928429cce4494]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_34 : List (List Nat) := decS stop_W 13 [0x91350721435a7d07,0x5072d913506b762d,0x58e1435072d98943,0x68e07214350e1d72,0x7214350b7d721435,0xd14350611d214350,0x3506241d14350711,0x621350cc741d14]
set_option maxHeartbeats 0 in
theorem stop_l_9_34 : LevelN true stop_T 9 stop_d_9_34 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 248 [0x497195211f19419,0x5195193021951901,0xcd05d53d0930f519,0x3cda9d2730f18d83,0xcd283cd25930f258,0xa6cd525cd625a284,0x6cd56cd2830f28da,0x1d027cd15d063d25,0x250507cd20a30f13,0x311f4cd258cd27cd,0x9cd3234929cd3249,0x11f2424925a29cd3,0xed49249212d19254,0xd209e49212d91e0d,0x429495749212d112,0xb30f509542430495,0x495730202030495,0xc30f5095b30f7897,0xf010fdce24923b50,0x53b54923b53b4511,0x3b53b711f2611f49,0x811f3434954b5495,0xd35354b54b0fefde,0x911f34954b5495ac,0x549acd54b54ba11f,0xd585acd3822dc30f,0x22d80aad1b9d0822,92417413]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_35 : List (List Nat) := decS stop_W 12 [0x4d0721435f4d0da8,0x435030dda821435f,0x8e0721435030d721,0x21435088e7214357,0x5098e7a0d2143507,0xa721a8e435072143,0x350dafa72894350d,37077986379556]
set_option maxHeartbeats 0 in
theorem stop_l_9_35 : LevelN true stop_T 9 stop_d_9_35 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 251 [0x1591617615968a12,0xe296424159159186,0x14142348454254ec,0x5918615961596124,0x9161912159159161,0x31231686512518a1,0xe6161218aa1e1eed,0x8a210f110f10defc,0x10671951961918a1,0x9519651962195190,0x365a259b11f34201,0xb1e0fed091593859,0x1f20eae119e02bcd,0xa2bcd52190bcd4c1,0x6d11f4232525262a,0x94021f65f11fe11f,0x286259628121f59c,0x104232ccd3259159,0x6263232ccd3ccd30,0x96592d30f6259625,0x62dcd86e30f82625,0x2dcd2dcd25d073d2,44144283362391]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_36 : List (List Nat) := decS stop_W 11 [0x5037d7214350c8e7,0x98621c1d35072143,0x1435009762143500,0x4350966214350972,0x597621435059821,0x9662143559721435,2179925]
set_option maxHeartbeats 0 in
theorem stop_l_9_36 : LevelN true stop_T 9 stop_d_9_36 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 350 [0xb7892726282ecd5,0x221f642ecd5ecd27,0x5592fae625952559,0xcd2301025fcd5259,0x21ff30f232fcd25f,0x1c9521f421f093d3,0x432d23ad9d085b6d,0x8c9e1ec1e02fd0fd,0x32de9dd9d2c6db6d,0xf2792120f8c942d,0x2c9240f279140f04,0x19621f2828c9340f,0xf79279c919721f79,0xad231c6921f86821,0xf1ed1e793fd1fd4c,0xbe839e29e79279c9,0x9dadcad24c1c8be7,0x92230f798a20f79c,0xf0a21f8440f28c97,0x42de9d2c6d8c9b21,0x40f2792220f8c9e9,0xf2c9740f279640f5,0x1fc21f79828c9840,0x1f8e21f79279c9d2,0xb20f79c9dad24cf2,0xf28c9792330f798,0x2e9031f7045d7894,0x9d2231f131f85d6d,0xe704fd7c932d23af,0xdf9d2e6dd6d8e902,0x2320f8e942d32d0a,0x2e929229a40f277a,0x9a24292828e9b40f,0x93454331f6449454,0xd4849e424f6dd942,0xc40f28429421adc9,0xe6d8e9531f0431f8,0x8e9c942d0ad2631f,0xe40fd40f2d92420f,0xe9050f2e9f40f229,0xf6dd97fe24292828,0x24931f831f731f84,0x20fd9e91adc9d37e,0xf28e9d92430f298c,33104]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_37 : List (List Nat) := decS stop_W 12 [0x35b907621435b908,0xb90662143b907214,0x762143020d72143,0x5a72147506621475,0x6218943508621350,0x4350c97618943507,37215425333089]
set_option maxHeartbeats 0 in
theorem stop_l_9_37 : LevelN true stop_T 9 stop_d_9_37 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 326 [0x1712e5fd45d93d0,0x9d40f07540f040f1,0x9525283bd0f9585f,0x1f194190f9250f0f,0x19519010107195a3,0x2195195195195608,0xe8f9c31fb31f0195,0xf640f140f4de274,0xf9523bd8f9e40fa4,0x31f192828f9350f2,0xbe859e525f9e31fd,0x19525f9310f22de9,0x8f95d10f219f31f8,0x2df92552d58450f2,0x9740f240f5de2855,0x2d550f252df40f22,0x41f22e6fdfa8285,0xf6de284e8141f09,0x1f050fb40f840f34,0x20f441f009341f24,0xfa350f250f2fa285,0x8c920dd80dd550f2,0x1f541f32e7fdfa82,0x69efa2841f741f64,0x941f410f23deabe8,0xfc41fb41ffaa41f,0xfc92fa2530ffa8d2,0x28c920dde41f8d41,0xd35862d31dd8650f,0x2862d8362d23862,0x40f440f091010109,0x93450f0150fc40f9,0xf030250259650f0,0x82dd55da3d020275,0xdd80850f141d007d,0xdd82dd850504bd82,0x50f2f41f824cd853,0x5d0b3d528272d259,0xd872d38d17d872d6,73894352212405595,0x682685a6259659]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_38 : List (List Nat) := decS stop_W 12 [0x50f8e721435e8e07,0x507205d435062143,0xb724c43506214c43,0x943506b8213505a6,0xa8214350fa6b8218,0x5a8d0721435a8d05,0x21435040d5a82143,142863253719]
set_option maxHeartbeats 0 in
theorem stop_l_9_38 : LevelN true stop_T 9 stop_d_9_38 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 264 [0x3484605454292454,0x80605a50f509542,0x2039705740230608,0x954dd505095a50f7,0x4dd54dd510f28de4,0xae051f6465595495,0x6562595590100be1,0xd55dd026302655cd,0x29de251f151f656d,0x65cd56dd56dd610f,0x7dd3b50ff30f5dd2,0x907dd30107dd3aa0,0x9080604908090106,0xf12502091091010,0x89075dd080901075,0x20aa010910902309,0x1c50f131731731a1,0x4293424131c50f23,0x2414142454846425,0xa12311a31dd11a31,0x13191211a11a1311,0x2361861512511a19,0xe79e1211a42e8fd3,0xf1dd11a11a313bb,181]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_39 : List (List Nat) := decS stop_W 11 [0x9e35072143509e07,0x9718943505a72141,0x18943508143505ac,0xb8263d143507263d,0x4350eb721894350e,0x350821435029e721,0x21a14350721a1894]
set_option maxHeartbeats 0 in
theorem stop_l_9_39 : LevelN true stop_T 9 stop_d_9_39 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 240 [0x5193010719519319,0x6301935195319319,0x8596590108684859,0xf388dd385386826,0xf283538dd38dd8d5,0x5d0c3d8282d23e50,0x182d882d48d882d7,0x50f1591591613159,0x429434641ba060ff,0x1593243184612451,0xf159159161315914,0x1319139dd260f160,0x141651212151ba19,0xba52e9fd32121368,0x1ba1ba31361610b1,0xd50f850fd30fa30f,0x2319343199dd360f,0x1090193193671936,0x91451f351f091010,0x205038062892d05,0x7e94e85a62eafd38,0x6620f25a24551fa,172475691545]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_40 : List (List Nat) := decS stop_W 13 [0xa1350621a1893507,0x2c7218943502c821,0x7213502c62189350,0x89435072894350c9,0x7d721435021d77a2,0x143539e072143501,0xd0c98214350f1d72,0x1435a4d0721435a4,2]
set_option maxHeartbeats 0 in
theorem stop_l_9_40 : LevelN true stop_T 9 stop_d_9_40 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 275 [0x651f160ff50f593,0x28592d593593751f,0xf6865a72ebfd3836,0x1f65a323951f2851,0x90101232385a32a5,0x1091010109380620,0x3dd068cd0692d059,0xcd65a392d0901013,0x3260f060f593dd38,0x6aa6add536359359,0xaaadd5add1fe1ee3,0x1599dd3259349236,0x232360f32bdd3259,0x460f2323bdd1bdd,0x250cdd190505019,0xd82e0cfd40230495,0x9c7eb7e0b4ea4ecd,0x502429090cdd0204,0x2449c4e430246449,0x497b51f194190904,0xa1962a4950219010,0x925c51f242092192,0xa2d92e0dfd28a2d1,0x2828a2d1a2d289e8,0x396259639596ca39,0x9395939493963959,0x425429246d4e4395,0x39439423484da6]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9_41 : List (List Nat) := decS stop_W 9 [0x50fb7214350fbc98,0x72143549e072143,0x350fac972102d435,0x31d72143559e0724,0x2143569e07214350,144700617991]
set_option maxHeartbeats 0 in
theorem stop_l_9_41 : LevelN true stop_T 9 stop_d_9_41 := levelStep_fast (nl := 733) (nx := stop_x_8) (decH stop_P_9 209 [0x9596395963924392,0x5939625939493963,0x1939619392395939,0x83943965392539ca,0xaa2e6efd43923396,0x96e7ed7e2f4ee4ec,0xf39ca39ca3923963,0x106719619e50f950,0xfd01961962562190,0x9e84d51f2dddb2ef,0x28ddd262190ddd29,0xedd560f32460f328,0x42934942edd2edd3,0x3894294243494245,0x8569b2d198931969,0xe3269269349589,0x49f7e8905eb2dc2e,0xf49b2d89b2d3693,0x719319560f4989e3,0x3491934932319349,0x15e2fddd2e10e019,0x9720f2fdd284e51f,0x82828fdd1521]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_d_9 : List (List Nat) := (((((((((((((((((((((((((((((((((((((((((stop_d_9_0 ++ stop_d_9_1) ++ stop_d_9_2) ++ stop_d_9_3) ++ stop_d_9_4) ++ stop_d_9_5) ++ stop_d_9_6) ++ stop_d_9_7) ++ stop_d_9_8) ++ stop_d_9_9) ++ stop_d_9_10) ++ stop_d_9_11) ++ stop_d_9_12) ++ stop_d_9_13) ++ stop_d_9_14) ++ stop_d_9_15) ++ stop_d_9_16) ++ stop_d_9_17) ++ stop_d_9_18) ++ stop_d_9_19) ++ stop_d_9_20) ++ stop_d_9_21) ++ stop_d_9_22) ++ stop_d_9_23) ++ stop_d_9_24) ++ stop_d_9_25) ++ stop_d_9_26) ++ stop_d_9_27) ++ stop_d_9_28) ++ stop_d_9_29) ++ stop_d_9_30) ++ stop_d_9_31) ++ stop_d_9_32) ++ stop_d_9_33) ++ stop_d_9_34) ++ stop_d_9_35) ++ stop_d_9_36) ++ stop_d_9_37) ++ stop_d_9_38) ++ stop_d_9_39) ++ stop_d_9_40) ++ stop_d_9_41)
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_9_0 stop_l_9_1) stop_l_9_2) stop_l_9_3) stop_l_9_4) stop_l_9_5) stop_l_9_6) stop_l_9_7) stop_l_9_8) stop_l_9_9) stop_l_9_10) stop_l_9_11) stop_l_9_12) stop_l_9_13) stop_l_9_14) stop_l_9_15) stop_l_9_16) stop_l_9_17) stop_l_9_18) stop_l_9_19) stop_l_9_20) stop_l_9_21) stop_l_9_22) stop_l_9_23) stop_l_9_24) stop_l_9_25) stop_l_9_26) stop_l_9_27) stop_l_9_28) stop_l_9_29) stop_l_9_30) stop_l_9_31) stop_l_9_32) stop_l_9_33) stop_l_9_34) stop_l_9_35) stop_l_9_36) stop_l_9_37) stop_l_9_38) stop_l_9_39) stop_l_9_40) stop_l_9_41)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 439 = stop_d_9.length := by decide +kernel
def stop_P_10 : List (List Nat) := [[185,48,389,372,186,392,276,0,3,5,9,12,13,20,22,25],[326,10,14,168,24,430,2,6,498,7,553,51,11,624,625,633],[651,652,68,52,15,16,17,121,18,755,19,124,819,23,852,27],[432,433,435,437,4,454,455,459,462,505,507,509,516,518,520,8],[554,557,608,611,727,728,729,738,741,123,21,794,796,97,43,26],[439,440,441,442,443,444,445,446,447,448,449,450,451,465,466,467],[468,469,470,471,472,473,474,475,476,477,478,482,483,484,485,486],[487,488,489,490,491,492,493,494,495,496,497,499,500,502,503,510],[522,523,524,525,526,527,528,529,530,531,539,540,541,542,543,544],[545,546,547,548,560,561,562,563,564,565,566,567,568,569,570,571],[572,573,574,575,576,577,578,64,579,581,582,584,585,592,593,594],[595,596,597,598,599,600,601,602,603,614,615,616,617,618,619,620],[621,622,623,634,635,636,637,638,639,640,641,642,643,644,645,646],[647,648,649,650,653,654,655,656,658,659,661,662,672,673,674,675],[676,677,678,679,680,681,682,683,684,700,701,702,703,704,705,706],[707,708,709,710,711,721,722,723,724,725,726,730,731,744,745,761],[762,763,764,765,777,778,779,788,798,799,803,820,821,822,829,830],[831,838,839,853,864,431,434,436,438,452,453,456,457,458,460,461],[463,464,479,480,481,501,504,506,508,511,512,513,514,515,517,519],[521,532,533,534,535,536,537,538,549,550,551,552,555,556,558,559],[580,583,586,587,588,589,590,591,604,605,606,607,609,610,612,613],[626,627,628,629,630,631,632,657,660,663,664,665,666,667,668,669],[670,671,685,686,687,688,689,690,691,692,693,694,695,696,697,698],[699,712,713,714,715,716,717,718,719,720,732,733,734,735,736,737],[739,740,742,743,746,747,748,749,750,751,752,753,754,756,757,758],[759,760,766,767,768,769,770,771,772,773,774,775,776,780,781,782],[783,784,785,786,787,789,790,791,792,793,795,797,800,801,802,804],[805,806,807,808,809,810,811,812,813,814,815,816,817,818,823,824],[825,826,827,828,832,833,834,835,836,837,840,841,842,843,844,845],[846,847,848,849,850,851,854,855,856,857,858,859,860,861,862,863],[865,866,867,868]]
def stop_d_10_0 : List (List Nat) := decS stop_W 14 [0x1435087214350297,0xc435072143503972,0x6a72143509a7218,0x721435069721435,0x214350f9729b1435,0x43501972143503a7,0x509978a214350721,585167996920131]
set_option maxHeartbeats 0 in
theorem stop_l_10_0 : LevelN true stop_T 10 stop_d_10_0 := levelStep_fast (nl := 439) (nx := stop_x_9) (decH stop_P_10 703 [0x907b79ccd80d9c97,0x9b79dcd8179188b7,0x9c97fcd8ab79ecd8,0xda0d90d80d70d80d,0xdd0dc0d0d97d9b0,0x31d21d11d01df0de,0xcb61dd0dd0bbc97,0x84dd3dd1612dddb6,0x8dd7ddfb6dd5ddeb,0xd61d51d41d6067c9,0x1d0bb91d7bb81d71,0xf1de1dd1dc1db1da,0xdd010e900912d02d,0x32d22d0e9bddadd9,0xd82d72d62d52d42d,0xe90e9c2db2da2d92,0x13d03df2de2dd2d0,0x65623d0f9222d068,0xcb20cdd800a6233d,0x920a0253d0543d0,0xdd0c2151ddd525f9,0x7b20563d2cfdd1ce,0xd3ed2ed1ed070ed0,0x12153c20af92094e,0xd7ed5c6ed24c5ed5,0x73d0f9200941d070,0x9b3d2a3d93d583d,0xd250902d3d05c3d0,0x6c00a0504df3de3,0xedbedaed9ed08ed1,0x614d73d06eeddedc,0xc64d54d44d34d24d,0x4d94d84d74d06c06,0x419fed40408b41a,0x1a402fd3c41fd0fd,0x5fd8c4fd3fd7c489,0x3d32d1951d80d6fd,0x4d1a4b4d114d83d2,0x405d19f4de4dd4dc,0x45d141935d25d15d,0x95d85d75d65d55d4,0x6542d681b5d4a5d1,0x5dd5d6c5d189b4d1,0xd806d07fd185f5de,0xd526d8fd105e5d16,0xd12a119afd9fd136,0xefddfd10cfd13abf,0x4d552d3a61d2a90d,0x6d76d66d56d46d12,0xd2aa6d12a596d3a8,0x1e6d5d6dc6d13ab6,0x689ffd4060db4f6d,0xa4020e0c610e00e0,0xeac40e30e9c8191,0xd11a493d62d660e5,0xd427d8917d607d46,0x67d4148957d47d37,0x5a4a14197d87d77d,0x33970e30309b329,0x7c30a0e4c390e80e,0x96a3d0ec0e131b0e,0x82d72d3971d3a0d9,0xdc4d44d34da3d33d,0x7db7da7d07d56dc5,0x7d3d7d396a35a4ac,0xd28d18d3908df7de,0xd78d68d58d348d38,0xd6292d68a8d98d88,0xa2c7db7da7d66dd4,0xd82b8d9a8a998a67,0xb20e0e82e8dd8dc8,0x1c2009d2f8d9a08f,0x1e01e29d19df0e20,0x4a7a292121eac211,0x941e31eaaab2395a,0x61e8c205c51e2022,0xd9a7a281e71e121,0xd54d2a2d2981daab,0xa5a4a17d76dd5de4,0x269d2959d49d39d7,0x29aa299d89d79daa,0xe9dd9dc9db9d2a9d,0xe3060eb39a8a6f9d,0xec1eb1ea1e069991,0x602e0f1ee1e2c6d1,0x2e1632e122e12e9c,0x8396a372e62e52e4,0xf4d64db3dc2db2d6,0xd49d39d8a66a386d,0xad2ad1ad30ad9959,0x37ad6ad5ad4ad993,0xbadaad9ad8ad]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_1 : List (List Nat) := decS stop_W 13 [0x4350bc7214357907,0x82d7214355b0721,0xd7214354a0721435,0x492d3507214350b1,0x50cc72d914350721,0x507214350da72143,0x762143507214c1d3,558059627]
set_option maxHeartbeats 0 in
theorem stop_l_10_1 : LevelN true stop_T 10 stop_d_10_1 := levelStep_fast (nl := 439) (nx := stop_x_9) (decH stop_P_10 503 [0x5d0ba91d92e82e0,0xdb8dd7d27d96df5d,0xb2e0a2e10ba0ad69,0xa03ef2ee2ed2ec2e,0xadeaddad0bacad0b,0xbc0cacb7b1bd0bdf,0x37d515d0cadccc01,0x2bd0ca0ca1ad2e7d,0x3e23e13e8b4523bd,0xc3d43d0da7db43e3,0x12ad79dc8df7d414,0xec40bc463e53e0da,0xdaa3e93efc83e73e,0x45bd4bd0410da717,0xd3e1ea7c3eb3e141,0xd1050ea7f3ee3e10,0x710ea3ad89dd8d08,0x4e04e9b3150505ea,0x53d0fa7eb34e24e1,0x347da6d06d25dd3d,0xe44e0fa70b99de8d,0xe13164eec30cc354,0xfa0bcad7fa084e74,0xbd9bd38bd7bd6bd0,0xba4e3fb294e3ab2a,0x3fc20dcb4e201b70,0x35d0201b7c4e3121,0xb71b32357db6d16d,0xe000d032320201b0,0x9df8d18d454e4ed4,0xe049000d000d4ada,0xd0c0d54540105ef4,0xe15e45d102010da1,0x101010d5ad228d25,0x491010d026bd035e,0xe45edbd1cbdbbd21,0x85e102b075e65e55,0x8d102b0b5ea5e95e,0x2b02b6adb9d09d3,0xcd5ec5e3c41ebd01,0x4906e40bcf5ee5e0,0xd26e30d16e20d201,0x555d402049b1d0d0,0x40497ad248d4c6d,0xd42101049027bd04,0xe36e040d00cd52fb,0x2367dd6d26d65d46,0x5956e01040d040d3,0xa9c1d0e0d3231cd0,0x77d575d0e3d2d2d0,0x66e8adc9d268d58d,0xa6e5c1c96e86e76e,0xddad0a9d6ec6eb6e,0xee6e028bd054bd2b,0x727e0dc217e07ef6,0xebdbbd547e37ea9,0x3cd2cd3b593b21cd,95434453964639442,0x7e087e104b77e67e,0x85df3d04b0a9a7e9,0x9ad278d87de6d36d,0x26cd5cdcbd04b04b,1997]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10_2 : List (List Nat) := decS stop_W 5 [0x89435072143505a7,0x50c977a214350721,585168081854787]
set_option maxHeartbeats 0 in
theorem stop_l_10_2 : LevelN true stop_T 10 stop_d_10_2 := levelStep_fast (nl := 439) (nx := stop_x_9) (decH stop_P_10 247 [0x7ed7e2cc7eb7e4c3,0x2a93b259f7e30cce,0xdf0d008e5121520d,0xd397d595d02059d1,0x355bd0593d9d288,0xcd35cd03b2055903,0x2db9e1d01d39cd28,0x18e7c474d04d63de,0x9d3419c48e38e28e,0xec3bd3eadb9e9d1,0x8e68e03b934058e3,0xc8eb8ea8e98e88e7,0x2cd3fbd4dbd120d4,0xd1695b48cd6cd3cd,0xf1d50d11d135b4ac,0x8da5d184d2f2d60d,0xd60de8ed8e1aad29,0xe150d29bd150d2fa,0xacd09e102560d0f8,0x9eac29e19e8c4169,0x26959e4020fc49e3,0xd1b95b4030d69e20,0x494d203d6902d421,0x9bad2a8d4f6d1b5d,0x1246942abd420bd6,0x9ebcd15b49cd4cd2,0xa9e16b99e1089e7,0x513d6b12d331db91,0x1bd6bf9d29d31a4d,0x7cd530cd16b31353,48337]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
def stop_d_10 : List (List Nat) := ((stop_d_10_0 ++ stop_d_10_1) ++ stop_d_10_2)
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := (LevelN_append (LevelN_append stop_l_10_0 stop_l_10_1) stop_l_10_2)
def stop_x_10 := toC16 stop_d_10
theorem stop_n_10 : 32 = stop_d_10.length := by decide +kernel
def stop_P_11 : List (List Nat) := [[0,1,430,431,432,433,434,435,436,437,438,439,440,441,442,443],[444,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459],[460,461]]
def stop_d_11 : List (List Nat) := decS stop_W 1 [34878726]
set_option maxHeartbeats 0 in
theorem stop_l_11 : LevelN true stop_T 11 stop_d_11 := levelStep_fast (nl := 32) (nx := stop_x_10) (decH stop_P_11 36 [0x9291909876541302,0xa999890796959493,0xa1a0af9e9d91c9b9,0x8a7a6a5a4a3a2]) stop_cfg stop_l_10 stop_n_10 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 13093535411576280575
def wit : Circuit := ⟨[⟨.and, [0,2]⟩, ⟨.and, [1,2]⟩, ⟨.or, [0,7]⟩, ⟨.and, [1,3]⟩, ⟨.or, [3,5]⟩, ⟨.and, [8,10]⟩, ⟨.and, [4,5]⟩, ⟨.or, [9,12]⟩, ⟨.and, [6,13]⟩, ⟨.not, [11]⟩, ⟨.or, [14,15]⟩, ⟨.not, [4]⟩, ⟨.or, [17,10]⟩, ⟨.and, [18,16]⟩], 19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 16) (p2 := 24) (p3 := 25) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128116__k14

theorem PEqualNP.Outside.V_meta_128116__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13093535411576280575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13093535411576280575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128116__k14.upper, PEqualNP.Outside.V_meta_128116__k14.lower⟩
