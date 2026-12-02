import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_127264__k13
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
def w0 : Nat := 14757395258967641292
def w1 : Nat := 17361641481138401520
def w2 : Nat := 12297829382473034410
def w3 : Nat := 18374966859414961920
def w4 : Nat := 18446744069414584320
def w5 : Nat := 18446462603027742720
def w6 : Nat := 18374966855136706560
def w7 : Nat := 6124988951712235520
def w8 : Nat := 18446742978492825600
def w9 : Nat := 3472328296227680304
def w10 : Nat := 2459565876494606882
def w11 : Nat := 14757395255531667456
def w12 : Nat := 9838263505978427528
def w13 : Nat := 11574427654092267680
def w14 : Nat := 18229723555195321596
def w15 : Nat := 11596945997173944560
def w16 : Nat := 3472328299461538032
def w17 : Nat := 6148914689804861440
def w18 : Nat := 13889313184910721216
def w19 : Nat := 723401728380766730
def w20 : Nat := 868082074056920076
def w21 : Nat := 14757395255733783564
def w22 : Nat := 67555025218437360
def w23 : Nat := 4042322160
def w24 : Nat := 18432388629994982604
def w25 : Nat := 9857404097597852876
def w26 : Nat := 18446687779573137408
def w27 : Nat := 17294086455919964160
def w28 : Nat := 6845575888801652480
def w29 : Nat := 3674993371027341312
def w30 : Nat := 17721934948886180080
def w31 : Nat := 18442521884633399280
def w32 : Nat := 1080880403494997760
def w33 : Nat := 3689348595698565120
def w34 : Nat := 5787213827046133840
def w35 : Nat := 12176793297032641788
def w36 : Nat := 15924971278159633664
def w37 : Nat := 18420003542893920160
def w38 : Nat := 17361376567555522560
def w39 : Nat := 18446687779573140492
def w40 : Nat := 14974414888423587840
def w41 : Nat := 18446475848706886668
def w42 : Nat := 18446515585744318512
def w43 : Nat := 14757394382794260480
def w44 : Nat := 8102099357864587376
def w45 : Nat := 6124988955754557680
def w46 : Nat := 15982393049310088396
def w47 : Nat := 12249977906276641280
def w48 : Nat := 18085043209519168250
def w49 : Nat := 11596945995831746800
def w50 : Nat := 12321754026780590080
def w51 : Nat := 18446556061516103680
def w52 : Nat := 15046755950319947984
def w53 : Nat := 47851476196393130
def w54 : Nat := 3435973836
def w55 : Nat := 18442521884381737200
def w56 : Nat := 14699973487531969536
def w57 : Nat := 4340410370284600380
def w58 : Nat := 17361641477096079360
def w59 : Nat := 18384537154654240546
def w60 : Nat := 17940362863843014904
def w61 : Nat := 18229723554993205488
def w62 : Nat := 57421774858276044
def w63 : Nat := 3689348813882916864
def w64 : Nat := 17076784458402430204
def w65 : Nat := 3038287259199220266
def w66 : Nat := 9982943851654580874
def w67 : Nat := 3688504376876347440
def w68 : Nat := 18422818335611355050
def w69 : Nat := 6124988953138320640
def w70 : Nat := 18446727516610560000
def w71 : Nat := 57421771435671756
def w72 : Nat := 15987178196928613580
def w73 : Nat := 768438411859724970
def w74 : Nat := 3544386989777236016
def w75 : Nat := 1085102528146636800
def w76 : Nat := 3472329120861450480
def w77 : Nat := 12252792698994076170
def w78 : Nat := 14699973484109365248
def w79 : Nat := 2461817710668554794
def w80 : Nat := 17316604797659443280
def w81 : Nat := 11577242446809702570
def w82 : Nat := 2497847057451721386
def w83 : Nat := 3674993371882992384
def w84 : Nat := 17578660955975516160
def w85 : Nat := 14177547959108944064
def w86 : Nat := 17361641477904543792
def w87 : Nat := 10127624197330734220
def w88 : Nat := 17506321826814554866
def w89 : Nat := 11719107999768421026
def w90 : Nat := 8444378151147024432
def w91 : Nat := 18446744073709486080
def w92 : Nat := 6124988955148209356
def w93 : Nat := 17361640450346188800
def w94 : Nat := 9838263507123752140
def w95 : Nat := 3689348817318890700
def w96 : Nat := 18014673391583296000
def w97 : Nat := 18442520853841248000
def w98 : Nat := 4919131752989213764
def w99 : Nat := 18158790778715962368
def w100 : Nat := 15983518966682279376
def w101 : Nat := 14754017507706719424
def w102 : Nat := 17216961135462248174
def w103 : Nat := 3689349690056245248
def w104 : Nat := 12176793245493031152
def w105 : Nat := 12321755117702348800
def w106 : Nat := 18229723503655710960
def w107 : Nat := 8574984533252780800
def w108 : Nat := 6144129543331660868
def w109 : Nat := 868082077290777804
def w110 : Nat := 18446687779573189836
def w111 : Nat := 1081144286285725440
def w112 : Nat := 17364456273855836410
def w113 : Nat := 6510615555426900570
def w114 : Nat := 15914838024376868060
def w115 : Nat := 9847833801217706154
def w116 : Nat := 12295014589755599520
def w117 : Nat := 12259548201515919906
def w118 : Nat := 17721934948970067440
def w119 : Nat := 18432388630850633676
def w120 : Nat := 4899991164603646144
def w121 : Nat := 14974415764596968652
def w122 : Nat := 18446727516610572336
def w123 : Nat := 5479838461228485644
def w124 : Nat := 18446518678120759296
def w125 : Nat := 67555029245030640
def w126 : Nat := 8606510212828919664
def w127 : Nat := 18226345803934399728
def w128 : Nat := 17365019232399323388
def w129 : Nat := 5832250510525092080
def w130 : Nat := 9857404094363995148
def w131 : Nat := 18446518884279201840
def w132 : Nat := 1085099281151361024
def w133 : Nat := 14770906264816647420
def w134 : Nat := 18446727516610621680
def w135 : Nat := 281470681743360
def w136 : Nat := 11574427655439708400
def w137 : Nat := 18446744072850558156
def w138 : Nat := 17510262536618963712
def w139 : Nat := 1148435428713435120
def w140 : Nat := 70369817935872250
def w141 : Nat := 9946914504871414282
def w142 : Nat := 17577817561837401072
def w143 : Nat := 69806859392385272
def w144 : Nat := 18298404497500732912
def w145 : Nat := 12153149036796881064
def w146 : Nat := 70932776479359228
def w147 : Nat := 13902824189954408688
def w148 : Nat := 8574984534393648896
def w149 : Nat := 18082228416801733360
def w150 : Nat := 3526372316402430192
def w151 : Nat := 17307597460963651632
def w152 : Nat := 9259542123273814144
def w153 : Nat := 17072280789786094828
def w154 : Nat := 2314885530818453536
def w155 : Nat := 5497853135693827148
def w156 : Nat := 14902356194874032128
def w157 : Nat := 3689348598932373504
def w158 : Nat := 3688504380110205168
def w159 : Nat := 3674993375069663472
def w160 : Nat := 13889313236450331852
def w161 : Nat := 14758239693346701312
def w162 : Nat := 18446528831423462460
def w163 : Nat := 12316969974092459758
def w164 : Nat := 6148914326164275200
def w165 : Nat := 12249977903424471040
def w166 : Nat := 18275886155761253792
def w167 : Nat := 17447774138291909154
def w168 : Nat := 9869789184413698296
def w169 : Nat := 10342674360942759816
def w170 : Nat := 17870556004450629632
def w171 : Nat := 11576679488266215592
def w172 : Nat := 2373433219341099248
def w173 : Nat := 17303093792615755808
def w174 : Nat := 15961000624942800256
def w175 : Nat := 790956753599204090
def w176 : Nat := 14736002834315136128
def w177 : Nat := 3684000708578784032
def w178 : Nat := 12317532931495078640
def w179 : Nat := 18413248040372076424
def w180 : Nat := 16204198715729174752
def w181 : Nat := 12731870419501494448
def w182 : Nat := 3688504376926679856
def w183 : Nat := 14468034567615334600
def w184 : Nat := 3617008641903833650
def w185 : Nat := 17339123139398922400
def w186 : Nat := 12966904568803950592
def w187 : Nat := 4899992037543169228
def w188 : Nat := 14106333700140564480
def w189 : Nat := 17361588498421776384
def w190 : Nat := 264913582878960
def w191 : Nat := 6845575887459454720
def w192 : Nat := 225176545447116
def w193 : Nat := 17578661995559780352
def w194 : Nat := 14974415773995368448
def w195 : Nat := 13889313185719185648
def w196 : Nat := 18374966858559310848
def w197 : Nat := 1085102592318504960
def w198 : Nat := 16927600444109941482
def w199 : Nat := 18062524867779689130
def w200 : Nat := 922126094231669964
def w201 : Nat := 14738254668489084040
def w202 : Nat := 732409065076558378
def w203 : Nat := 17866052336102733808
def w204 : Nat := 6846138847345139458
def w205 : Nat := 11600323747092668668
def w206 : Nat := 12288259087233755784
def w207 : Nat := 17348130476094714048
def w208 : Nat := 1084258154755919628
def w209 : Nat := 17908837185407744136
def w210 : Nat := 1012762419733073422
def w211 : Nat := 2518113565017252594
def w212 : Nat := 3396328892856938274
def w213 : Nat := 1081443362038484738
def w214 : Nat := 17651002172490708212
def w215 : Nat := 11529390970613309440
def w216 : Nat := 45036683478958240
def w217 : Nat := 6868094230541131600
def w218 : Nat := 17221746064323709964
def w219 : Nat := 12176793292990319628
def w220 : Nat := 14974414889232101616
def w221 : Nat := 12321717519558577164
def w222 : Nat := 14757395258967588864
def w223 : Nat := 17076784406862819568
def w224 : Nat := 12321602500334399536
def w225 : Nat := 14973571336382450700
def w226 : Nat := 14974414885189779456
def w227 : Nat := 15982393046076230668
def w228 : Nat := 8589339757068353536
def w229 : Nat := 18446546217451064332
def w230 : Nat := 3472328093303107824
def w231 : Nat := 15402545749451391168
def w232 : Nat := 4543075445084261388
def w233 : Nat := 17564306555938062528
def w234 : Nat := 4557430618215874560
def w235 : Nat := 6704836251570932748
def w236 : Nat := 18388477864219570416
def w237 : Nat := 3529750071085956348
def w238 : Nat := 3674993374463315148
def w239 : Nat := 17216961134384295598
def w240 : Nat := 6849798012111093760
def w241 : Nat := 14757395474574999552
def w242 : Nat := 3544668469048913968
def w243 : Nat := 17072280790055582972
def w244 : Nat := 5497853134615874572
def w245 : Nat := 18446674533893996544
def w246 : Nat := 18446740762289700864
def w247 : Nat := 18446686903399809024
def w248 : Nat := 14973571339616308428
def w249 : Nat := 18446479095702159360
def w250 : Nat := 17723342345244569840
def w251 : Nat := 13889313181676863488
def w252 : Nat := 6076574518398440532
def w253 : Nat := 18229723550950883328
def w254 : Nat := 14757395258765525184
def w255 : Nat := 18374966855992357632
def w256 : Nat := 18374966855388368640
def w257 : Nat := 1080880403243335680
def w258 : Nat := 18446744073456906480
def w259 : Nat := 14757432788391882478
def w260 : Nat := 17361652519204354810
def w261 : Nat := 15987159432502824140
def w262 : Nat := 17723336826295808240
def w263 : Nat := 12297641735351828480
def w264 : Nat := 18446650250148948650
def w265 : Nat := 187647121205930
def w266 : Nat := 6148820867675914240
def w267 : Nat := 18084767257870336000
def w268 : Nat := 18378344610675883788
def w269 : Nat := 17578393774649966592
def w270 : Nat := 12316969972951591662
def w271 : Nat := 18442240478376099840
def w272 : Nat := 17365598692207165440
def w273 : Nat := 18084954904991541930
def w274 : Nat := 723578337436019370
def w275 : Nat := 18229670572478745804
def w276 : Nat := 868294004923223244
def w277 : Nat := 8318275438563586928
def w278 : Nat := 8246216744997253744
def w279 : Nat := 15911460273115946192
def w280 : Nat := 9161024378163592994
def w281 : Nat := 15623225498850613456
def w282 : Nat := 7812738666512280684
def w283 : Nat := 9160461419620106016
def w284 : Nat := 16105118012075466624
def w285 : Nat := 6890612572280610720
def w286 : Nat := 18203827462194920608
def w287 : Nat := 6485282420969986560
def w288 : Nat := 25333134456914010
def w289 : Nat := 9854026345196062912
def w290 : Nat := 2463506586299015728
def w291 : Nat := 2893606913523066920
def w292 : Nat := 9404222468949967490
def w293 : Nat := 17330115802703130752
def w294 : Nat := 1083132237668945672
def w295 : Nat := 9291067801709084912
def w296 : Nat := 1075813776603614958
def w297 : Nat := 17213020425657839328
def w298 : Nat := 17153909778591706638
def w299 : Nat := 16208139425533583598
def w300 : Nat := 17601461820663854148
def w301 : Nat := 13524516048731159472
def w302 : Nat := 4968672104816067828
def w303 : Nat := 5711777382218878788
def w304 : Nat := 18410996206198128512
def w305 : Nat := 9151454082924314368
def w306 : Nat := 18383974196110753568
def w307 : Nat := 16069088665292300032
def w308 : Nat := 6655295901103053916
def w309 : Nat := 12442509728149187756
def w310 : Nat := 17050888365133589664
def w311 : Nat := 2350914877601620128
def w312 : Nat := 11565420317396476032
def w313 : Nat := 6866968313454157644
def w314 : Nat := 11595820078744772844
def w315 : Nat := 11538398307309101088
def w316 : Nat := 12943542831852598176
def w317 : Nat := 9268549459969605792
def w318 : Nat := 12655308057587265440
def w319 : Nat := 4195730024608447034
def w320 : Nat := 14612714913291487946
def w321 : Nat := 3673304496252531450
def w322 : Nat := 18070969245931993800
def w323 : Nat := 18028747355170470450
def w324 : Nat := 14482108531202509050
def w325 : Nat := 18017488184300730890
def w326 : Nat := 14846905667382070794
def w327 : Nat := 17709549861013353924
def w328 : Nat := 778571665642490574
def w329 : Nat := 4254277713131092746
def w330 : Nat := 15875430926332779600
def w331 : Nat := 12649678472152395660
def w332 : Nat := 5826620925090222300
def w333 : Nat := 8309268101867795280
def w334 : Nat := 16915778314696714944
def w335 : Nat := 6123863036051346684
def w336 : Nat := 12541590431802895884
def w337 : Nat := 13416428008381659696
def w338 : Nat := 4551519824092217130
def w339 : Nat := 18206079296368868520
def w340 : Nat := 17555862178641408930
def w341 : Nat := 14954993707731570570
def w342 : Nat := 17341937932116357290
def w343 : Nat := 13901135314323947754
def w344 : Nat := 18182435037542415444
def w345 : Nat := 913681716079365294
def w346 : Nat := 3511172435728281786
def w347 : Nat := 14177547959176053952
def w348 : Nat := 3544386989794013488
def w349 : Nat := 9277556796665397440
def w350 : Nat := 17076784458133990652
def w351 : Nat := 2319389199166349360
def w352 : Nat := 5479838462302243852
def w353 : Nat := 15402545749803718080
def w354 : Nat := 12176793295623334140
def w355 : Nat := 6704836252929907980
def w356 : Nat := 8444378152304670000
def w357 : Nat := 4553208699722678064
def w358 : Nat := 14970193588405718976
def w359 : Nat := 935637099275357436
def w360 : Nat := 18162168529976884236
def w361 : Nat := 18420566501437407138
def w362 : Nat := 6701458501668986112
def w363 : Nat := 15010726603536781392
def w364 : Nat := 12150897202622933152
def w365 : Nat := 5796221163741925488
def w366 : Nat := 11574990612635754658
def w367 : Nat := 5823243173829300432
def w368 : Nat := 759431075163933322
def w369 : Nat := 8093092021168795728
def w370 : Nat := 11718545041224934048
def w371 : Nat := 3029279922503428618
def w372 : Nat := 9836011671804479616
def w373 : Nat := 2459002917951119904
def w374 : Nat := 9838826464521914506
def w375 : Nat := 14902075604643794638
def w376 : Nat := 14178673876263027908
def w377 : Nat := 18377781652132396810
def w378 : Nat := 17654379923751630080
def w379 : Nat := 3684563667122271010
def w380 : Nat := 1083695196212432650
def w381 : Nat := 15982393049595305420
def w382 : Nat := 9857404096456984780
def w383 : Nat := 18446648403312970764
def w384 : Nat := 12176793241248595968
def w385 : Nat := 13474693329731924016
def w386 : Nat := 12321744062456475696
def w387 : Nat := 3544387814411006192
def w388 : Nat := 18446567108171992076
def w389 : Nat := 8444378975780794608
def w390 : Nat := 12297828652328550400
def w391 : Nat := 18422818334185269930
def w392 : Nat := 14757382013288448000
def w393 : Nat := 3689345503322112000
def w394 : Nat := 15982393050118552828
def w395 : Nat := 1224997791150911536
def w396 : Nat := 15982392173136707584
def w397 : Nat := 8588495538246135856
def w398 : Nat := 18446516685255946288
def w399 : Nat := 6848953638670044172
def w400 : Nat := 17220901845501541628
def w401 : Nat := 17221746064323759308
def w402 : Nat := 18446687985731567616
def w403 : Nat := 14902075601174134784
def w404 : Nat := 6872295445944536076
def w405 : Nat := 11574511544740936956
def w406 : Nat := 6269106338861679360
def w407 : Nat := 14106118461138862080
def w408 : Nat := 18172301780337045552
def w409 : Nat := 14974187289516638208
def w410 : Nat := 14699973488151687408
def w411 : Nat := 18446639555680399600
def w412 : Nat := 12307399678282747084
def w413 : Nat := 12317532932669501680
def w414 : Nat := 3732415145885617356
def w415 : Nat := 14770906260572209152
def w416 : Nat := 14178673876195655872
def w417 : Nat := 12153149038211693820
def w418 : Nat := 18446515585744306176
def w419 : Nat := 6124988952853103616
def w420 : Nat := 6124988951997452544
def w421 : Nat := 6124988951796122880
def w422 : Nat := 18226345803733070064
def w423 : Nat := 3526372319623704816
def w424 : Nat := 18216212549346315468
def w425 : Nat := 922126097452944588
def w426 : Nat := 18446726485818408960
def w427 : Nat := 6147507294793912400
def w428 : Nat := 14754017507505389760
def w429 : Nat := 12320347725554711290
def w430 : Nat := 14703351235571616780
def w431 : Nat := 13892690936372972748
def w432 : Nat := 4557430887737720832
def w433 : Nat := 3472328295419215872
def w434 : Nat := 6148914690950186052
def w435 : Nat := 17361641480329937088
def w436 : Nat := 12297829383618359022
def w437 : Nat := 17578661999602102512
def w438 : Nat := 18229723554386857164
def w439 : Nat := 6148914691152302160
def w440 : Nat := 3689348814691381296
def w441 : Nat := 18374966859163299840
def w442 : Nat := 12297829383820475130
def w443 : Nat := 14757395259776105724
def w444 : Nat := 14974415777431342284
def w445 : Nat := 13889313185112837324
def w446 : Nat := 17294086451893370880

def s0_T : Nat := 10272304543006887566
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,128]
def s0_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 7 3 3 8 73 511 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 1 = s0_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 4 := lowSearch s0_B s0_l_3 (by decide +kernel)

def s1_T : Nat := 787579002338282222
def s1_R : List Nat := [0,1,2,3]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[5,6,11],[4,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [32,64,2048]
def s1_QM : List Nat := [16,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 12177356254166821118
def s2_R : List Nat := [0,1,2,3]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s2_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2,4,11,13],[0,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4,16,2048,8192]
def s2_QM : List Nat := [1,512,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 15 5 4 16 69905 1048575 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_4 : LevelN true s2_T 4 s2_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [736]) s2_cfg (LevelN_nil true s2_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_4 := toC16 s2_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_4 : 1 = s2_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 5 := lowSearch s2_B s2_l_4 (by decide +kernel)

def s3_T : Nat := 7378697629483820646
def s3_R : List Nat := [0,1]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4]
def s3_QM : List Nat := [1,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 3 2 2 4 5 15 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_2 : List (List Nat) := [[w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 1148998387256922098
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (1229782938247303441,3,[2,3],false) := mkSlice (w := 0) s4_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(1229782938247303441,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s4_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[1,7,8],[0,3,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [2,128,256]
def s4_QM : List Nat := [1,8,4096,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 15 3 4 16 273 4095 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [2784]) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_4 : 1 = s4_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 5 := lowSearch s4_B s4_l_4 (by decide +kernel)

def s5_T : Nat := 3327647950551526958
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[2,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [4,32]
def s5_QM : List Nat := [1,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 15 2 4 16 17 255 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_x_2 := toC16 s5_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_n_2 : 1 = s5_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T : Nat := 12465028069888666876
def s6_R : List Nat := [0,1,2,3]
def s6_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (6148914691236517205,3,[1,2,3],false) := mkSlice (w := 0) s6_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(6148914691236517205,3,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s6_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[5,6,10,15],[1,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [32,64,1024,32768]
def s6_QM : List Nat := [2,256,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 1 [0]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 777445748555516618
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (14757395258967641292,3,[0,2,3],false) := mkSlice (w := 2) s7_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(14757395258967641292,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s7_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[7,9],[2,4,5,8,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [128,512]
def s7_QM : List Nat := [4,16,32,256,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 127 2 7 128 129 16383 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 1 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T : Nat := 3182967604875373612
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s8_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s8_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[2,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [4,32]
def s8_QM : List Nat := [1,2,16,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 31 2 5 32 33 1023 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [480]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_x_3 := toC16 s8_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_n_3 : 1 = s8_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 9865848474609289450
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s9_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s9_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,6,11,15],[0,2,4,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,64,2048,32768]
def s9_QM : List Nat := [1,4,16,512,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 31 4 5 32 33825 1048575 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [992]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_4 : 1 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 202102117111825102
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s10_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(1085102592571150095,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s10_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[7,9],[4,5,8,11,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [128,512]
def s10_QM : List Nat := [16,32,256,2048,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 127 2 7 128 129 16383 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 11140386617063807642
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s11_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s11_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,4,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,16,128]
def s11_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 3 3 8 73 511 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [736]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12442509728149187756
def s12_R : List Nat := [0,1,2]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,32]
def s12_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 15 2 4 16 17 255 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_2 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_2 : LevelN true s12_T 2 s12_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_2 := toC16 s12_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_2 : 1 = s12_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 3 := lowSearch s12_B s12_l_2 (by decide +kernel)

def s13_T : Nat := 9851774511022115000
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (71777214294589695,3,[0,2,1],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(71777214294589695,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s13_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[5,11],[0,1,6,9,10,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [32,2048]
def s13_QM : List Nat := [1,2,64,512,1024,4096,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 127 2 7 128 129 16383 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_3 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12153243895444602606
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1080880403494997760,4,[0,1,4],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (4222189076152335,4,[0,1,4],false) := mkSlice (w := 0) s14_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (3674993371882992384,4,[0,2,4],false) := mkSlice (w := 8) s14_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(1080880403494997760,4,[0,1,4],false),(4222189076152335,4,[0,1,4],false),(3674993371882992384,4,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
  · exact s14_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,6,9,12,21,27],[0,4,8,17,20,22,24,25,26])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,64,512,4096,2097152,134217728]
def s14_QM : List Nat := [1,16,256,131072,1048576,4194304,16777216,33554432,67108864]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 3 3 511 6 9 512 35253226045953 18014398509481983 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0,2,1,3,4,5,6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_4 : List (List Nat) := [[w2,w259,w1,w3,w5],[w2,w0,w260,w3,w5],[w2,w261,w1,w3,w5],[w2,w0,w262,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_4 : 4 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_5 : List (List Nat) := [[w263,w2,w0,w1,w3,w5],[w2,w0,w1,w3,w5,w264],[w265,w2,w0,w1,w3,w5],[w266,w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 16 [2307555086325456928]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_5 : 4 = s14_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_6 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 4) (nx := s14_x_5) (decHints s14_P 21 [16145411622816317921,11777728805]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_6 : 1 = s14_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 7 := lowSearch s14_B s14_l_6 (by decide +kernel)

def s15_T : Nat := 7668058320836127338
def s15_R : List Nat := [0,1,2]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s15_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s15_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,5,6],[2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,32,64]
def s15_QM : List Nat := [4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 7 3 3 8 73 511 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [736]) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 9763952978238146432
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (18374966859414961920,4,[2,0,1],true) := mkSlice (w := 8) s16_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(18374966859414961920,4,[2,0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s16_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[7,9,10],[1,2,3,5,6,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [128,512,1024]
def s16_QM : List Nat := [2,4,8,32,64,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 255 3 8 256 65793 16777215 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [1248]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 13599952493558414524
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s17_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[2,3,4,5,7],[1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [4,8,16,32,128]
def s17_QM : List Nat := [2,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 3 5 2 4 341 1023 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [480]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 12681204150587666428
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s18_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,9,10,13,15],[0,1,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,512,1024,8192,32768]
def s18_QM : List Nat := [1,2,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 8 4 16 286331153 4294967295 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 13604456161906310348
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s19_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s19_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[6,10,11,13,15],[4,5,9,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [64,1024,2048,8192,32768]
def s19_QM : List Nat := [16,32,512,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 15 5 4 16 69905 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [2272]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 11144890285411703466
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s20_B s11_B s11_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s20_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[5,9,12,15],[4,8,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [32,512,4096,32768]
def s20_QM : List Nat := [16,256,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 15 4 4 16 4369 65535 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [3296]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_4 : 1 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 10995706271387654296
def s21_R : List Nat := [0,1,2]
def s21_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (17361641481138401520,3,[0,1],true) := mkSlice (w := 4) s21_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(17361641481138401520,3,[0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s21_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[3,4],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [8,16]
def s21_QM : List Nat := [1,2,4,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 31 2 5 32 33 1023 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [480]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 775193914381568706
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (71777214294589695,4,[1,2,0],false) := mkSlice (w := 0) s22_B s21_B s21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(71777214294589695,4,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s22_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,6,11],[0,2,3,4,5,10,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,64,2048]
def s22_QM : List Nat := [1,4,8,16,32,1024,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 3 8 256 65793 16777215 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1248]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 4485090715960753726
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s23_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s23_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,4,8,16,32]
def s23_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 3 5 2 4 341 1023 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [480]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 4534631067787607790
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s24_B s23_B s23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[5,6,7,9,10,11,12,13],[4,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [32,64,128,512,1024,2048,4096,8192]
def s24_QM : List Nat := [16,256,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 7 8 3 8 2396745 16777215 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_d_4 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1248]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 11158401290455390938
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (14355442858917939,3,[0,2],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s25_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (17361641481138401520,4,[3,0,1],true) := mkSlice (w := 4) s25_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(14355442858917939,3,[0,2],false),(18374966859414961920,4,[0,1,2],false),(17361641481138401520,4,[3,0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[4,6,7,9,12,15],[2,5,8,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,64,128,512,4096,32768]
def s25_QM : List Nat := [4,32,256,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 3 3 31 6 5 32 34636833 1073741823 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_P : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 14 [9079641686440546784,2]) s25_cfg (LevelN_nil true s25_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_n_5 : 1 = s25_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T : Nat := 1880844493789993498
def s26_R : List Nat := [0,1,2]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s26_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s26_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [8,16]
def s26_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 31 2 5 32 33 1023 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [480]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_x_3 := toC16 s26_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 2893606913523066920
def s27_R : List Nat := [0,1,2]
def s27_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (12297829382473034410,3,[1,2],false) := mkSlice (w := 1) s27_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(12297829382473034410,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s27_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[3,5],[1,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [8,32]
def s27_QM : List Nat := [2,4,16,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 15 2 4 16 17 255 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [480]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 1923066384551516848
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s28_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_1 : SliceProp true s28_R s28_T (2459565876494606882,3,[2,3],false) := mkSlice (w := 1) s28_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_2 : SliceProp true s28_R s28_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s28_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s28_s_3 : SliceProp true s28_R s28_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s28_B s27_B s27_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(17361641481138401520,3,[3,1,0],true),(2459565876494606882,3,[2,3],false),(18374966859414961920,4,[0,1,2],false),(14757395258967641292,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s28_s_0
  · exact s28_s_1
  · exact s28_s_2
  · exact s28_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[4,7,9,12],[1,3,6,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [16,128,512,4096]
def s28_QM : List Nat := [2,8,64,256,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 4 4 63 4 6 64 266305 16777215 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_P : List (List Nat) := [[1,0,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 16 [2441003849452950752,289]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 11070016799127935392
def s29_R : List Nat := [0,1,2,3]
def s29_E : List (Nat × Nat × Nat) := [(0,4,5),(1,8,10),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s29_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1080880403494997760,3,[0,1],true) := mkSlice (w := 8) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s29_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s29_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(12297829382473034410,3,[1,2,3],false),(1080880403494997760,3,[0,1],true),(17361641481138401520,4,[0,1,3],false),(3689348814741910323,4,[2,3,0],false)]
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
set_option maxHeartbeats 0 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[5,7,11,12],[1,3,4,9,10,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [32,128,2048,4096]
def s29_QM : List Nat := [2,8,16,512,1024,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 4 4 63 4 6 64 266305 16777215 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_P : List (List Nat) := [[1,0,3,2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 16 [16145422337930433042,13]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_n_5 : 1 = s29_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T : Nat := 3233633873789201632
def s30_R : List Nat := [0,1,2,3]
def s30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (17361641481138401520,3,[0,1,3],false) := mkSlice (w := 4) s30_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_1 : SliceProp true s30_R s30_T (4919131752989213764,3,[2,3],false) := mkSlice (w := 2) s30_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_2 : SliceProp true s30_R s30_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s30_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s30_s_3 : SliceProp true s30_R s30_T (12297829382473034410,4,[2,1,3],false) := mkSlice (w := 1) s30_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(17361641481138401520,3,[0,1,3],false),(4919131752989213764,3,[2,3],false),(18374966859414961920,4,[0,1,2],false),(12297829382473034410,4,[2,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact s30_s_0
  · exact s30_s_1
  · exact s30_s_2
  · exact s30_s_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[5,6,11,13],[2,3,4,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [32,64,2048,8192]
def s30_QM : List Nat := [4,8,16,512,4096,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 4 4 63 4 6 64 266305 16777215 s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_P : List (List Nat) := [[1,0,2,3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_d_5 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_5 : LevelN true s30_T 5 s30_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 16 [2657142669465163232,289]) s30_cfg (LevelN_nil true s30_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_x_5 := toC16 s30_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_n_5 : 1 = s30_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 6 := lowSearch s30_B s30_l_5 (by decide +kernel)

def s31_T : Nat := 860763612991589362
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (1085102592571150095,4,[0,3,1],false) := mkSlice (w := 0) s31_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_1 : SliceProp true s31_R s31_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s31_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_2 : SliceProp true s31_R s31_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s31_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_3 : SliceProp true s31_R s31_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s31_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s31_s_4 : SliceProp true s31_R s31_T (12297829382473034410,4,[2,3,1],true) := mkSlice (w := 1) s31_B s21_B s21_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(1085102592571150095,4,[0,3,1],false),(14757395258967641292,4,[0,2,3],false),(6148914691236517205,4,[2,1,3],false),(3689348814741910323,4,[0,2,3],false),(12297829382473034410,4,[2,3,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s31_s_0
  · exact s31_s_1
  · exact s31_s_2
  · exact s31_s_3
  · exact s31_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,1)]),(1,[(2,0,1)]),(2,[]),(2,[(1,0,1)]),(2,[(3,0,1)]),(3,[]),(3,[(1,0,1)]),(3,[(2,0,1)]),(4,[]),(4,[(1,0,2)]),(4,[(3,0,2)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,4,6,7,8,9,11],[0,2,3,10,12,13,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,16,64,128,256,512,2048]
def s31_QM : List Nat := [1,4,8,1024,4096,8192,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 13 13 127 7 7 128 4432676798593 562949953421311 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_P : List (List Nat) := [[0,1,4,7,10,13,8,2,9,3,5,11,6,12,14,15],[16,17,18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_d_4 : List (List Nat) := [[w32,w2,w0,w3,w31]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_4 : LevelN true s31_T 4 s31_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_x_4 := toC16 s31_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_4 : 1 = s31_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_d_5 : List (List Nat) := [[w0,w1,w48,w3],[w19,w0,w1,w3],[w2,w1,w14,w3],[w20,w2,w1,w3],[w2,w0,w1,w3,w31],[w32,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 1) (nx := s31_x_4) (decHints s31_P 89 [2162291279879095264,9502628337078378980,52367135568955785,16357357396560044048,2585113581797981697,361710743356179492,24172020395820064]) s31_cfg s31_l_4 s31_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_5 : 6 = s31_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_d_6 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_6 : LevelN true s31_T 6 s31_d_6 := levelStep_fast (nl := 6) (nx := s31_x_5) (decHints s31_P 28 [298398913713418514,12712255683959665841,7]) s31_cfg s31_l_5 s31_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_x_6 := toC16 s31_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_n_6 : 1 = s31_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 7 := lowSearch s31_B s31_l_6 (by decide +kernel)

def s32_T : Nat := 861026602429119266
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,10,14),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (6124988953138320640,3,[4,1,2],true) := mkSlice (w := 8) s32_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_1 : SliceProp true s32_R s32_T (1157442765409226768,3,[3,4],false) := mkSlice (w := 4) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_2 : SliceProp true s32_R s32_T (1085086035472220160,4,[0,3,1],false) := mkSlice (w := 16) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_3 : SliceProp true s32_R s32_T (16557098929935,4,[0,3,1],false) := mkSlice (w := 0) s32_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_4 : SliceProp true s32_R s32_T (14699973487531969536,3,[0,2,4],false) := mkSlice (w := 10) s32_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_5 : SliceProp true s32_R s32_T (4629771061636907072,3,[3,4],false) := mkSlice (w := 6) s32_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_6 : SliceProp true s32_R s32_T (9838263505978427528,4,[3,2,4],false) := mkSlice (w := 3) s32_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_7 : SliceProp true s32_R s32_T (3689292520605548544,4,[0,2,3],false) := mkSlice (w := 16) s32_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_8 : SliceProp true s32_R s32_T (6148820867675914240,4,[2,1,3],false) := mkSlice (w := 16) s32_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_9 : SliceProp true s32_R s32_T (12297641735351828480,4,[2,3,1],true) := mkSlice (w := 17) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_10 : SliceProp true s32_R s32_T (11574427654092267680,4,[3,4,1],true) := mkSlice (w := 5) s32_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_11 : SliceProp true s32_R s32_T (14757170082422194176,4,[0,2,3],false) := mkSlice (w := 18) s32_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_12 : SliceProp true s32_R s32_T (6148914691236517205,6,[2,1,3,4],false) := mkSlice (w := 0) s32_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_13 : SliceProp true s32_R s32_T (14757395258967641292,6,[0,2,3,4],false) := mkSlice (w := 2) s32_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s32_s_14 : SliceProp true s32_R s32_T (18446462603027742720,7,[0,1,2,3],false) := mkSlice (w := 16) s32_B s31_B s31_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(6124988953138320640,3,[4,1,2],true),(1157442765409226768,3,[3,4],false),(1085086035472220160,4,[0,3,1],false),(16557098929935,4,[0,3,1],false),(14699973487531969536,3,[0,2,4],false),(4629771061636907072,3,[3,4],false),(9838263505978427528,4,[3,2,4],false),(3689292520605548544,4,[0,2,3],false),(6148820867675914240,4,[2,1,3],false),(12297641735351828480,4,[2,3,1],true),(11574427654092267680,4,[3,4,1],true),(14757170082422194176,4,[0,2,3],false),(6148914691236517205,6,[2,1,3,4],false),(14757395258967641292,6,[0,2,3,4],false),(18446462603027742720,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s32_s_0
  · exact s32_s_1
  · exact s32_s_2
  · exact s32_s_3
  · exact s32_s_4
  · exact s32_s_5
  · exact s32_s_6
  · exact s32_s_7
  · exact s32_s_8
  · exact s32_s_9
  · exact s32_s_10
  · exact s32_s_11
  · exact s32_s_12
  · exact s32_s_13
  · exact s32_s_14
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(14,[(3,2,3)]),(14,[(1,2,3)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[5,8,11,13,14,17,20,21,22,23,24,25,27],[0,2,3,4,6,7,10,16,19,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [32,256,2048,8192,16384,131072,1048576,2097152,4194304,8388608,16777216,33554432,134217728]
def s32_QM : List Nat := [1,4,8,16,64,128,1024,65536,524288,67108864,268435456,536870912,1073741824,2147483648]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 17 17 16383 13 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,3]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_P : List (List Nat) := [[1,2,0,5,3,6,9,10,14,7,12,13,8,17,29,4],[18,19,20,11,22,25,28,21,23,24,26,27,15,30,33,34],[36,38,16,31,32,35,37,39,40,41,42,43,44]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_4 : List (List Nat) := [[w2,w0,w38,w96,w97],[w111,w2,w0,w38,w96],[w2,w0,w38,w138,w97],[w111,w2,w0,w38,w138]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 4 [102]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_4 : 4 = s32_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_5 : List (List Nat) := [[w2,w0,w38,w48,w3,w97],[w111,w2,w0,w38,w48,w3],[w2,w0,w38,w96,w3],[w87,w2,w38,w3],[w0,w198,w38,w3],[w2,w0,w38,w138,w3],[w20,w2,w0,w38,w3,w97],[w20,w111,w2,w0,w38,w3],[w0,w38,w199,w3],[w200,w2,w38,w3],[w139,w2,w0,w3,w5],[w32,w2,w0,w38,w3,w97],[w111,w2,w0,w1,w3,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_5 : LevelN true s32_T 5 s32_d_5 := levelStep_fast (nl := 4) (nx := s32_x_4) (decHints s32_P 120 [409857278702956806,13517812028276832,1576360110276161027,16146495508857231072,463878458705240086,13308383403699077918,73054879807420088,3472294008963955595,7926720200754409520,73113095681]) s32_cfg s32_l_4 s32_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_5 := toC16 s32_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_5 : 13 = s32_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_6_0 : List (List Nat) := [[w2,w0,w38,w48,w3],[w2,w0,w1,w96,w3,w5],[w140,w2,w0,w1,w3,w5],[w2,w0,w1,w267,w3],[w87,w2,w1,w3,w5],[w34,w2,w0,w38,w3],[w2,w201,w1,w3,w5],[w0,w198,w1,w3,w5],[w2,w18,w0,w38,w3],[w2,w0,w1,w3,w268,w5],[w2,w0,w1,w138,w3,w5],[w2,w0,w1,w269,w3],[w20,w2,w0,w38,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6_0 : LevelN true s32_T 6 s32_d_6_0 := levelStep_fast (nl := 13) (nx := s32_x_5) (decHints s32_P 229 [13537876419238979040,161573991143878913,6774313104064774677,2598930892099477538,2603377590737575982,2179953189697101838,16149366069143867360,16147621348303046584,144680346147151894,154213249934557922,16198059244651096398,11385519925958286866,16293483454446919169,2368930787931324931,2585107349614236226,700624211743550979,5683560664992388126,8493959519237890078,12815855719725151968,14]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_6_1 : List (List Nat) := [[w270,w0,w1,w3,w5],[w0,w1,w199,w3,w5],[w200,w2,w1,w3,w5],[w2,w0,w27,w3,w31,w5],[w2,w0,w27,w38,w3],[w2,w0,w1,w3,w271],[w22,w32,w2,w0,w3,w5],[w2,w0,w1,w272,w3],[w32,w2,w0,w38,w3],[w0,w38,w1,w273,w3],[w274,w0,w38,w1,w3],[w2,w38,w1,w275,w3],[w276,w2,w38,w1,w3],[w2,w0,w38,w1,w3,w97]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6_1 : LevelN true s32_T 6 s32_d_6_1 := levelStep_fast (nl := 13) (nx := s32_x_5) (decHints s32_P 327 [4468136950024503810,16152486953561088034,72356730728624178,6129417830466126081,3319066136934736128,1216548185753854689,63343626715791908,1153220601951883281,4472922158008435195,16285581410175946976,16150545843630244354,144412196877767237,1155115993518905086,13959774423190893536,216295931728892161,6930495431064617731,4469389933701828625,72586466613632513,216454463266754862,1170391507657753347,16146495578032836912,1288047214733287449,220026438842061489,16265627549105339923,4575658240]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_6_2 : List (List Nat) := [[w111,w2,w0,w38,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6_2 : LevelN true s32_T 6 s32_d_6_2 := levelStep_fast (nl := 13) (nx := s32_x_5) (decHints s32_P 27 [2018141751611491936,12745726934880805120,1850899]) s32_cfg s32_l_5 s32_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_6 : List (List Nat) := (s32_d_6_0 ++ (s32_d_6_1 ++ s32_d_6_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_6 : LevelN true s32_T 6 s32_d_6 := (LevelN_append s32_l_6_0 (LevelN_append s32_l_6_1 s32_l_6_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_6 := toC16 s32_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_6 : 28 = s32_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_7_0 : List (List Nat) := [[w98,w2,w0,w1,w3,w5],[w2,w0,w1,w48,w3,w5],[w34,w2,w0,w1,w3,w5],[w2,w0,w1,w3,w68,w5],[w69,w2,w0,w1,w3,w5],[w2,w18,w0,w1,w3,w5],[w20,w2,w0,w1,w3,w5],[w2,w56,w0,w1,w3,w5],[w71,w2,w0,w1,w3,w5],[w2,w0,w27,w1,w3,w5],[w2,w0,w1,w3,w31,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7_0 : LevelN true s32_T 7 s32_d_7_0 := levelStep_fast (nl := 28) (nx := s32_x_6) (decHints s32_P 484 [4674754968289296096,11448214987930117344,17284836124473155614,16171034304659336032,293085854159633217,1009120831397170014,12760384399707540993,5775024318239026697,2676636065726472306,2534881178144615941,2482803130768897200,439953497515893072,4761732269141549058,16150277840907011410,162715704749990176,3027072068123493669,2482331131604501797,3315242125823248224,3521868371830300907,12326422411701391584,868649090607354592,720025858651722208,1454103824636653059,4674754968297660481,5446181263310369760,1011621204320059906,2377939094983544322,3323691846844032000,2462906805893128224,630874749581563104,72346796432628240,3314959117441504016,423635241182233347,76644816947057600,2318826180492403425,1009408712003035168,4616926300449145346,180440864714129938]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_7_1 : List (List Nat) := [[w22,w2,w0,w1,w3,w5],[w32,w2,w0,w1,w3,w5],[w2,w0,w38,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7_1 : LevelN true s32_T 7 s32_d_7_1 := levelStep_fast (nl := 28) (nx := s32_x_6) (decHints s32_P 134 [5120434275242498,148075689390645473,2513028464383230466,1567499102143448242,73181303814492417,13911584873134457118,16159219125896462341,11168974355377998962,770150449737134192,15063723271762478000,28992097297]) s32_cfg s32_l_6 s32_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_7 : List (List Nat) := (s32_d_7_0 ++ s32_d_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_7 : LevelN true s32_T 7 s32_d_7 := (LevelN_append s32_l_7_0 s32_l_7_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_7 := toC16 s32_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_7 : 14 = s32_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_d_8 : List (List Nat) := [[w2,w0,w1,w3,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_8 : LevelN true s32_T 8 s32_d_8 := levelStep_fast (nl := 14) (nx := s32_x_7) (decHints s32_P 36 [12086090909539344570,16936871666557553355,935353995081001739,405921086395]) s32_cfg s32_l_7 s32_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_x_8 := toC16 s32_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_n_8 : 1 = s32_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 9 := lowSearch s32_B s32_l_8 (by decide +kernel)

def s33_T : Nat := 9404222468949967490
def s33_R : List Nat := [0,1,2]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (12297829382473034410,3,[1,2],true) := mkSlice (w := 1) s33_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := [(12297829382473034410,3,[1,2],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := by
  intro p hp
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s33_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,7],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,128]
def s33_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 15 2 4 16 17 255 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_d_3 : List (List Nat) := [[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 2 [480]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 9428992644863394522
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s34_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_1 : SliceProp true s34_R s34_T (17361641481138401520,3,[3,0,1],true) := mkSlice (w := 4) s34_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_2 : SliceProp true s34_R s34_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s34_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_3 : SliceProp true s34_R s34_T (18374966859414961920,4,[0,1,2],false) := mkSlice (w := 8) s34_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_4 : SliceProp true s34_R s34_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s34_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s34_s_5 : SliceProp true s34_R s34_T (12297829382473034410,4,[3,2,1],true) := mkSlice (w := 1) s34_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(17361641481138401520,3,[3,0,1],true),(3689348814741910323,4,[0,3,2],false),(18374966859414961920,4,[0,1,2],false),(71777214294589695,4,[1,0,2],false),(12297829382473034410,4,[3,2,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s34_s_0
  · exact s34_s_1
  · exact s34_s_2
  · exact s34_s_3
  · exact s34_s_4
  · exact s34_s_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(2,[(3,0,1),(2,2,3)]),(2,[(0,1,2)]),(2,[(1,0,1)]),(2,[(3,0,1)]),(2,[(3,1,2)]),(3,[]),(3,[(2,0,1),(0,0,2)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(3,[(0,0,1)]),(3,[(2,0,2),(0,0,1)]),(3,[(2,0,2)]),(4,[]),(4,[(3,0,1)]),(4,[(0,0,1)]),(4,[(3,0,2)]),(4,[(0,0,1),(2,2,3)]),(4,[(0,0,2)]),(4,[(0,0,2),(2,1,3)]),(5,[]),(5,[(3,0,2)]),(5,[(1,0,1)]),(5,[(2,0,1)]),(5,[(0,0,2)]),(5,[(3,0,2),(1,1,3)]),(5,[(1,0,1),(0,2,3)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,4,6,7,9,15],[0,2,5,8,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,16,64,128,512,32768]
def s34_QM : List Nat := [1,4,32,256,1024,2048,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 29 29 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_P : List (List Nat) := [[0,2,8,22,1,15,10,16,12,17,11,24,25,6,4,26],[3,23,5,7,20,14,29,9,32,53,18,31,39,40,43,44],[45,33,50,90,34,35,37,38,41,42,46,47,48,49,56,60],[68,69,101,102,30,21,57,79,92,97,99,128,28,36,51,52],[54,55,59,63,72,91,93,98,100,104,109,119,129,130,139,140],[141,145,183,13,58,64,70,71,86,89,94,95,96,105,106,112],[116,117,118,120,123,124,125,127,131,132,155,162,225,61,62,65],[67,73,76,77,78,80,84,87,88,103,115,121,126,133,188,191],[196,199,209,221,222,226,234,244,246,252,66,74,75,81,82,83],[85,107,108,110,111,113,114,122,134,137,138,142,144,148,152,154],[156,157,158,159,160,161,165,168,169,173,176,179,180,184,185,186],[187,189,190,192,193,197,198,202,207,208,211,212,214,215,217,223],[224,230,231,232,233,238,242,243,245,255,19,135,136,143,146,147],[150,151,153,163,164,166,167,170,171,172,174,175,177,181,182,194],[195,200,201,205,210,213,216,218,219,227,228,229,237,239,240,241],[249,250,253,254,256,257,258,260,270,271,273,280,284,285,288,290],[297,318,320,324,343,368,372,386,392,409,420]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_2 : List (List Nat) := [[w10,w28,w60],[w2,w52,w166],[w141,w52,w36],[w79,w49,w1],[w79,w49]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_2 : LevelN true s34_T 2 s34_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [91]) s34_cfg (LevelN_nil true s34_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_2 := toC16 s34_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_2 : 5 = s34_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_0 : List (List Nat) := [[w10,w13,w60,w3],[w28,w2,w0,w60],[w44,w2,w1,w99],[w44,w2,w88,w3],[w44,w2,w36,w1],[w28,w44,w2,w0],[w277,w2,w1,w3],[w44,w2,w142,w3],[w19,w12,w52,w3],[w19,w12,w1,w59],[w10,w12,w1,w37],[w10,w28,w12,w1],[w12,w1,w167,w3],[w10,w168,w1,w3],[w10,w169,w1,w3],[w202,w12,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_0 : LevelN true s34_T 3 s34_d_3_0 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 5 [806302239675]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_1 : List (List Nat) := [[w44,w2,w1,w170],[w28,w12,w2,w60],[w143,w12,w13,w2],[w143,w19,w12,w2],[w73,w12,w60,w3],[w44,w2,w203,w3],[w28,w44,w12,w2],[w73,w44,w12,w3],[w19,w12,w1,w37],[w126,w13,w2,w3],[w19,w12,w80,w3],[w19,w126,w2,w3],[w278,w2,w1,w3],[w139,w12,w2,w1],[w2,w279,w1,w3],[w2,w52,w127,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_1 : LevelN true s34_T 3 s34_d_3_1 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 6 [70078609663703899]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_2 : List (List Nat) := [[w204,w2,w0,w1],[w2,w0,w1,w166],[w65,w2,w36,w1],[w10,w141,w1,w3],[w10,w171,w1,w3],[w2,w52,w144,w3],[w13,w2,w52,w36],[w19,w2,w52,w36],[w2,w36,w100,w1],[w2,w52,w36,w144],[w172,w2,w52,w36],[w2,w36,w173,w1],[w10,w81,w1,w59],[w10,w204,w2,w1],[w10,w171,w1,w59],[w10,w77,w36,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_2 : LevelN true s34_T 3 s34_d_3_2 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 6 [197238164833476043]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_3 : List (List Nat) := [[w10,w2,w1,w166],[w10,w141,w36,w1],[w19,w10,w28,w1],[w13,w2,w174,w1],[w10,w2,w174,w1],[w2,w174,w1],[w10,w280,w2,w1],[w10,w13,w112,w3],[w13,w2,w100,w3],[w22,w19,w10,w47],[w19,w2,w100,w3],[w2,w281,w1,w3],[w2,w100,w27,w1],[w139,w10,w2,w1],[w22,w10,w81,w1],[w175,w13,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_3 : LevelN true s34_T 3 s34_d_3_3 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 10 [849826895387896733,110863]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_4 : List (List Nat) := [[w65,w28,w0,w1],[w282,w2,w1,w3],[w283,w2,w0,w1],[w2,w0,w284,w1],[w66,w0,w1,w37],[w285,w2,w0,w1],[w28,w2,w176,w1],[w177,w28,w2,w1],[w79,w13,w1,w3],[w113,w0,w1,w37],[w79,w13,w1,w37],[w2,w0,w1,w286],[w113,w28,w0,w1],[w205,w2,w0,w1],[w287,w113,w0,w1],[w288,w113,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_4 : LevelN true s34_T 3 s34_d_3_4 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 6 [223947306937691]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_5 : List (List Nat) := [[w22,w82,w13,w0],[w77,w114,w1,w3],[w73,w87,w1,w3],[w20,w34,w66,w3],[w79,w34,w1,w3],[w289,w2,w178,w1],[w290,w2,w178,w1],[w66,w56,w1,w68],[w66,w0,w80,w3],[w49,w2,w101,w1],[w65,w49,w0,w3],[w49,w2,w0,w128],[w49,w2,w101],[w49,w205,w2,w0],[w79,w69,w1],[w291,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_5 : LevelN true s34_T 3 s34_d_3_5 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 17 [1084905557932561739,7843879314464884145]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3_6 : List (List Nat) := [[w65,w145,w1,w3],[w65,w2,w1,w99],[w65,w115,w1,w3],[w292,w2,w1,w3],[w22,w57,w2,w3],[w66,w89,w1,w3],[w82,w66,w1,w3],[w79,w2,w27,w1],[w79,w2,w36,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3_6 : LevelN true s34_T 3 s34_d_3_6 := levelStep_fast (nl := 5) (nx := s34_x_2) (decHints s34_P 2 [11181]) s34_cfg s34_l_2 s34_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_3 : List (List Nat) := ((s34_d_3_0 ++ (s34_d_3_1 ++ s34_d_3_2)) ++ ((s34_d_3_3 ++ s34_d_3_4) ++ (s34_d_3_5 ++ s34_d_3_6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := (LevelN_append (LevelN_append s34_l_3_0 (LevelN_append s34_l_3_1 s34_l_3_2)) (LevelN_append (LevelN_append s34_l_3_3 s34_l_3_4) (LevelN_append s34_l_3_5 s34_l_3_6)))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_3 := toC16 s34_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_3 : 105 = s34_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_0 : List (List Nat) := [[w10,w2,w1,w60,w3],[w13,w2,w0,w60,w3],[w2,w0,w27,w60,w3],[w44,w2,w1,w14,w3],[w10,w44,w2,w1,w3],[w44,w13,w2,w0,w3],[w19,w44,w2,w0,w3],[w83,w44,w2,w1,w3],[w44,w2,w0,w27,w3],[w32,w44,w2,w0,w3],[w12,w2,w1,w88,w3],[w12,w2,w52,w1,w3],[w12,w2,w1,w59],[w12,w2,w36,w1],[w10,w12,w13,w1,w3],[w19,w10,w12,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_0 : LevelN true s34_T 4 s34_d_4_0 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 57 [869523188347243443,2376424629419298227,12685445192651717393,3110738333740592007,13840337685439494508,3275]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_1 : List (List Nat) := [[w10,w12,w47,w1,w3],[w53,w10,w12,w1,w3],[w10,w12,w27,w1,w3],[w10,w12,w1,w3,w31],[w22,w10,w12,w1,w3],[w32,w10,w12,w1,w3],[w12,w2,w0,w1,w37],[w28,w12,w2,w0,w1],[w12,w145,w2,w1,w3],[w12,w2,w1,w99],[w146,w12,w2,w1],[w12,w66,w2,w1,w3],[w12,w206,w2,w1,w3],[w12,w2,w207,w1,w3],[w208,w12,w2,w1,w3],[w12,w115,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_1 : LevelN true s34_T 4 s34_d_4_1 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 25 [2023173877207073025,689265907430366365,19486]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_2 : List (List Nat) := [[w12,w2,w1,w142,w3],[w12,w2,w147,w1,w3],[w2,w0,w1,w209,w3],[w73,w12,w0,w1,w3],[w126,w2,w0,w1,w3],[w168,w2,w0,w1,w3],[w169,w2,w0,w1,w3],[w44,w2,w1,w60,w3],[w12,w13,w2,w60,w3],[w19,w12,w2,w60,w3],[w12,w2,w27,w60,w3],[w32,w12,w2,w60,w3],[w12,w2,w1,w170,w60],[w12,w2,w1,w170],[w143,w12,w2,w1,w60],[w143,w12,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_2 : LevelN true s34_T 4 s34_d_4_2 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 40 [2216915668469203471,2103196405108314172,6646032912275806253,8177517748501401]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_3 : List (List Nat) := [[w44,w148,w2,w1,w3],[w44,w12,w13,w2,w3],[w19,w44,w12,w2,w3],[w44,w12,w2,w27,w3],[w32,w44,w12,w2,w3],[w12,w47,w2,w1,w179],[w32,w12,w2,w1,w179],[w12,w2,w293,w1,w3],[w294,w12,w2,w1,w3],[w12,w2,w1,w203,w3],[w295,w12,w2,w1,w3],[w53,w148,w12,w2,w1],[w148,w12,w2,w1,w31],[w19,w12,w13,w1,w3],[w12,w13,w2,w1,w37],[w12,w2,w1,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_3 : LevelN true s34_T 4 s34_d_4_3 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 37 [12759563124700936136,1496104561263329523,16999734101155715196,1009510801865]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_4 : List (List Nat) := [[w28,w12,w13,w2,w1],[w28,w12,w2,w1],[w12,w13,w2,w3,w31],[w22,w12,w13,w2,w3],[w53,w19,w12,w1,w3],[w19,w12,w2,w3,w31],[w22,w19,w12,w2,w3],[w12,w2,w1,w149,w3],[w129,w12,w2,w1,w3],[w22,w12,w47,w2,w1],[w12,w2,w1,w112,w3],[w12,w2,w80,w1,w3],[w53,w12,w2,w27,w1],[w12,w2,w1,w209,w3],[w73,w12,w2,w1,w3],[w73,w12,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_4 : LevelN true s34_T 4 s34_d_4_4 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 38 [4130068108284184984,3711515657674035091,1972850624357537823,17879080457300324403,129]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_5 : List (List Nat) := [[w12,w2,w27,w1,w31],[w126,w12,w2,w1,w3],[w126,w2,w1,w3],[w12,w116,w2,w1,w3],[w12,w168,w2,w1,w3],[w12,w77,w2,w1,w3],[w22,w32,w12,w2,w1],[w12,w169,w2,w1,w3],[w12,w81,w2,w1,w3],[w2,w0,w180,w3,w31],[w22,w2,w0,w180,w3],[w22,w210,w2,w0,w3],[w296,w2,w0,w1,w3],[w2,w0,w297,w1,w3],[w77,w0,w102,w1,w3],[w2,w0,w298,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_5 : LevelN true s34_T 4 s34_d_4_5 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 25 [9817091754612951867,681109105401579521,394243]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_6 : List (List Nat) := [[w81,w0,w102,w1,w3],[w2,w0,w299,w1,w3],[w13,w2,w0,w88,w3],[w13,w2,w0,w52,w3],[w19,w2,w0,w52,w3],[w20,w2,w52,w1,w3],[w2,w56,w52,w1,w3],[w13,w2,w0,w1,w59],[w19,w2,w0,w1,w59],[w13,w2,w0,w36,w1],[w19,w2,w0,w36,w1],[w2,w18,w36,w1],[w10,w2,w0,w1,w37],[w10,w28,w2,w0,w1],[w10,w65,w2,w1,w3],[w10,w89,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_6 : LevelN true s34_T 4 s34_d_4_6 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 37 [2590173241780453383,3110585143936429004,3110221183287146511,33240500270365468]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_7 : List (List Nat) := [[w10,w82,w2,w1,w3],[w10,w2,w1,w127,w3],[w10,w150,w2,w1,w3],[w22,w10,w2,w56,w1],[w10,w117,w2,w1,w3],[w10,w2,w1,w128,w3],[w10,w2,w151,w1,w3],[w71,w10,w2,w27,w1],[w2,w0,w1,w167,w3],[w2,w0,w100,w1,w3],[w211,w2,w0,w1,w3],[w10,w77,w0,w1,w3],[w212,w2,w0,w1,w3],[w10,w81,w0,w1,w3],[w2,w52,w1,w88,w3],[w10,w13,w2,w88,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_7 : LevelN true s34_T 4 s34_d_4_7 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 35 [5416175617048408161,4643454186518999153,220114806196232672]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_8 : List (List Nat) := [[w19,w10,w2,w88,w3],[w2,w52,w36,w1,w3],[w2,w52,w36,w1],[w10,w13,w2,w52,w3],[w19,w10,w2,w52,w3],[w2,w36,w1,w59],[w10,w47,w2,w1,w59],[w10,w2,w27,w1,w59],[w32,w10,w2,w1,w59],[w10,w2,w173,w1,w3],[w213,w10,w2,w1,w3],[w10,w13,w2,w1,w59],[w19,w10,w2,w1,w59],[w10,w117,w2,w1,w59],[w10,w2,w173,w1,w59],[w213,w10,w2,w1,w59]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_8 : LevelN true s34_T 4 s34_d_4_8 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 48 [15366142233691514368,378234178023483093,10443850522614422467,4896267181588133814,17832983267402708576,1633643408]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_9 : List (List Nat) := [[w53,w10,w2,w36,w1],[w10,w2,w1,w144,w3],[w172,w10,w2,w1,w3],[w10,w2,w36,w1,w31],[w22,w10,w2,w36,w1],[w10,w82,w2,w36,w1],[w10,w13,w2,w36,w1],[w19,w10,w2,w36,w1],[w10,w2,w36,w1,w144],[w172,w10,w2,w36,w1],[w19,w10,w13,w1,w3],[w10,w13,w2,w1,w37],[w10,w2,w1,w37],[w10,w28,w13,w2,w1],[w10,w28,w2,w1],[w53,w10,w13,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_9 : LevelN true s34_T 4 s34_d_4_9 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 64 [15019682822446445355,3100555388185955174,17712799122987414847,8944030064216297649,17755472366529400112,14359148780290700837,14662382817161373586]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_10 : List (List Nat) := [[w10,w13,w2,w3,w31],[w22,w10,w13,w2,w3],[w19,w10,w47,w1,w3],[w19,w10,w2,w3,w31],[w22,w19,w10,w2,w3],[w10,w2,w1,w149,w3],[w10,w129,w2,w1,w3],[w22,w10,w47,w2,w1],[w10,w2,w1,w112,w3],[w10,w2,w80,w1,w3],[w53,w10,w2,w27,w1],[w10,w2,w1,w167,w3],[w73,w10,w2,w1,w3],[w10,w2,w27,w1,w31],[w10,w2,w100,w1,w3],[w2,w100,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_10 : LevelN true s34_T 4 s34_d_4_10 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 45 [4404358467583440223,13131721414072646719,14058885326835621680,17370504059670204541,7935174116543053653]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_11 : List (List Nat) := [[w10,w116,w2,w1,w3],[w10,w211,w2,w1,w3],[w10,w77,w2,w1,w3],[w10,w77,w1,w3],[w22,w32,w10,w2,w1],[w10,w212,w2,w1,w3],[w10,w81,w2,w1,w3],[w10,w81,w1,w3],[w22,w2,w0,w214,w3],[w2,w181,w0,w3,w31],[w22,w2,w181,w0,w3],[w2,w0,w1,w300,w3],[w73,w98,w0,w1,w3],[w2,w301,w0,w1,w3],[w302,w2,w0,w1,w3],[w303,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_11 : LevelN true s34_T 4 s34_d_4_11 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 36 [13314680509458245136,4544538529806917873,10456437011848305526,1]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_12 : List (List Nat) := [[w19,w2,w0,w1,w37],[w19,w28,w2,w0,w1],[w19,w13,w0,w1,w37],[w19,w28,w13,w0,w1],[w22,w19,w13,w0,w3],[w65,w13,w0,w1,w3],[w13,w2,w0,w1,w304],[w305,w13,w2,w0,w1],[w152,w2,w153,w1,w3],[w152,w2,w0,w1,w37],[w28,w152,w2,w0,w1],[w2,w0,w153,w1,w37],[w28,w2,w0,w153,w1],[w66,w13,w0,w1,w3],[w13,w2,w0,w1,w306],[w13,w2,w0,w307,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_12 : LevelN true s34_T 4 s34_d_4_12 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 22 [5931998207752195563,15032084206178205471,337198]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_13 : List (List Nat) := [[w154,w155,w2,w1,w3],[w154,w2,w0,w1,w37],[w154,w28,w2,w0,w1],[w155,w2,w0,w1,w37],[w155,w28,w2,w0,w1],[w73,w13,w0,w1,w3],[w129,w13,w2,w0,w3],[w28,w13,w2,w0,w1],[w215,w2,w0,w1,w37],[w28,w2,w0,w1,w37],[w13,w2,w176,w1,w3],[w177,w13,w2,w1,w3],[w13,w0,w1,w48,w37],[w13,w2,w176,w1,w37],[w177,w13,w2,w1,w37],[w13,w2,w0,w1,w37]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_13 : LevelN true s34_T 4 s34_d_4_13 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 24 [1089871312005816095,17485190172886695340,26194413906398672]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_14 : List (List Nat) := [[w2,w18,w0,w1,w37],[w2,w0,w1,w14,w37],[w20,w2,w0,w1,w37],[w9,w2,w0,w1,w37],[w13,w77,w0,w1,w3],[w13,w2,w0,w80,w3],[w216,w28,w2,w0,w1],[w28,w13,w2,w0,w31],[w22,w28,w13,w2,w0],[w28,w13,w49,w2,w0],[w28,w13,w0,w1,w48],[w28,w2,w18,w0,w1],[w28,w2,w0,w1,w14],[w20,w28,w2,w0,w1],[w9,w28,w2,w0,w1],[w113,w13,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_14 : LevelN true s34_T 4 s34_d_4_14 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 18 [1971467233532784143,15217481786346107322,8952]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_15 : List (List Nat) := [[w113,w0,w1,w3],[w9,w13,w0,w48,w3],[w13,w0,w27,w48,w3],[w13,w2,w0,w149,w3],[w22,w13,w47,w2,w0],[w13,w2,w0,w112,w3],[w308,w2,w0,w1,w3],[w13,w2,w0,w1,w99],[w146,w13,w2,w0,w1],[w2,w309,w0,w1,w3],[w2,w0,w310,w1,w3],[w311,w2,w0,w1,w3],[w82,w13,w0,w1,w3],[w13,w2,w0,w127,w3],[w150,w13,w2,w0,w3],[w22,w13,w2,w56,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_15 : LevelN true s34_T 4 s34_d_4_15 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 36 [4549492511989954143,3671663014793334843,5859729525579063570,15791285]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_16 : List (List Nat) := [[w312,w2,w0,w1,w3],[w313,w2,w0,w1,w3],[w314,w2,w0,w1,w3],[w315,w2,w0,w1,w3],[w2,w316,w0,w1,w3],[w317,w2,w0,w1,w3],[w13,w2,w0,w142,w3],[w13,w2,w147,w0,w3],[w217,w2,w0,w1,w3],[w13,w2,w101,w1,w3],[w182,w13,w2,w1,w3],[w217,w13,w2,w0,w3],[w22,w32,w13,w2,w0],[w2,w318,w0,w1,w3],[w319,w2,w0,w1,w3],[w2,w18,w0,w1,w96]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_16 : LevelN true s34_T 4 s34_d_4_16 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 28 [5982188925656632913,2310827850039024050,0]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_17 : List (List Nat) := [[w140,w2,w18,w0,w1],[w2,w320,w0,w1,w3],[w9,w2,w0,w1,w96],[w140,w9,w2,w0,w1],[w2,w183,w27,w1,w3],[w22,w2,w183,w1,w3],[w184,w2,w27,w1,w3],[w22,w184,w2,w1,w3],[w321,w2,w0,w1,w3],[w2,w0,w1,w322,w3],[w117,w0,w1,w48,w3],[w2,w0,w151,w48,w3],[w2,w0,w1,w323,w3],[w115,w0,w1,w48,w3],[w2,w324,w0,w1,w3],[w175,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_17 : LevelN true s34_T 4 s34_d_4_17 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 16 [16451719949817102404,3536]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_18 : List (List Nat) := [[w2,w0,w1,w325,w3],[w19,w34,w18,w0,w3],[w19,w129,w2,w0,w3],[w22,w19,w47,w2,w0],[w19,w2,w0,w80,w3],[w2,w0,w326,w1,w3],[w19,w150,w2,w0,w3],[w22,w19,w2,w56,w0],[w2,w0,w1,w327,w3],[w328,w2,w0,w1,w3],[w19,w117,w0,w1,w3],[w329,w2,w0,w1,w3],[w19,w115,w0,w1,w3],[w19,w2,w147,w0,w3],[w19,w175,w2,w0,w3],[w2,w114,w27,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_18 : LevelN true s34_T 4 s34_d_4_18 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 9 [5607169647319314612]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_19 : List (List Nat) := [[w2,w114,w1,w3,w31],[w22,w2,w114,w1,w3],[w32,w2,w114,w1,w3],[w87,w2,w27,w1,w3],[w87,w2,w1,w3,w31],[w22,w87,w2,w1,w3],[w32,w87,w2,w1,w3],[w65,w34,w0,w1,w3],[w34,w2,w0,w1,w99],[w146,w34,w2,w0,w1],[w20,w9,w34,w2,w3],[w34,w66,w0,w1,w3],[w2,w0,w330,w1,w3],[w82,w34,w0,w1,w3],[w2,w331,w0,w1,w3],[w332,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_19 : LevelN true s34_T 4 s34_d_4_19 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 24 [1927986988648171279,18841518773830576,337]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_20 : List (List Nat) := [[w34,w2,w0,w128,w3],[w34,w2,w0,w151,w3],[w333,w2,w0,w1,w3],[w73,w34,w0,w1,w3],[w34,w2,w101,w1,w3],[w182,w34,w2,w1,w3],[w34,w77,w0,w1,w3],[w2,w0,w334,w1,w3],[w65,w47,w0,w1,w3],[w335,w2,w0,w1,w3],[w2,w336,w0,w1,w3],[w2,w337,w0,w1,w3],[w2,w178,w0,w1],[w338,w2,w0,w1,w3],[w2,w0,w1,w339,w3],[w89,w0,w1,w3,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_20 : LevelN true s34_T 4 s34_d_4_20 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 30 [6857207006426501409,2164824120110287562,94601638298516319]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_21 : List (List Nat) := [[w2,w0,w1,w340,w3],[w66,w0,w1,w3,w68],[w2,w0,w341,w1,w3],[w9,w2,w56,w1,w68],[w2,w0,w1,w127,w68],[w2,w56,w0,w185,w1],[w2,w0,w342,w1],[w32,w2,w0,w185,w1],[w9,w2,w0,w112,w3],[w2,w0,w80,w14,w3],[w9,w2,w0,w80,w3],[w2,w343,w0,w1,w3],[w2,w0,w1,w344,w3],[w345,w2,w0,w1,w3],[w53,w89,w0,w1,w3],[w346,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_21 : LevelN true s34_T 4 s34_d_4_21 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 20 [1092035304938090272,99908368284573950,4]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_22 : List (List Nat) := [[w53,w66,w0,w1,w3],[w2,w18,w0,w118,w3],[w9,w2,w0,w118,w3],[w2,w347,w0,w118,w3],[w348,w2,w0,w118,w3],[w49,w2,w0,w1,w31],[w49,w2,w18,w0,w3],[w49,w2,w0,w14,w3],[w20,w49,w2,w0,w3],[w9,w49,w2,w0,w3],[w71,w49,w2,w0,w1],[w49,w2,w0,w31],[w349,w49,w2,w0,w3],[w49,w2,w0,w350,w3],[w351,w49,w2,w0,w3],[w352,w49,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_22 : LevelN true s34_T 4 s34_d_4_22 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 44 [6485732143119295216,17523501039451743579,5739197869636017026,6531727276708701616,374267]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_23 : List (List Nat) := [[w71,w49,w2,w0],[w2,w0,w353,w1,w3],[w65,w69,w0,w1,w3],[w354,w2,w0,w1,w3],[w355,w2,w0,w1,w3],[w356,w2,w0,w1,w3],[w69,w2,w0,w1,w128],[w69,w2,w101,w1],[w65,w2,w1,w14,w3],[w65,w83,w2,w1,w3],[w145,w2,w18,w1,w3],[w57,w2,w1,w3],[w22,w2,w18,w14,w3],[w2,w18,w1,w99],[w115,w2,w18,w1,w3],[w357,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_23 : LevelN true s34_T 4 s34_d_4_23 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 56 [483491919032597599,17588051902483930900,17359602749303631746,3398828978347200370,11744313695435465465,1292848928032750383,878091151562718107]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_24 : List (List Nat) := [[w2,w0,w358,w1,w3],[w359,w2,w0,w1,w3],[w2,w0,w1,w360,w3],[w89,w2,w0,w1,w361],[w362,w89,w2,w0,w1],[w9,w89,w2,w1,w3],[w20,w66,w2,w1,w3],[w22,w20,w9,w2,w3],[w66,w2,w56,w1,w3],[w82,w9,w2,w1,w3],[w22,w9,w2,w56,w1],[w22,w32,w9,w2,w0],[w2,w0,w363,w1,w3],[w22,w82,w2,w0,w1],[w364,w2,w0,w1,w3],[w141,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_24 : LevelN true s34_T 4 s34_d_4_24 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 37 [68318340341653508,3391807558333956639,15199724814080414196,2445728052671431931,2591]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_25 : List (List Nat) := [[w365,w2,w0,w1,w3],[w202,w2,w0,w1,w3],[w366,w2,w0,w1,w3],[w367,w2,w0,w1,w3],[w117,w2,w0,w27,w1],[w171,w2,w0,w1,w3],[w368,w2,w0,w1,w3],[w369,w2,w0,w1,w3],[w370,w2,w0,w1,w3],[w371,w2,w0,w1,w3],[w116,w2,w0,w27,w1],[w2,w101,w27,w1],[w139,w2,w0,w1],[w372,w116,w2,w1,w3],[w373,w116,w2,w1,w3],[w79,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_25 : LevelN true s34_T 4 s34_d_4_25 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 49 [4896894621752566977,17559729233001975834,6957096002238091234,6880696444964573880,31014555678209642]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4_26 : List (List Nat) := [[w374,w2,w1,w3],[w22,w81,w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4_26 : LevelN true s34_T 4 s34_d_4_26 := levelStep_fast (nl := 105) (nx := s34_x_3) (decHints s34_P 6 [318081014528]) s34_cfg s34_l_3 s34_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_4 : List (List Nat) := ((((s34_d_4_0 ++ (s34_d_4_1 ++ s34_d_4_2)) ++ (s34_d_4_3 ++ (s34_d_4_4 ++ s34_d_4_5))) ++ ((s34_d_4_6 ++ (s34_d_4_7 ++ s34_d_4_8)) ++ ((s34_d_4_9 ++ s34_d_4_10) ++ (s34_d_4_11 ++ s34_d_4_12)))) ++ (((s34_d_4_13 ++ (s34_d_4_14 ++ s34_d_4_15)) ++ ((s34_d_4_16 ++ s34_d_4_17) ++ (s34_d_4_18 ++ s34_d_4_19))) ++ ((s34_d_4_20 ++ (s34_d_4_21 ++ s34_d_4_22)) ++ ((s34_d_4_23 ++ s34_d_4_24) ++ (s34_d_4_25 ++ s34_d_4_26)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s34_l_4_0 (LevelN_append s34_l_4_1 s34_l_4_2)) (LevelN_append s34_l_4_3 (LevelN_append s34_l_4_4 s34_l_4_5))) (LevelN_append (LevelN_append s34_l_4_6 (LevelN_append s34_l_4_7 s34_l_4_8)) (LevelN_append (LevelN_append s34_l_4_9 s34_l_4_10) (LevelN_append s34_l_4_11 s34_l_4_12)))) (LevelN_append (LevelN_append (LevelN_append s34_l_4_13 (LevelN_append s34_l_4_14 s34_l_4_15)) (LevelN_append (LevelN_append s34_l_4_16 s34_l_4_17) (LevelN_append s34_l_4_18 s34_l_4_19))) (LevelN_append (LevelN_append s34_l_4_20 (LevelN_append s34_l_4_21 s34_l_4_22)) (LevelN_append (LevelN_append s34_l_4_23 s34_l_4_24) (LevelN_append s34_l_4_25 s34_l_4_26)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_4 : 418 = s34_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_0 : List (List Nat) := [[w2,w0,w1,w60,w3],[w44,w2,w0,w1,w3],[w10,w12,w2,w1,w3],[w10,w12,w1,w3],[w12,w13,w2,w0,w1,w3],[w19,w12,w2,w0,w1,w3],[w12,w47,w2,w0,w1,w3],[w53,w12,w2,w0,w1,w3],[w12,w2,w1,w14,w3],[w9,w12,w2,w1,w3],[w12,w2,w1,w3,w119],[w83,w12,w2,w1,w3],[w12,w2,w0,w27,w1,w3],[w12,w2,w0,w1,w3,w31],[w22,w12,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_0 : LevelN true s34_T 5 s34_d_5_0 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 253 [4687755937632082865,2613587795849249793,2679096479322423362,17429452941001408850,14411567193626819616,8169930065231777805,72127702336062268,4618374149299364222,14127564367731476944,1390675780124606531,1225003017319030800,16934056935920312576,6987335169640239872,40673203877773568,3462089527446712644,15001507957146913055,1085368623649931012,15157920923590267170,1523258667747122992,3408961104147398468,2454877985898513]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_1 : List (List Nat) := [[w32,w12,w2,w0,w1,w3],[w10,w2,w1,w3],[w12,w2,w1,w60,w3],[w44,w12,w2,w1,w3],[w12,w2,w1,w3,w179],[w148,w12,w2,w1,w3],[w12,w13,w2,w1,w3],[w19,w12,w2,w1,w3],[w12,w47,w2,w1,w3],[w53,w12,w2,w1,w3],[w12,w2,w27,w1,w3],[w12,w2,w1,w3,w31],[w22,w12,w2,w1,w3],[w32,w12,w2,w1,w3],[w2,w0,w180,w1,w3],[w210,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_1 : LevelN true s34_T 5 s34_d_5_1 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 340 [14207946497463702516,12787521846327119879,16983627067991854619,17970480784212038403,3464914580438120453,1572156601850205139,2736569875764363038,269515998929936737,9301445646142955395,16268120959218430721,2293450488844382576,14501429394190283166,11173305162082618936,15065367789114179359,17531555163863040259,18284894668838456753,17958265551272811473,5555428975409879504,18173116280951289872,9380732186497204099,13420658690100238093,10625673112124101555,7050817260186272303,10806534578181890552,17546942174824820783,9334377703904700656,10055239275194834739,17406200416468717871,8978357290708572498,9912907964889403639,6188002049318424383,4468486998943003938,36860028682196004]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_2 : List (List Nat) := [[w2,w0,w102,w27,w1,w3],[w2,w0,w102,w1,w3,w31],[w22,w2,w0,w102,w1,w3],[w32,w2,w0,w102,w1,w3],[w2,w0,w1,w88,w3],[w2,w0,w52,w1,w3],[w2,w0,w1,w59],[w2,w0,w36,w1],[w10,w13,w2,w0,w1,w3],[w19,w10,w2,w0,w1,w3],[w10,w47,w2,w0,w1,w3],[w53,w10,w2,w0,w1,w3],[w10,w2,w18,w1,w3],[w20,w10,w2,w1,w3],[w10,w2,w56,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_2 : LevelN true s34_T 5 s34_d_5_2 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 224 [5129320022359208023,11740887058720492639,21162516527645174,4847021926442103119,4684522222740587232,16150456782914850609,369947045939651056,2788378444083355868,1062882642902573086,337945120113550622,1161455776857851166,132291241910742800,1171220938453049104,342448552693154048,1157712905699139841,2162871383020085504,1589771982504828827,510613217640386583,949979150440079105,8004949416764047394,1578132217616]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_3 : List (List Nat) := [[w71,w10,w2,w1,w3],[w10,w2,w0,w27,w1,w3],[w10,w2,w0,w1,w3,w31],[w22,w10,w2,w0,w1,w3],[w32,w10,w2,w0,w1,w3],[w12,w2,w1,w3],[w10,w2,w1,w88,w3],[w10,w2,w52,w1,w3],[w10,w2,w1,w3,w59],[w10,w2,w1,w59],[w10,w2,w36,w1,w3],[w10,w2,w36,w1],[w10,w13,w2,w1,w3],[w19,w10,w2,w1,w3],[w10,w47,w2,w1,w3],[w53,w10,w2,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_3 : LevelN true s34_T 5 s34_d_5_3 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 318 [5328103543049105665,7093006021024551136,72353716201131504,80319256768685815,1153263396929007617,17511255324457119058,6778164263749943622,17506019637589480931,3755833818565636848,1094096260117758001,2247726086314921775,9256699336605658931,7739024699341890016,11508656831294682655,4557094999295653482,7406722355666077424,17321003501403086699,3827832084424425590,49398443812517047,17297974355526905712,3102404787408396291,8263952146941806583,17685411165798073263,17802226983459647382,16381834058029069863,540264775011234288,14368295783343592223,2240537995624476468,17336598515808144951,12642562421150191713,8314546851201527668,7673961554384979279,3697427764400569215,1716461110]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_4 : List (List Nat) := [[w10,w2,w27,w1,w3],[w10,w2,w1,w3,w31],[w22,w10,w2,w1,w3],[w32,w10,w2,w1,w3],[w2,w0,w1,w214,w3],[w2,w181,w0,w1,w3],[w98,w2,w0,w27,w1,w3],[w98,w2,w0,w1,w3,w31],[w22,w98,w2,w0,w1,w3],[w32,w98,w2,w0,w1,w3],[w19,w13,w2,w0,w1,w3],[w19,w13,w0,w1,w3],[w19,w2,w0,w1,w3],[w152,w13,w2,w0,w1,w3],[w13,w2,w0,w153,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_4 : LevelN true s34_T 5 s34_d_5_4 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 224 [17543660159693162765,7406160200128754554,1004408686480097751,13152752265503569596,16605025572571286256,17730168570807115520,1942884146626854871,7444184537356564351,18410557923970751216,8194219229675218440,4684873035074195303,234826731064919041,5919152747148357892,2673923326370483985,14624385465416126261,2490397101404123393,17892576543718301509,4847002686448438420,1154104664822183055,771315396385186020,17369257518911048271,11022717387072311144]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_5 : List (List Nat) := [[w154,w13,w2,w0,w1,w3],[w155,w13,w2,w0,w1,w3],[w215,w13,w2,w0,w1,w3],[w13,w2,w0,w1,w3,w37],[w13,w2,w0,w1,w37],[w2,w0,w1,w37],[w216,w13,w2,w0,w1,w3],[w28,w13,w2,w0,w1,w3],[w28,w13,w2,w0,w1],[w28,w2,w0,w1],[w13,w0,w1,w48,w3],[w13,w47,w2,w0,w1,w3],[w53,w13,w2,w0,w1,w3],[w13,w2,w18,w0,w1,w3],[w13,w2,w0,w1,w14,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_5 : LevelN true s34_T 5 s34_d_5_5 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 169 [16203878951373747441,2013393530607746828,14194378150066779071,17356694083557350799,9580439747580333559,795795706497005199,17344065444253072463,12389648229589094235,808394342310686970,8931168075155291727,12390948667558262975,6026432156562422719,5773048195435068751,17726695675353431375,13775378279848038232,2157704157009654196,17434577367547088752,17418884437621301019,16109408818124757908,5476904103669791233,13782987243423334879,5927340802953911885,6076195871743021535,118025232000881119,11885984707759771664,5260731631916932865,348394885599]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_6 : List (List Nat) := [[w20,w13,w2,w0,w1,w3],[w9,w13,w2,w0,w1,w3],[w13,w2,w56,w0,w1,w3],[w13,w2,w0,w1,w3,w119],[w71,w13,w2,w0,w1,w3],[w83,w13,w2,w0,w1,w3],[w13,w2,w0,w27,w1,w3],[w13,w2,w0,w1,w3,w31],[w13,w2,w0,w3,w31],[w22,w13,w2,w0,w1,w3],[w22,w13,w2,w0,w3],[w32,w13,w2,w0,w1,w3],[w2,w18,w0,w1,w48,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_6 : LevelN true s34_T 5 s34_d_5_6 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 130 [721103606909374943,134997973423567105,76789278405942267,2160058623187612498,1287748211542446001,17340305312746430238,2158105889392824861,13327086235086356802,2440745534841073343,6182310153429327350,3511233140778082783,4562898434026249891,16865481784103915425,3410634352871805936,2440847436436961265,17301459636694831786,56402887197]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_7 : List (List Nat) := [[w9,w2,w0,w1,w48,w3],[w2,w183,w1,w3],[w184,w2,w1,w3],[w2,w56,w0,w1,w48,w3],[w2,w0,w1,w48,w3,w119],[w71,w2,w0,w1,w48,w3],[w83,w2,w0,w1,w48,w3],[w2,w0,w27,w1,w48,w3],[w22,w2,w0,w1,w48,w3],[w2,w0,w1,w96],[w140,w2,w0,w1],[w13,w2,w0,w1,w3],[w19,w2,w0,w375,w1,w3],[w19,w2,w376,w0,w1,w3],[w19,w2,w0,w1,w3,w377]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_7 : LevelN true s34_T 5 s34_d_5_7 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 152 [17446364503884046815,3329359761036554719,3593662710118487105,17501907575075168322,16088006047372161821,7142131009798018353,1743420027641476096,3593646347266416452,17001739621008081930,6643336335986864607,4836287870888254962,2157757709143975339,2617768269534151874,2440725891789243502,3679442287183393869,4675675142484059381,12341078918613477940]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_8 : List (List Nat) := [[w19,w2,w0,w1,w378,w3],[w19,w34,w0,w1,w3],[w19,w47,w2,w0,w1,w3],[w53,w19,w2,w0,w1,w3],[w19,w2,w18,w0,w1,w3],[w19,w9,w2,w0,w1,w3],[w19,w2,w56,w0,w1,w3],[w19,w2,w0,w1,w3,w119],[w71,w19,w2,w0,w1,w3],[w19,w83,w2,w0,w1,w3],[w19,w2,w0,w27,w1,w3],[w19,w2,w0,w3,w31],[w22,w19,w2,w0,w1,w3],[w22,w19,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_8 : LevelN true s34_T 5 s34_d_5_8 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 123 [4958496120401235522,17605226408128233699,17600723189368877853,5630026938703811613,4746583223706807536,10156534011843903810,4711924045356855300,9520029805944511987,11825877113539596292,4975996323003970015,3765214590061835550,1437857958121353444,1437848102825339716,18066136681959212362,43916]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_9 : List (List Nat) := [[w2,w114,w1,w3],[w87,w2,w1,w3],[w34,w2,w18,w0,w1,w3],[w34,w2,w0,w1,w14,w3],[w20,w34,w2,w0,w1,w3],[w9,w34,w2,w0,w1,w3],[w34,w2,w56,w0,w1,w3],[w34,w2,w0,w1,w3,w119],[w71,w34,w2,w0,w1,w3],[w83,w34,w2,w0,w1,w3],[w34,w2,w0,w27,w1,w3],[w34,w2,w0,w1,w3,w31],[w22,w34,w2,w0,w1,w3],[w32,w34,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_9 : LevelN true s34_T 5 s34_d_5_9 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 117 [14131723748783546384,2252327459510632927,16070283787260268590,5438043399778641,16073466866686701825,2159003091018315281,2158086309979361329,88191686362992773,16068897390850945617,15356697607361469265,1103908584725303775,2472566216936255747,16128549083791963429,1593704866543673681,17537543843306693087,2440760380169905181,654561068195317]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_10 : List (List Nat) := [[w2,w0,w1,w149,w3],[w129,w2,w0,w1,w3],[w47,w2,w18,w0,w1,w3],[w47,w2,w0,w1,w14,w3],[w20,w47,w2,w0,w1,w3],[w9,w47,w2,w0,w1,w3],[w22,w47,w2,w0,w1],[w2,w18,w0,w1,w3,w68],[w2,w0,w1,w14,w3,w68],[w20,w2,w0,w1,w3,w68],[w9,w2,w0,w1,w3,w68],[w2,w56,w0,w1,w68],[w2,w201,w1,w3],[w379,w2,w1,w3],[w32,w2,w0,w1,w68]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_10 : LevelN true s34_T 5 s34_d_5_10 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 188 [3765642683940011279,4975985282988119307,1153241747070145806,16125408599870685413,3463642367755902769,4780115664911557087,604009038237622751,2473078273034493973,18428541627914279093,106861663703093884,2158070894350509313,17510512250331604422,14985197727293564445,16072825126253187098,144162258688495985,16293514386014892511,16392540990786919953,16079295957643386401,197297338521334641]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_11 : List (List Nat) := [[w2,w0,w185,w1,w3],[w380,w2,w0,w1,w3],[w2,w0,w1,w112,w3],[w2,w0,w80,w1,w3],[w53,w2,w18,w0,w1,w3],[w53,w2,w0,w1,w14,w3],[w53,w20,w2,w0,w1,w3],[w53,w9,w2,w0,w1,w3],[w53,w2,w0,w27,w1],[w2,w381,w1,w3],[w382,w2,w1,w3],[w2,w0,w1,w118,w3],[w2,w0,w118,w3],[w49,w2,w0,w1,w3],[w49,w2,w0,w3],[w69,w2,w18,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_11 : LevelN true s34_T 5 s34_d_5_11 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 259 [16069126186199175395,13614630488770486897,3685106558989251668,4760832193725408308,4617722196632155205,18306923733782244928,77720060654077367,4819545521812266753,2158367793179652386,2158391452389868135,2157315167945441959,8583286334260511431,2158670845195001331,1162583346840028215,1289575414915543520,4675684543940661294,2158436372399276852,4775299143692452343,4902201119162516707,1450779566125711839,16361104986128404736,2158492917136487251,14940553085053951832,10961183025858989916,6665854905354977759,16515233363815423221,98659036992904690,9358255183599443441,177455]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_12 : List (List Nat) := [[w69,w2,w0,w1,w14,w3],[w20,w69,w2,w0,w1,w3],[w9,w69,w2,w0,w1,w3],[w71,w69,w2,w0,w1],[w69,w2,w0,w1,w31],[w65,w2,w0,w1,w3],[w2,w18,w1,w14,w3],[w83,w2,w18,w1,w3],[w2,w18,w0,w27,w1,w3],[w2,w18,w0,w1,w3,w31],[w22,w2,w18,w0,w1,w3],[w32,w2,w18,w0,w1,w3],[w145,w2,w0,w1,w3],[w2,w0,w27,w1,w14,w3],[w22,w2,w0,w1,w14,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_12 : LevelN true s34_T 5 s34_d_5_12 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 181 [656945026141385744,17586597588010660901,1176090590223292445,12849609111439897055,5827746850368517414,7722503609274982174,2157890318541972770,2635132597099694998,4616193049801658962,11885335802249618692,18411242312630030815,10511144871074552093,9880317112796913141,16188503293812339716,2157523306133659120,4255991812131520617,5913243907240268255,16937480579144269519,1059791028337369104,6814472934793364510,41020426886642]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_13 : List (List Nat) := [[w2,w0,w1,w99],[w146,w2,w0,w1],[w89,w2,w0,w1,w3],[w20,w9,w2,w1,w3],[w20,w2,w0,w27,w1,w3],[w22,w20,w2,w0,w1,w3],[w66,w2,w0,w1,w3],[w9,w2,w56,w1,w3],[w9,w2,w0,w27,w1,w3],[w9,w2,w0,w1,w3,w31],[w22,w9,w2,w0,w1,w3],[w32,w9,w2,w0,w1,w3],[w82,w2,w0,w1,w3],[w2,w0,w1,w127,w3],[w150,w2,w0,w1,w3],[w22,w2,w56,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_13 : LevelN true s34_T 5 s34_d_5_13 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 273 [16088055365742121200,6188131834054726993,1081501772807021652,7286248349645086214,220680912949756384,1881925072933745968,14275834954950697301,2157297484510753247,16073263507908195465,2161674262078030753,71200312423040249,15357927032086335549,7052501905302298115,11664105460181966334,9024861672173573,12683350114344508913,18091049932096675327,5913227478990426591,2159654002522718159,5904252202626516169,5407030807926468864,1287771241575351586,2157521453474717177,16070798033267529066,8205334545535289873,2179812674630664529,17523733758736338501,17366513542236326429,6129737871198904105,11664135156379492939,4909641513976658106,128049035]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_14 : List (List Nat) := [[w206,w2,w0,w1,w3],[w2,w0,w207,w1,w3],[w208,w2,w0,w1,w3],[w117,w2,w0,w1,w3],[w2,w0,w1,w128,w3],[w2,w0,w151,w1,w3],[w71,w2,w0,w27,w1],[w115,w2,w0,w1,w3],[w2,w0,w1,w142,w3],[w2,w147,w0,w1,w3],[w73,w2,w0,w1,w3],[w2,w0,w27,w1,w31],[w116,w2,w0,w1,w3],[w2,w101,w1,w3],[w182,w2,w1,w3],[w77,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_14 : LevelN true s34_T 5 s34_d_5_14 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 335 [16088033186232188160,63646380854422945,16158530493054126367,16087775016571232292,1010793289000816545,4886141739196342564,16223849184339107316,2828787726481973744,4175155377385597710,17452647787699445236,4765622061563459869,16083426610757239810,136548315530474417,17357506291460792577,12857560625790982941,17428948480824574038,347096118563128396,16092931699950870302,4837392675517762449,5621668830456951263,3941176566834413893,16187095895053894463,2377920279000196115,8501141769380053572,16502910850822633391,5166155785423548657,16088338106010170427,16069154296689478065,2356194269159492529,2157418707369522223,2440701073336177275,5268634191940940870,4766087266398245953,8222998840746046176,1307209572408221508,3437920256474239232,2160249974220118009,8758]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5_15 : List (List Nat) := [[w22,w32,w2,w0,w1],[w81,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5_15 : LevelN true s34_T 5 s34_d_5_15 := levelStep_fast (nl := 418) (nx := s34_x_4) (decHints s34_P 48 [2158422834034106178,6698910879930954987,4913708755555835716,18099794214201203539,2184726598064041975,6205919]) s34_cfg s34_l_4 s34_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_5 : List (List Nat) := ((((s34_d_5_0 ++ s34_d_5_1) ++ (s34_d_5_2 ++ s34_d_5_3)) ++ ((s34_d_5_4 ++ s34_d_5_5) ++ (s34_d_5_6 ++ s34_d_5_7))) ++ (((s34_d_5_8 ++ s34_d_5_9) ++ (s34_d_5_10 ++ s34_d_5_11)) ++ ((s34_d_5_12 ++ s34_d_5_13) ++ (s34_d_5_14 ++ s34_d_5_15))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_5 : LevelN true s34_T 5 s34_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s34_l_5_0 s34_l_5_1) (LevelN_append s34_l_5_2 s34_l_5_3)) (LevelN_append (LevelN_append s34_l_5_4 s34_l_5_5) (LevelN_append s34_l_5_6 s34_l_5_7))) (LevelN_append (LevelN_append (LevelN_append s34_l_5_8 s34_l_5_9) (LevelN_append s34_l_5_10 s34_l_5_11)) (LevelN_append (LevelN_append s34_l_5_12 s34_l_5_13) (LevelN_append s34_l_5_14 s34_l_5_15))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_5 := toC16 s34_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_5 : 228 = s34_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_6_0 : List (List Nat) := [[w12,w2,w0,w1,w3],[w12,w2,w1,w3],[w2,w0,w102,w1,w3],[w10,w2,w0,w1,w3],[w10,w2,w1,w3],[w98,w2,w0,w1,w3],[w13,w2,w0,w1,w3],[w2,w0,w1,w48,w3],[w19,w2,w0,w1,w3],[w34,w2,w0,w1,w3],[w47,w2,w0,w1,w3],[w2,w0,w1,w3,w68],[w53,w2,w0,w1,w3],[w69,w2,w0,w1,w3],[w2,w18,w0,w1,w3],[w2,w0,w1,w14,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_0 : LevelN true s34_T 6 s34_d_6_0 := levelStep_fast (nl := 228) (nx := s34_x_5) (decHints s34_P 662 [1016072858876383456,1286622943228792338,77441849534038892,13839873920989139388,1571106204167359938,1096559237679600124,15424636257320570675,1010463285889403859,16172691109199667292,3743123840245489744,17357051032694163471,6049774725543092291,7869424832249266368,1011356100134679027,98813111582983743,15784216829435540464,17608796774638488127,15272766253263351987,12753589478694838771,17357334693825875743,5827975543851639042,72340573061701649,10195534928763940097,17308160350815845951,9655452994036969829,17705332796612908530,17357932849398574323,3976456572347710802,17955787875266261023,2234062694321434530,5977934644454040049,17515578620835233332,18329397539940598793,5905314174630830069,2536162792226162420,11462894672965615983,2807223833698698243,15217937766882865730,6480929765784278006,5112790226060654239,5219521293947698991,3679972235623725423,2248309900210047472,3863980956619781430,8054401646768910110,18013958610301733373,5787214929018155183,5958507559604129361,17573603332412386318,9175255359918044002,1031928199731156976,2683621082184228642,3815208541954241151,17438520508675134178,17501700576523772535,16290085010073117335,2373645883840547568,3959634887752938475,18122388097598696995,383180774736847460,16077389420647438255,16107952986517273536,2525997500403179200,2474053957298158975,3522189981909344127,140052423923313393,17473693855709262415,1300995896852184916,1157706652643755278,15779679853674965232,17341660431032126400,9167061095152667917,5693005133504374778,2441031215143800648,1423]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_6_1 : List (List Nat) := [[w20,w2,w0,w1,w3],[w9,w2,w0,w1,w3],[w2,w56,w0,w1,w3],[w2,w0,w1,w3,w119],[w71,w2,w0,w1,w3],[w83,w2,w0,w1,w3],[w2,w0,w27,w1,w3],[w2,w0,w1,w3,w31],[w22,w2,w0,w1,w3],[w32,w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6_1 : LevelN true s34_T 6 s34_d_6_1 := levelStep_fast (nl := 228) (nx := s34_x_5) (decHints s34_P 434 [1009053792296251668,1603000066741903636,9171566002716295247,72520427767952635,17356926703853588143,13857822485221924875,14336206478679940620,17573216128683471791,17910667223323177124,2008850706741284760,3451438669982793758,17573420831116482303,76807604275367437,2473883643861700353,17724531089394915983,3315422290518865263,269936574148525571,17357208181805465390,16196335012460880312,17518917824019431696,1157459735330266982,3521848089627467265,16176663727638376672,17428978940739784176,369962158386323220,5836037443345580687,17667874146945023821,16643174820861662555,366204533907333717,2474016605571709871,16315400218380230031,15961867858355340624,11499647259067350031,4777176670871170607,2390893047970329378,13774188130053672527,17357494060518215206,1019258351407731339,18436346627686874428,12611198736333090593,12652015082245922592,4821374854457628927,5782711298728215381,14808112465982071361,2735642440321007391,2717065089702503503,3199518117458]) s34_cfg s34_l_5 s34_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_6 : List (List Nat) := (s34_d_6_0 ++ s34_d_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_6 : LevelN true s34_T 6 s34_d_6 := (LevelN_append s34_l_6_0 s34_l_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_6 := toC16 s34_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_6 : 26 = s34_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_d_7 : List (List Nat) := [[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_7 : LevelN true s34_T 7 s34_d_7 := levelStep_fast (nl := 26) (nx := s34_x_6) (decHints s34_P 26 [1129449597908590011,14109440918957116354,3528503039476352452,1358869519]) s34_cfg s34_l_6 s34_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_x_7 := toC16 s34_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_n_7 : 1 = s34_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 8 := lowSearch s34_B s34_l_7 (by decide +kernel)

def stop_T : Nat := 11227363700020022284
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,42,43),(1,0,2),(2,2,6),(3,32,40),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (11141290,4,[1,4,2],false) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1426085120,4,[1,4,2],false) := mkSlice (w := 8) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (3689348813882916864,4,[3,4,0,2],false) := mkSlice (w := 32) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3674993371882992384,4,[5,4,0,2],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (5570645,4,[1,4,2],false) := mkSlice (w := 0) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (12249977906276641280,5,[1,4,5,2],false) := mkSlice (w := 9) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (6148914689804861440,5,[4,2,1,3],false) := mkSlice (w := 32) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (13889313184910721216,4,[0,4,5,3],false) := mkSlice (w := 6) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (225176545447116,4,[2,3,5,0],true) := mkSlice (w := 2) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (280375465082880,4,[2,1,0],true) := mkSlice (w := 40) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (187647121205930,5,[1,5,3,2],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (14699973487531969536,4,[2,5,4,0],true) := mkSlice (w := 10) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (264913582817280,4,[1,0,3],false) := mkSlice (w := 36) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (4919131752989213764,4,[3,5,2,4],true) := mkSlice (w := 2) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (12297829382473034410,7,[1,4,5,3,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148820867675914240,5,[3,5,1,2],true) := mkSlice (w := 16) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (1085102592318504960,5,[0,4,1,3],false) := mkSlice (w := 32) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1080880403494997760,5,[0,4,1,5],false) := mkSlice (w := 8) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (16557098929935,5,[0,1,3,5],false) := mkSlice (w := 0) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (17361376567555522560,5,[1,0,3,5],false) := mkSlice (w := 20) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (18374686483949813760,5,[2,5,1,0],true) := mkSlice (w := 24) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446462598732840960,5,[2,3,1,0],true) := mkSlice (w := 48) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (361700864190383365,5,[4,1,3,5],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (281470681743360,6,[1,0,3,2],false) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (93823560602965,6,[5,2,1,3],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (17294086455919964160,6,[1,0,4,5],false) := mkSlice (w := 12) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5787213827046133840,6,[4,5,1,3],false) := mkSlice (w := 4) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (6124988953138320640,7,[4,2,5,1],false) := mkSlice (w := 8) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (6148914691236517205,9,[4,2,5,1,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (280375465148160,8,[5,0,1,2],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(11141290,4,[1,4,2],false),(1426085120,4,[1,4,2],false),(3689348813882916864,4,[3,4,0,2],false),(3674993371882992384,4,[5,4,0,2],false),(5570645,4,[1,4,2],false),(12249977906276641280,5,[1,4,5,2],false),(6148914689804861440,5,[4,2,1,3],false),(13889313184910721216,4,[0,4,5,3],false),(225176545447116,4,[2,3,5,0],true),(280375465082880,4,[2,1,0],true),(187647121205930,5,[1,5,3,2],false),(14699973487531969536,4,[2,5,4,0],true),(264913582817280,4,[1,0,3],false),(4919131752989213764,4,[3,5,2,4],true),(12297829382473034410,7,[1,4,5,3,2],false),(6148820867675914240,5,[3,5,1,2],true),(1085102592318504960,5,[0,4,1,3],false),(1080880403494997760,5,[0,4,1,5],false),(16557098929935,5,[0,1,3,5],false),(17361376567555522560,5,[1,0,3,5],false),(18374686483949813760,5,[2,5,1,0],true),(18446462598732840960,5,[2,3,1,0],true),(361700864190383365,5,[4,1,3,5],false),(281470681743360,6,[1,0,3,2],false),(93823560602965,6,[5,2,1,3],false),(17294086455919964160,6,[1,0,4,5],false),(5787213827046133840,6,[4,5,1,3],false),(6124988953138320640,7,[4,2,5,1],false),(6148914691236517205,9,[4,2,5,1,3],false),(280375465148160,8,[5,0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
  · exact stop_s_23
  · exact stop_s_24
  · exact stop_s_25
  · exact stop_s_26
  · exact stop_s_27
  · exact stop_s_28
  · exact stop_s_29
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(6,[(1,0,2)]),(6,[(1,0,1)]),(6,[(1,1,2)]),(6,[(2,1,2)]),(7,[]),(8,[]),(9,[]),(9,[(1,0,1),(0,2,3)]),(9,[(1,0,1)]),(9,[(3,0,2)]),(9,[(2,0,1)]),(9,[(0,0,2)]),(9,[(3,0,2),(1,1,3)]),(10,[]),(10,[(3,0,2)]),(10,[(2,2,3)]),(10,[(0,1,2)]),(11,[]),(11,[(2,0,2)]),(12,[]),(12,[(3,1,2)]),(12,[(0,1,2)]),(13,[]),(13,[(2,2,3)]),(14,[]),(14,[(2,0,4)]),(14,[(0,0,4)]),(14,[(3,0,4)]),(14,[(1,0,4)]),(14,[(2,0,4),(1,1,5)]),(14,[(3,0,4),(1,1,5)]),(15,[]),(15,[(0,0,1)]),(15,[(3,2,3),(0,0,1)]),(15,[(3,2,3)]),(15,[(0,0,1),(1,2,3)]),(16,[]),(16,[(1,1,2)]),(16,[(1,1,3)]),(16,[(3,0,3)]),(16,[(3,0,3),(1,1,3)]),(16,[(0,0,3)]),(16,[(0,0,2)]),(16,[(0,0,2),(2,3,4)]),(17,[]),(17,[(3,0,3)]),(17,[(3,0,3),(1,1,3)]),(17,[(1,1,3)]),(17,[(2,1,3)]),(17,[(0,0,3)]),(18,[]),(18,[(3,0,3)]),(18,[(0,2,3)]),(19,[]),(19,[(0,2,3)]),(19,[(3,1,2),(0,3,4)]),(20,[]),(20,[(2,1,3)]),(21,[]),(21,[(2,0,2)]),(21,[(2,1,3)]),(21,[(2,0,2),(2,1,3)]),(22,[]),(22,[(0,2,3)]),(22,[(0,2,3),(1,0,1)]),(22,[(1,0,1)]),(22,[(0,2,3),(1,0,4)]),(22,[(0,2,3),(2,0,4)]),(23,[]),(23,[(3,0,3)]),(24,[]),(24,[(0,0,3)]),(24,[(3,0,1),(2,2,4),(0,0,3)]),(24,[(0,0,3),(3,0,2)]),(24,[(0,0,3),(3,0,1)]),(24,[(0,0,3),(2,1,4)]),(25,[]),(25,[(3,1,3)]),(25,[(2,0,2)]),(25,[(0,0,2)]),(25,[(0,1,3)]),(25,[(0,0,3)]),(25,[(3,1,3),(0,0,3)]),(25,[(3,1,3),(1,2,3)]),(25,[(1,2,3),(0,1,3)]),(25,[(3,0,3)]),(25,[(2,0,2),(0,1,3)]),(26,[]),(26,[(3,0,2)]),(26,[(0,1,3)]),(26,[(0,1,2),(0,1,3)]),(26,[(0,1,3),(1,0,4)]),(26,[(0,1,3),(2,0,4)]),(27,[]),(27,[(1,0,2)]),(27,[(0,1,3)]),(27,[(0,1,3),(1,2,4)]),(27,[(0,1,3),(1,0,2)]),(27,[(2,1,2),(1,1,3)]),(27,[(1,1,3),(3,2,4)]),(27,[(1,1,3),(3,2,4),(1,0,2)]),(27,[(1,1,3),(1,0,2)]),(27,[(1,1,3)]),(27,[(2,1,2),(3,1,3),(1,0,5)]),(27,[(3,1,3),(1,0,4)]),(27,[(3,1,3),(1,2,4)]),(27,[(2,1,2),(3,1,3)]),(27,[(3,1,3),(1,0,2)]),(27,[(3,1,3)]),(27,[(2,1,3),(1,0,4)]),(27,[(2,1,3)]),(27,[(2,1,3),(1,2,4)]),(27,[(2,1,3),(1,0,2)]),(27,[(2,1,3),(1,1,2)]),(27,[(1,2,3)]),(27,[(3,2,3)]),(27,[(2,1,2),(1,3,4)]),(27,[(2,1,2),(2,3,4)]),(27,[(2,1,2)]),(27,[(3,2,3),(1,2,3)]),(27,[(1,1,2)]),(27,[(1,0,3),(1,1,2)]),(27,[(2,1,2),(1,1,2)]),(27,[(2,1,2),(1,0,1)]),(27,[(1,1,2),(3,3,4)]),(27,[(2,0,2),(1,0,2)]),(27,[(1,0,2),(0,3,4)]),(27,[(1,0,2),(3,3,4)]),(27,[(1,0,2),(0,1,4)]),(27,[(1,0,2),(3,1,4)]),(28,[]),(28,[(0,2,4)]),(28,[(0,2,4),(1,0,5)]),(28,[(0,1,3)]),(28,[(2,1,3)]),(28,[(0,2,3),(2,1,5)]),(28,[(0,2,4),(0,2,3),(2,1,6)]),(28,[(0,1,3),(0,2,4),(0,2,3),(1,0,7)]),(28,[(0,1,3),(0,2,3),(0,2,4)]),(28,[(2,2,3),(0,1,3)]),(28,[(0,1,3),(0,2,4)]),(28,[(0,1,3),(0,2,4),(1,0,6)]),(28,[(2,1,3),(1,0,5)]),(28,[(0,2,3),(2,1,3),(1,0,6)]),(28,[(0,2,3),(0,2,4),(2,1,3),(1,0,7)]),(28,[(0,2,4),(2,1,3),(1,0,6)]),(28,[(2,1,3),(0,2,3)]),(28,[(2,1,3),(0,2,3),(1,0,6)]),(28,[(2,1,3),(0,2,4),(0,2,3),(1,0,7)]),(28,[(2,1,3),(0,2,3),(0,2,4)]),(28,[(2,1,3),(0,2,4)]),(28,[(2,1,3),(0,2,4),(1,0,6)]),(28,[(0,2,3)]),(28,[(0,2,3),(1,0,5)]),(28,[(0,2,4),(0,2,3),(1,0,6)]),(28,[(2,2,3)]),(28,[(0,2,3),(1,2,3)]),(28,[(0,2,3),(0,2,4)]),(28,[(1,2,3)]),(28,[(1,2,3),(0,4,5)]),(28,[(3,2,3),(2,4,5)]),(28,[(3,2,3)]),(28,[(3,2,3),(2,2,3)]),(28,[(3,2,3),(0,2,4)]),(28,[(3,2,3),(0,2,4),(1,0,6)]),(28,[(0,1,2)]),(28,[(0,1,2),(1,3,5)]),(28,[(0,1,2),(2,3,5)]),(28,[(0,1,2),(2,3,5),(0,2,4)]),(28,[(0,1,2),(1,0,5)]),(28,[(0,2,4),(0,1,2),(1,0,6)]),(28,[(0,1,2),(0,2,4)]),(28,[(2,1,2),(1,3,5)]),(28,[(2,1,2),(2,3,5)]),(28,[(0,2,4),(2,1,2),(2,3,6)]),(28,[(2,1,2),(2,3,5),(0,2,4),(1,0,7)]),(28,[(2,1,2),(2,4,5)]),(28,[(2,1,2)]),(28,[(2,1,2),(0,2,4)]),(28,[(0,2,4),(2,0,5),(2,1,2),(2,3,7)]),(28,[(2,1,2),(0,2,4),(1,0,6)]),(28,[(0,2,4),(1,3,5)]),(28,[(0,2,4),(2,3,5)]),(28,[(0,2,4),(2,0,5)]),(29,[]),(29,[(2,0,1)]),(29,[(0,2,3),(2,0,1)]),(29,[(3,2,3),(2,0,1)]),(29,[(2,0,1),(3,2,3),(2,0,5)]),(29,[(0,2,3)]),(29,[(0,2,3),(0,0,2)]),(29,[(2,0,2),(0,2,3)]),(29,[(0,2,3),(0,0,1)]),(29,[(1,2,3)]),(29,[(2,2,3)]),(29,[(3,2,3),(2,2,3)]),(29,[(2,0,1),(0,0,2),(0,3,5)]),(29,[(3,2,3)]),(29,[(3,2,3),(0,0,2)]),(29,[(3,2,3),(2,0,4)]),(29,[(3,2,3),(2,0,4),(0,0,1)]),(29,[(3,2,3),(0,0,1)]),(29,[(0,0,2)]),(29,[(0,0,2),(1,3,4)]),(29,[(0,0,2),(2,3,4)]),(29,[(0,0,2),(2,3,4),(2,0,1)]),(29,[(0,0,2),(2,3,4),(0,0,1)]),(29,[(0,0,2),(2,3,4),(2,0,1),(2,0,2)]),(29,[(0,0,2),(2,3,4),(2,0,2)]),(29,[(2,0,1),(0,0,2)]),(29,[(2,0,2),(0,0,2)]),(29,[(0,0,2),(1,0,2)]),(29,[(0,0,2),(0,0,1)]),(29,[(1,0,2)]),(29,[(1,0,2),(3,1,4)]),(29,[(3,0,2),(1,1,4)]),(29,[(3,0,2)]),(29,[(3,0,2),(2,0,2)]),(29,[(2,0,2)]),(29,[(0,0,3)]),(29,[(0,0,3),(1,2,4)]),(29,[(0,0,3),(2,2,4)]),(29,[(2,0,1),(0,0,3)]),(29,[(0,0,3),(0,0,1)]),(29,[(3,0,3),(1,1,4)]),(29,[(3,0,3),(1,2,4)]),(29,[(3,0,3),(2,2,4)]),(29,[(3,0,3)]),(29,[(2,0,3)]),(29,[(2,0,1),(1,2,4)]),(29,[(2,0,1),(2,3,4),(0,0,1),(0,2,6)]),(29,[(2,0,1),(2,2,4)]),(29,[(2,0,2),(2,0,1),(2,2,5)]),(29,[(2,0,1),(1,3,4)]),(29,[(2,0,1),(2,3,4)]),(29,[(2,0,2),(2,0,1),(2,3,5)]),(29,[(2,0,2),(2,0,1)]),(29,[(0,0,1)]),(29,[(2,0,1),(0,0,2),(1,3,5)])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[3,10,17,23,24,26,30,31,35,38,39,40,41,43,44,47,48,49,50,54,55,56,57,59,60,63],[1,7,8,9,12,14,15,21,28,32,33,36,42,45,46,52,53,58,61,62])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8,1024,131072,8388608,16777216,67108864,1073741824,2147483648,34359738368,274877906944,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,140737488355328,281474976710656,562949953421312,1125899906842624,18014398509481984,36028797018963968,72057594037927936,144115188075855872,576460752303423488,1152921504606846976,9223372036854775808]
def stop_QM : List Nat := [2,128,256,512,4096,16384,32768,2097152,268435456,4294967296,8589934592,68719476736,4398046511104,35184372088832,70368744177664,4503599627370496,9007199254740992,288230376151711744,2305843009213693952,4611686018427387904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 246 246 1048575 26 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1099512676353,1048577]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[0,26,13,2,43,6,1,27,11,75,17,83,3,47,46,38],[65,18,12,51,15,16,45,60,100,63,57,24,39,31,14,61],[29,44,191,20,84,62,94,69,209,70,59,96,78,67,5,192],[211,204,194,226,4,205,77,87,52,254,264,225,246,256,257,265],[10,196,249,259,266,269,280,193,247,252,267,268,272,276,28,66],[282,300,251,253,255,270,274,275,281,301,302,334,335,248,261,262],[273,277,283,293,294,303,307,312,313,324,325,331,340,98,258,271],[279,284,292,296,297,298,304,311,319,320,321,322,330,333,336,339],[341,101,35,250,260,53,285,286,287,291,295,299,306,310,314,317],[323,326,332,342,347,350,353,362,365,54,263,278,290,305,315,316],[318,329,338,343,346,348,372,373,9,34,138,137,82,99,308,7],[327,328,352,358,359,360,364,366,368,374,377,76,216,398,444,19],[74,288,289,212,337,345,354,355,361,369,376,88,385,390,397,436],[139,140,141,90,71,8,309,344,349,351,356,357,363,367,375,378],[380,389,391,121,399,400,403,405,408,413,416,422,435,439,441,468],[469,241,33,143,142,79,68,73,97,236,370,371,23,379,381,384],[386,387,388,392,393,394,395,396,401,404,409]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_2 : List (List Nat) := [[w9,w7,w218],[w7,w21,w156]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_2 : LevelN true stop_T 2 stop_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [4781199]) stop_cfg (LevelN_nil true stop_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_2 := toC16 stop_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_2 : 2 = stop_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_3_0 : List (List Nat) := [[w16,w35,w0,w8],[w35,w0,w6,w39],[w35,w21,w0,w8],[w45,w35,w0,w8],[w35,w0,w6,w383],[w219,w35,w0,w8],[w20,w7,w11,w40],[w16,w7,w0,w84],[w9,w29,w7,w39],[w7,w21,w0,w40],[w7,w90,w21,w8],[w7,w21,w40],[w9,w7,w50,w21],[w9,w157,w7,w21],[w7,w45,w0,w40],[w7,w0,w40,w220]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3_0 : LevelN true stop_T 3 stop_d_3_0 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 12 [12303600724480761404,666004799387]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_3_1 : List (List Nat) := [[w74,w7,w6,w39],[w15,w221,w0,w6],[w130,w15,w0,w8],[w25,w15,w21,w8],[w74,w7,w21,w8],[w7,w0,w218,w1],[w120,w15,w0,w8],[w23,w25,w64,w8],[w23,w7,w0,w156],[w25,w15,w186,w4],[w33,w25,w15,w91],[w25,w15,w222,w8],[w25,w223,w8,w4],[w103,w104,w0,w8],[w104,w105,w0,w8],[w384,w104,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3_1 : LevelN true stop_T 3 stop_d_3_1 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 6 [14776047544996787343,3]) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_3_2 : List (List Nat) := [[w104,w11,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3_2 : LevelN true stop_T 3 stop_d_3_2 := levelStep_fast (nl := 2) (nx := stop_x_2) (decHints stop_P 0 []) stop_cfg stop_l_2 stop_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_3 : List (List Nat) := (stop_d_3_0 ++ (stop_d_3_1 ++ stop_d_3_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_3 : LevelN true stop_T 3 stop_d_3 := (LevelN_append stop_l_3_0 (LevelN_append stop_l_3_1 stop_l_3_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_3 := toC16 stop_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_3 : 33 = stop_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_0 : List (List Nat) := [[w57,w7,w0,w8,w4],[w35,w18,w0,w8,w4],[w16,w35,w0,w6,w5],[w16,w7,w0,w14,w8],[w35,w0,w1,w6,w26],[w35,w11,w0,w1,w8],[w35,w21,w0,w6,w5],[w7,w0,w14,w6,w39],[w7,w21,w0,w14,w8],[w45,w35,w0,w6,w5],[w45,w0,w14,w6,w51],[w7,w45,w0,w14,w8],[w23,w35,w0,w6,w51],[w23,w7,w35,w0,w8],[w219,w35,w0,w6,w5],[w23,w29,w35,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_0 : LevelN true stop_T 4 stop_d_4_0 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 28 [1129400824612581436,11227740158217669313,17566025849497125423,14506340080350608496,10]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_1 : List (List Nat) := [[w23,w35,w0,w8],[w23,w7,w50,w0,w14],[w15,w35,w0,w8,w4],[w9,w7,w11,w6,w41],[w16,w7,w0,w6,w41],[w20,w9,w7,w11,w8],[w20,w2,w11,w40,w6],[w20,w7,w0,w40,w4],[w20,w16,w7,w0,w8],[w16,w2,w0,w84,w6],[w7,w11,w0,w1,w84],[w7,w15,w0,w84,w4],[w7,w105,w0,w1,w84],[w224,w105,w0,w1,w6],[w9,w158,w7,w0,w5],[w7,w11,w0,w40,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_1 : LevelN true stop_T 4 stop_d_4_1 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 23 [16874490974620294972,18077724529759281393,247333064412801]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_2 : List (List Nat) := [[w9,w7,w0,w6,w39],[w9,w29,w2,w6,w39],[w9,w29,w7,w21,w5],[w9,w7,w21,w0,w8],[w2,w21,w0,w40,w6],[w9,w7,w21,w6,w39],[w7,w90,w21,w6,w5],[w9,w7,w21,w6,w51],[w9,w7,w21,w8],[w2,w21,w40,w6],[w9,w157,w2,w21,w6],[w45,w90,w0,w6,w5],[w9,w45,w0,w6,w51],[w9,w7,w45,w0,w8],[w23,w7,w90,w0,w8],[w9,w159,w7,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_2 : LevelN true stop_T 4 stop_d_4_2 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 41 [10518648255727606509,12830652051643011578,11763174602747583346,1014171575712907514,48398367412127759]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_3 : List (List Nat) := [[w23,w7,w0,w40],[w23,w9,w7,w50,w0],[w2,w0,w40,w220,w6],[w7,w0,w40,w30,w4],[w7,w105,w0,w40,w1],[w7,w385,w0,w1,w4],[w16,w67,w7,w0,w5],[w75,w16,w7,w0,w8],[w16,w7,w0,w6,w39],[w16,w7,w21,w0,w8],[w16,w7,w0,w225,w5],[w16,w7,w0,w226,w8],[w16,w33,w7,w0,w8],[w7,w11,w121,w1,w8],[w7,w160,w11,w1,w8],[w7,w386,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_3 : LevelN true stop_T 4 stop_d_4_3 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 26 [3671295240723666170,3671998683348202170,17784960182438851258,2599611]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_4 : List (List Nat) := [[w29,w7,w0,w1,w122],[w92,w25,w0,w1,w8],[w54,w25,w15,w0,w8],[w29,w7,w0,w1,w39],[w7,w0,w30,w6,w39],[w7,w15,w0,w6,w39],[w7,w221,w0,w1,w6],[w7,w0,w227,w1,w8],[w130,w15,w0,w6,w5],[w7,w130,w0,w1,w8],[w7,w21,w46,w1,w8],[w25,w15,w21,w6,w5],[w7,w25,w21,w1,w8],[w74,w7,w21,w6,w5],[w7,w21,w0,w30,w8],[w7,w15,w21,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_4 : LevelN true stop_T 4 stop_d_4_4 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 31 [17780035043050050055,4679998744040702709,12722937431246156815,30165118956179706]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_5 : List (List Nat) := [[w7,w50,w21,w0,w1],[w157,w7,w21,w0,w1],[w120,w46,w1,w6,w5],[w120,w15,w0,w6,w5],[w45,w0,w64,w6,w5],[w45,w15,w0,w8],[w120,w7,w0,w1,w8],[w23,w25,w64,w6,w5],[w23,w25,w15,w0,w8],[w23,w74,w7,w0,w8],[w23,w7,w0,w64,w8],[w33,w7,w46,w1,w91],[w187,w46,w1,w8,w4],[w50,w43,w46,w1,w4],[w25,w64,w55,w5,w4],[w25,w64,w1,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_5 : LevelN true stop_T 4 stop_d_4_5 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 24 [9292844537952014095,17302666404931170335,10444024504699059616,176953669777951]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_6 : List (List Nat) := [[w25,w15,w64,w8,w4],[w123,w25,w15,w8,w4],[w33,w25,w15,w5,w4],[w25,w15,w0,w8,w91],[w228,w15,w0,w8,w4],[w25,w15,w43,w8,w4],[w33,w25,w15,w8,w4],[w25,w15,w222,w6,w5],[w33,w25,w50,w1,w4],[w33,w7,w25,w1,w91],[w15,w85,w24,w5,w4],[w15,w85,w0,w8,w4],[w7,w0,w156,w1,w4],[w7,w0,w156,w30,w4],[w387,w7,w0,w8,w4],[w7,w186,w0,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_6 : LevelN true stop_T 4 stop_d_4_6 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 18 [1004723906969274895,17343909169135165406,1144160587600965393,10615327]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_7 : List (List Nat) := [[w7,w15,w0,w131,w4],[w15,w105,w0,w6,w229],[w7,w15,w186,w0,w4],[w7,w15,w0,w388,w4],[w187,w15,w0,w8,w4],[w7,w0,w223,w8,w4],[w33,w7,w15,w0,w91],[w7,w0,w161,w1,w131],[w76,w7,w50,w0,w4],[w104,w43,w0,w8,w4],[w103,w7,w0,w106,w8],[w7,w104,w0,w8,w4],[w104,w0,w8,w4],[w7,w105,w0,w106,w8],[w76,w33,w7,w0,w4],[w76,w103,w7,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_7 : LevelN true stop_T 4 stop_d_4_7 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 18 [1004724090540409847,2448867215262072623,152856563331352111]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4_8 : List (List Nat) := [[w7,w389,w0,w8,w4],[w76,w7,w105,w0,w8],[w7,w43,w121,w1,w4],[w230,w33,w7,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4_8 : LevelN true stop_T 4 stop_d_4_8 := levelStep_fast (nl := 33) (nx := stop_x_3) (decHints stop_P 1 [10]) stop_cfg stop_l_3 stop_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_4 : List (List Nat) := (((stop_d_4_0 ++ stop_d_4_1) ++ (stop_d_4_2 ++ stop_d_4_3)) ++ ((stop_d_4_4 ++ stop_d_4_5) ++ (stop_d_4_6 ++ (stop_d_4_7 ++ stop_d_4_8))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := (LevelN_append (LevelN_append (LevelN_append stop_l_4_0 stop_l_4_1) (LevelN_append stop_l_4_2 stop_l_4_3)) (LevelN_append (LevelN_append stop_l_4_4 stop_l_4_5) (LevelN_append stop_l_4_6 (LevelN_append stop_l_4_7 stop_l_4_8))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_4 := toC16 stop_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_4 : 132 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_0 : List (List Nat) := [[w17,w107,w0,w1,w42,w4],[w57,w17,w0,w3,w162,w4],[w57,w17,w188,w0,w3,w5],[w57,w2,w0,w6,w162,w4],[w57,w2,w188,w0,w6,w5],[w57,w7,w0,w6,w5,w4],[w57,w2,w0,w6,w8,w4],[w35,w18,w0,w6,w5,w4],[w7,w18,w0,w14,w8,w4],[w7,w18,w0,w1,w6,w26],[w7,w18,w11,w1,w24,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_0 : LevelN true stop_T 5 stop_d_5_0 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 12 [18234859644926365645,181351398576080]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_1 : List (List Nat) := [[w7,w18,w11,w0,w1,w8],[w7,w0,w231,w1,w8,w4],[w7,w18,w0,w30,w8,w4],[w232,w7,w0,w1,w5,w4],[w7,w0,w1,w233,w5,w4],[w7,w18,w0,w1,w124,w4],[w7,w50,w18,w0,w1,w4],[w234,w7,w0,w1,w8,w4],[w75,w7,w18,w0,w8,w4],[w16,w2,w0,w14,w6,w26],[w16,w7,w0,w14,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_1 : LevelN true stop_T 5 stop_d_5_1 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 30 [14605208787650292512,464480075780202497,30317093616]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_2 : List (List Nat) := [[w16,w2,w14,w6,w24,w5],[w62,w16,w2,w14,w6,w5],[w16,w2,w0,w14,w6,w8],[w35,w11,w0,w1,w6,w5],[w7,w0,w1,w14,w6,w26],[w7,w11,w0,w1,w14,w8],[w7,w21,w0,w14,w6,w5],[w2,w21,w0,w14,w6,w8],[w7,w45,w0,w14,w6,w5],[w23,w7,w35,w0,w6,w5],[w23,w35,w0,w6,w5],[w23,w7,w0,w14,w6,w51]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_2 : LevelN true stop_T 5 stop_d_5_2 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 60 [11250819391005155808,12394601405294278735,12745462659660345840,2268295850505175545,14069124234053624057,4386774083002204403,14136583984589817646,10665462920131]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_3 : List (List Nat) := [[w23,w29,w7,w0,w14,w5],[w23,w7,w0,w14,w8],[w15,w35,w0,w6,w5,w4],[w7,w15,w0,w14,w8,w4],[w35,w0,w1,w6,w51,w4],[w7,w35,w0,w1,w8,w4],[w35,w0,w1,w24,w5,w4],[w29,w35,w0,w1,w5,w4],[w35,w0,w1,w6,w8,w4],[w35,w0,w1,w8,w4],[w7,w50,w0,w1,w14,w4],[w9,w2,w11,w6,w41]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_3 : LevelN true stop_T 5 stop_d_5_3 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 89 [12902702100697927903,8651264919414095577,4367255214570730543,30128541957685308,2309045749103932407,14349484062148623,16101247726735265340,4356985786487737184,9199855885037586236,3693230691606270466,26]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_4 : List (List Nat) := [[w9,w7,w0,w6,w41,w4],[w16,w2,w0,w6,w41],[w7,w11,w0,w1,w6,w41],[w2,w11,w1,w6,w24,w41],[w7,w15,w0,w6,w41,w4],[w7,w0,w1,w24,w41,w4],[w29,w7,w0,w1,w41,w4],[w108,w0,w1,w6,w41,w4],[w20,w9,w7,w11,w6,w5],[w20,w9,w2,w11,w6,w8],[w20,w9,w7,w0,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_4 : LevelN true stop_T 5 stop_d_5_4 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 30 [1088341661762981837,6980423570711383545,17586462107208906430,18059733508227574512,987040]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_5 : List (List Nat) := [[w20,w2,w0,w40,w6,w4],[w20,w16,w7,w0,w6,w5],[w20,w16,w2,w0,w6,w8],[w20,w7,w0,w1,w6,w26],[w20,w7,w11,w0,w1,w8],[w2,w11,w0,w1,w84,w6],[w7,w235,w0,w1,w8,w4],[w20,w7,w15,w0,w8,w4],[w7,w0,w1,w84,w6,w4],[w7,w0,w1,w84,w4],[w2,w11,w0,w61,w6,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_5 : LevelN true stop_T 5 stop_d_5_5 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 53 [2281371221897121706,13550752946948685738,17364413548074238636,13187134684087447839,9940206399032873718,16650361641004126967,84673]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_6 : List (List Nat) := [[w7,w11,w0,w1,w6,w42],[w2,w11,w1,w6,w24,w42],[w62,w2,w11,w1,w6,w42],[w7,w0,w30,w6,w42,w4],[w7,w224,w0,w1,w6,w4],[w7,w0,w1,w24,w42,w4],[w29,w7,w0,w1,w42,w4],[w108,w0,w1,w6,w42,w4],[w163,w0,w1,w6,w42,w4],[w9,w7,w0,w1,w6,w26],[w9,w7,w11,w1,w24,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_6 : LevelN true stop_T 5 stop_d_5_6 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 20 [13977692548536720699,18069127972884786642,467108]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_7 : List (List Nat) := [[w9,w7,w11,w0,w55,w5],[w9,w7,w11,w0,w1,w8],[w9,w158,w2,w0,w6,w5],[w2,w11,w0,w40,w1,w6],[w9,w2,w0,w6,w39],[w9,w7,w21,w0,w6,w5],[w9,w29,w2,w21,w6,w5],[w9,w2,w21,w0,w6,w8],[w9,w2,w21,w6,w39],[w9,w7,w21,w6,w5],[w9,w2,w21,w6,w8],[w9,w7,w45,w0,w6,w5],[w9,w45,w0,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_7 : LevelN true stop_T 5 stop_d_5_7 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 106 [5704762146576015259,2286445627509567738,2368673642858681104,18058214130861672184,18090700355070004998,17780547423459995987,11616260320126432153,18031071133217547258,8285233165332975440,18067221322983076074,10308366055298280148,16499525405870977302,62876399360]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_8 : List (List Nat) := [[w23,w7,w90,w0,w6,w5],[w23,w9,w7,w0,w6,w51],[w23,w9,w29,w7,w0,w5],[w23,w9,w7,w0,w8],[w9,w159,w2,w0,w6,w5],[w23,w2,w0,w40,w6],[w7,w90,w0,w55,w5,w4],[w7,w90,w0,w1,w8,w4],[w9,w7,w0,w30,w8,w4],[w9,w7,w0,w55,w51,w4],[w9,w7,w0,w1,w124,w4],[w7,w0,w40,w1,w6,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_8 : LevelN true stop_T 5 stop_d_5_8 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 73 [5699006759327172495,193861470948356267,12416373530346977802,3432511104095056890,17662887563452151033,14496995662650425300,18065977708531165966,16121743341944613779,708416516032]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_9 : List (List Nat) := [[w7,w0,w40,w1,w8,w4],[w7,w0,w40,w1,w4],[w9,w7,w50,w0,w1,w4],[w390,w0,w40,w1,w6,w4],[w164,w0,w40,w1,w6,w4],[w165,w0,w40,w1,w6,w4],[w2,w0,w40,w1,w391,w4],[w7,w2,w0,w40,w1,w4],[w132,w16,w2,w0,w6,w26],[w16,w7,w0,w1,w24,w5],[w16,w7,w0,w55,w5],[w16,w7,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_9 : LevelN true stop_T 5 stop_d_5_9 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 74 [17425194757437431850,3432009765499120531,3144280339047490230,3123510369601950458,3147946729297658079,551633754710589663,153134095942027822,8138767385314066976,248466587695647]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_10 : List (List Nat) := [[w16,w67,w2,w0,w6,w5],[w75,w16,w2,w0,w6,w8],[w16,w2,w0,w6,w39],[w16,w7,w21,w0,w6,w5],[w16,w2,w21,w0,w6,w8],[w16,w7,w0,w236,w5],[w16,w7,w0,w24,w5],[w16,w7,w0,w8],[w16,w2,w0,w225,w6,w5],[w16,w237,w2,w0,w6,w5],[w16,w2,w0,w226,w6,w8],[w16,w33,w2,w0,w6,w8],[w7,w0,w1,w24,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_10 : LevelN true stop_T 5 stop_d_5_10 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 73 [11093278610648142879,11743964991930318623,45845773937189626,16186134947103924730,13415989579194698401,10330428461346650786,8043782956811418280,2814224063661086194,28]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_11 : List (List Nat) := [[w7,w0,w189,w1,w6,w26],[w132,w7,w0,w1,w6,w26],[w2,w0,w133,w1,w6,w26],[w238,w7,w0,w1,w5],[w158,w7,w0,w1,w5],[w67,w7,w11,w0,w1,w5],[w33,w7,w11,w0,w1,w8],[w7,w11,w0,w93,w1,w8],[w75,w7,w11,w0,w1,w8],[w2,w11,w121,w1,w6,w8],[w2,w160,w11,w1,w6,w8],[w7,w0,w1,w6,w122]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_11 : LevelN true stop_T 5 stop_d_5_11 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 53 [2873333946127621122,12421476231591443970,4327381083650921970,12335116258239296240,17490282390302192511,10483823141]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_12 : List (List Nat) := [[w2,w78,w0,w1,w6,w122],[w29,w2,w0,w1,w6,w122],[w7,w0,w86,w1,w6,w51],[w29,w7,w0,w86,w1,w5],[w7,w0,w86,w1,w8],[w92,w25,w0,w1,w6,w5],[w92,w0,w30,w6,w5],[w92,w15,w0,w6,w5],[w92,w0,w1,w6,w51],[w7,w92,w0,w1,w8],[w54,w7,w0,w46,w1,w8],[w54,w25,w15,w0,w6,w5],[w54,w7,w25,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_12 : LevelN true stop_T 5 stop_d_5_12 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 58 [8585869010252316993,169151854548246317,13564560750636331696,882426517411455098,3404160716388696590,52328186876]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_13 : List (List Nat) := [[w54,w7,w0,w30,w8],[w54,w7,w15,w0,w8],[w54,w7,w50,w0,w1],[w109,w7,w0,w1,w24,w5],[w109,w7,w0,w1,w8],[w7,w0,w1,w24,w70],[w7,w392,w0,w1,w6,w70],[w393,w7,w0,w1,w6,w70],[w7,w43,w0,w58,w1,w8],[w33,w7,w0,w58,w1,w8],[w2,w0,w239,w1,w6,w39],[w165,w21,w0,w1,w6,w39],[w7,w21,w0,w1,w6,w39]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_13 : LevelN true stop_T 5 stop_d_5_13 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 79 [12713850501053079723,8100686003228575418,145537888051839728,1009336616176946976,8246686861842936607,8226792800766665650,11095074675371908896,11030107157297183]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_14 : List (List Nat) := [[w29,w2,w0,w1,w6,w39],[w7,w0,w1,w6,w39],[w7,w0,w227,w1,w6,w5],[w7,w130,w0,w1,w6,w5],[w7,w21,w46,w1,w6,w5],[w7,w25,w21,w1,w6,w5],[w7,w21,w0,w30,w6,w5],[w7,w15,w21,w0,w6,w5],[w7,w21,w0,w1,w6,w51],[w29,w7,w21,w0,w1,w5],[w7,w21,w0,w1,w8],[w157,w2,w21,w0,w1,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_14 : LevelN true stop_T 5 stop_d_5_14 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 84 [9166781682315767586,3395836722979740708,17420488628142280237,4556468483311103813,17536923491821679614,7726786350401072981,15144285154193896303,4599288336303861506,1019607862897214718,3123230819580313296,6337376961177657325,1761071327]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_15 : List (List Nat) := [[w45,w0,w46,w1,w6,w5],[w45,w25,w0,w1,w6,w5],[w45,w15,w0,w6,w5],[w45,w0,w1,w6,w51],[w120,w7,w0,w1,w6,w5],[w7,w45,w0,w1,w8],[w120,w45,w0,w1,w6,w5],[w45,w0,w394,w1,w6,w5],[w395,w45,w0,w1,w6,w5],[w45,w130,w0,w1,w6,w5],[w23,w7,w0,w46,w1,w8],[w23,w25,w15,w0,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_15 : LevelN true stop_T 5 stop_d_5_15 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 75 [7417956607205004927,7712048986034976111,1653400634725985024,16150037965042087168,16200564272512889520,521012579811783201,16425240277706527664,4392123919435318770,3089648]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_16 : List (List Nat) := [[w23,w7,w25,w0,w1,w8],[w23,w74,w7,w0,w6,w5],[w23,w7,w0,w30,w8],[w23,w7,w0,w64,w6,w5],[w23,w7,w15,w0,w8],[w159,w7,w0,w1,w5],[w23,w7,w50,w0,w1],[w25,w0,w46,w1,w8,w4],[w67,w7,w46,w1,w5,w4],[w33,w7,w46,w1,w5,w4],[w7,w0,w46,w1,w8,w91],[w50,w0,w46,w1,w8,w4],[w7,w43,w46,w1,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_16 : LevelN true stop_T 5 stop_d_5_16 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 94 [14772570950978229234,3434850896918934879,1366749058663362574,12920611985314261931,7740547525895012102,7722324220176429168,3428662032401039467,770360873755471912,10315489171253232142,2098939930621189637,130680187438182079,282370]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_17 : List (List Nat) := [[w33,w7,w46,w1,w8,w4],[w7,w0,w396,w1,w8,w4],[w25,w64,w1,w6,w5,w4],[w25,w15,w0,w55,w5,w4],[w25,w15,w0,w1,w8,w4],[w25,w15,w0,w24,w5,w4],[w25,w15,w64,w6,w5,w4],[w123,w25,w15,w6,w5,w4],[w25,w15,w0,w5,w8,w4],[w25,w15,w0,w8,w4],[w25,w15,w0,w6,w5,w91]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_17 : LevelN true stop_T 5 stop_d_5_17 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 63 [4539666594260381920,17303689533926089969,16141727920047980563,17901536247974663152,17296071115731148567,8036093830153989911,3390659043829755656,18275569964335927052,168]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_18 : List (List Nat) := [[w7,w397,w0,w1,w5,w4],[w67,w7,w25,w1,w5,w4],[w25,w50,w0,w1,w8,w4],[w7,w228,w0,w1,w8,w4],[w7,w25,w43,w1,w8,w4],[w33,w7,w25,w1,w8,w4],[w15,w85,w0,w6,w5,w4],[w15,w0,w30,w24,w5,w4],[w15,w0,w30,w8,w4],[w7,w85,w1,w24,w5,w4],[w7,w85,w0,w1,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_18 : LevelN true stop_T 5 stop_d_5_18 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 50 [11957092320161181919,1011444169515570928,13112088540897213039,17325355677587109879,17325471875793881013,537616247]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_19 : List (List Nat) := [[w74,w7,w1,w24,w5,w4],[w74,w7,w0,w1,w8,w4],[w7,w85,w30,w24,w5,w4],[w7,w85,w0,w30,w8,w4],[w7,w0,w30,w6,w398,w4],[w74,w7,w30,w24,w5,w4],[w74,w7,w0,w30,w8,w4],[w7,w0,w30,w6,w110,w91],[w50,w0,w30,w8,w4],[w7,w43,w0,w30,w8,w4],[w33,w7,w0,w30,w8,w4],[w7,w0,w64,w55,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_19 : LevelN true stop_T 5 stop_d_5_19 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 50 [9156645062273157360,17342189046137402871,1004635915040041800,770994091989196559,12730323724488715022,770304626359577354,62996396]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_20 : List (List Nat) := [[w7,w0,w64,w1,w8,w4],[w123,w7,w0,w1,w8,w4],[w67,w7,w15,w0,w5,w4],[w7,w15,w0,w134,w8,w4],[w15,w50,w0,w1,w8,w4],[w7,w240,w0,w1,w8,w4],[w75,w7,w15,w0,w8,w4],[w7,w15,w0,w64,w8,w4],[w7,w15,w0,w6,w229,w4],[w123,w7,w15,w0,w8,w4],[w7,w399,w15,w0,w5,w4],[w15,w50,w0,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_20 : LevelN true stop_T 5 stop_d_5_20 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 74 [2355136541908563279,131285023384079856,7710727536736907378,18232928035184277355,7741806059885101903,8556152614495369855,16196617164466257771,7354781140656]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_21 : List (List Nat) := [[w7,w240,w15,w0,w8,w4],[w7,w15,w43,w0,w8,w4],[w33,w7,w15,w0,w8,w4],[w67,w7,w0,w1,w51,w4],[w7,w0,w400,w1,w5,w4],[w67,w7,w0,w1,w131,w4],[w67,w7,w0,w161,w1,w5],[w7,w0,w401,w1,w8,w4],[w187,w7,w0,w1,w8,w4],[w7,w50,w43,w0,w1,w4],[w33,w7,w50,w0,w1,w4],[w7,w50,w0,w93,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_21 : LevelN true stop_T 5 stop_d_5_21 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 58 [17306044100519231351,10876310932980064023,6854510209364068016,2098685308259259901,310499635408871426,11957092319641465471,538980850]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_22 : List (List Nat) := [[w7,w43,w0,w106,w8,w4],[w7,w0,w106,w8,w4],[w76,w7,w43,w0,w8,w4],[w76,w7,w0,w8,w4],[w33,w7,w43,w0,w1,w4],[w103,w7,w43,w0,w1,w8],[w75,w7,w43,w0,w1,w4],[w33,w7,w0,w241,w1,w8],[w33,w7,w0,w93,w1,w4],[w7,w0,w121,w1,w8,w4],[w7,w160,w0,w1,w8,w4],[w2,w0,w161,w1,w6,w131]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_22 : LevelN true stop_T 5 stop_d_5_22 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 66 [17863800040348951215,17356761968940318715,18189945913715947957,12658632989391596519,13182052226441869987,2503877336026152738,3111979586459500302,18257372927033483307,65]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5_23 : List (List Nat) := [[w2,w0,w133,w1,w6,w402],[w76,w7,w2,w0,w8,w4],[w103,w2,w0,w106,w6,w8],[w76,w33,w2,w0,w6,w4],[w76,w103,w2,w0,w6,w8],[w2,w43,w121,w1,w6,w4],[w230,w33,w2,w0,w6,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5_23 : LevelN true stop_T 5 stop_d_5_23 := levelStep_fast (nl := 132) (nx := stop_x_4) (decHints stop_P 6 [17868868234635574655]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_5 : List (List Nat) := ((((stop_d_5_0 ++ (stop_d_5_1 ++ stop_d_5_2)) ++ (stop_d_5_3 ++ (stop_d_5_4 ++ stop_d_5_5))) ++ ((stop_d_5_6 ++ (stop_d_5_7 ++ stop_d_5_8)) ++ (stop_d_5_9 ++ (stop_d_5_10 ++ stop_d_5_11)))) ++ (((stop_d_5_12 ++ (stop_d_5_13 ++ stop_d_5_14)) ++ (stop_d_5_15 ++ (stop_d_5_16 ++ stop_d_5_17))) ++ ((stop_d_5_18 ++ (stop_d_5_19 ++ stop_d_5_20)) ++ (stop_d_5_21 ++ (stop_d_5_22 ++ stop_d_5_23)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_5_0 (LevelN_append stop_l_5_1 stop_l_5_2)) (LevelN_append stop_l_5_3 (LevelN_append stop_l_5_4 stop_l_5_5))) (LevelN_append (LevelN_append stop_l_5_6 (LevelN_append stop_l_5_7 stop_l_5_8)) (LevelN_append stop_l_5_9 (LevelN_append stop_l_5_10 stop_l_5_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_5_12 (LevelN_append stop_l_5_13 stop_l_5_14)) (LevelN_append stop_l_5_15 (LevelN_append stop_l_5_16 stop_l_5_17))) (LevelN_append (LevelN_append stop_l_5_18 (LevelN_append stop_l_5_19 stop_l_5_20)) (LevelN_append stop_l_5_21 (LevelN_append stop_l_5_22 stop_l_5_23)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 281 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_0 : List (List Nat) := [[w17,w0,w72,w1,w3,w41,w4],[w17,w0,w72,w1,w3,w42,w4],[w17,w107,w0,w1,w14,w5,w4],[w9,w17,w107,w0,w1,w5,w4],[w17,w107,w0,w1,w5,w110,w4],[w17,w107,w0,w1,w5,w134,w4],[w190,w17,w107,w0,w1,w5,w4],[w17,w94,w0,w1,w3,w42,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 16 [3823801347560770927,76523440718434544]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_1 : List (List Nat) := [[w242,w17,w0,w403,w1,w3,w5],[w135,w17,w0,w243,w1,w3,w5],[w135,w244,w17,w0,w1,w3,w5],[w17,w191,w0,w1,w5,w110,w4],[w192,w17,w191,w0,w1,w5,w4],[w17,w404,w0,w1,w3,w5,w4],[w17,w405,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 16 [3782870099576226387,294659]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_2 : List (List Nat) := [[w57,w17,w0,w3,w5,w4],[w406,w0,w1,w5,w4],[w9,w17,w0,w3,w41,w4],[w16,w17,w0,w6,w5],[w17,w0,w1,w6,w26],[w17,w0,w1,w6,w70],[w2,w0,w1,w6,w245],[w57,w2,w0,w3,w162,w4],[w57,w2,w407,w0,w3,w4],[w57,w2,w188,w0,w3,w5,w4],[w57,w2,w0,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_2 : LevelN true stop_T 6 stop_d_6_2 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 136 [16383141738882211087,2193781189719875601,14322316267025880032,3752375905217661385,4752143122748936672,3593991461163491347,18303010509347103579,1233425414328803590,12906758191402967074,1045925915321565502,5827469961279364987,17850110641550905599,17451200162278892813,3971908261029285764,1319009914654]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_3 : List (List Nat) := [[w7,w18,w0,w14,w6,w5,w4],[w2,w18,w0,w14,w6,w8,w4],[w2,w18,w0,w1,w6,w26],[w7,w18,w11,w0,w1,w6,w5],[w2,w18,w11,w1,w6,w24,w5],[w2,w18,w11,w0,w1,w6,w8],[w7,w0,w231,w1,w6,w5,w4],[w7,w18,w0,w30,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_3 : LevelN true stop_T 6 stop_d_6_3 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 61 [17144530448403978271,10516064417463279119,1374700903508394211,4252049453277404979,1090138356126916573,531670204384260611,18063949911497330690,128]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_4 : List (List Nat) := [[w7,w18,w0,w1,w6,w51,w4],[w7,w18,w0,w1,w24,w5,w4],[w29,w7,w18,w0,w1,w5,w4],[w7,w18,w0,w1,w6,w8,w4],[w7,w18,w0,w1,w8,w4],[w108,w18,w0,w1,w6,w5,w4],[w232,w2,w0,w1,w6,w5,w4],[w2,w0,w1,w233,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_4 : LevelN true stop_T 6 stop_d_6_4 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 70 [2347768152087617759,1004870267622511119,11885562512753614716,18401474435286578160,16336652309534571533,14997597125582246432,12974636515982489470,10732133897470275810,197423]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_5 : List (List Nat) := [[w2,w18,w0,w1,w6,w124,w4],[w165,w18,w0,w1,w6,w8,w4],[w164,w18,w0,w1,w6,w8,w4],[w234,w2,w0,w1,w6,w8,w4],[w75,w2,w18,w0,w6,w8,w4],[w16,w2,w0,w14,w3,w26,w4],[w16,w2,w11,w0,w14,w6,w5],[w16,w2,w0,w14,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_5 : LevelN true stop_T 6 stop_d_6_5 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 63 [12829646759851590703,18067312515704294898,1099167003633066560,7016911732135244057,17302571318679441504,117641014127104416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_6 : List (List Nat) := [[w2,w11,w0,w1,w14,w6,w26],[w7,w11,w0,w1,w14,w6,w5],[w2,w11,w1,w14,w6,w24,w5],[w62,w2,w11,w1,w14,w6,w5],[w125,w2,w11,w0,w14,w6,w5],[w2,w11,w0,w1,w14,w6,w8],[w2,w21,w0,w14,w6,w5],[w23,w7,w0,w14,w6,w5],[w23,w29,w2,w0,w14,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_6 : LevelN true stop_T 6 stop_d_6_6 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 92 [13767297285787545862,2235565456437148099,453814946351153664,13767821049785873711,5481778704195760637,11176842542659670243,16841100520276677151,15491660368935319409,13230362916905661759,1495370566969981369,2831]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_7 : List (List Nat) := [[w23,w2,w0,w14,w6,w8],[w2,w0,w1,w6,w246],[w7,w15,w0,w14,w6,w5,w4],[w7,w35,w0,w1,w6,w5,w4],[w35,w0,w1,w6,w5,w4],[w7,w0,w1,w14,w6,w51,w4],[w7,w0,w1,w14,w24,w5,w4],[w29,w7,w0,w1,w14,w5,w4],[w7,w0,w1,w14,w6,w8,w4],[w7,w0,w1,w14,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_7 : LevelN true stop_T 6 stop_d_6_7 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 181 [1016047360301723873,11212786567636556699,2163643174178459162,135422457218466273,7753962252230008654,17826361265554942720,13039661950657668621,46740170702091551,8376648012062531335,8015408713458021319,65192756564682992,2306498282811946559,2854191459416690439,7561579718891211456,153138449250906911,5694527981275881248,14271330109061828475,12747248491828248279,2498602763741264313,189597614211191]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_8 : List (List Nat) := [[w237,w2,w0,w1,w6,w5,w4],[w108,w0,w1,w14,w6,w5,w4],[w163,w0,w1,w14,w6,w5,w4],[w2,w0,w1,w408,w6,w5,w4],[w9,w2,w0,w3,w162,w4],[w9,w2,w11,w3,w41,w4],[w9,w63,w2,w3,w41,w4],[w9,w2,w0,w6,w41,w4],[w16,w2,w0,w3,w41,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_8 : LevelN true stop_T 6 stop_d_6_8 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 87 [441523269622838016,16718257588069925837,1215849913612558096,14058286263598237390,4489862002190785302,16109672680351918094,967202360728107280,3580822666746935103,9435915550583370515,51]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_9 : List (List Nat) := [[w2,w11,w0,w1,w6,w41],[w7,w0,w1,w6,w41,w4],[w2,w0,w1,w6,w24,w41,w4],[w29,w2,w0,w1,w6,w41,w4],[w57,w2,w0,w3,w42,w4],[w57,w2,w0,w409,w3,w4],[w20,w9,w2,w11,w6,w5],[w20,w9,w7,w0,w6,w5,w4],[w20,w9,w2,w0,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_9 : LevelN true stop_T 6 stop_d_6_9 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 109 [4519413984240270783,3743896805824523027,17810947015836660257,4581277098015454733,4674497987276673786,13785243520425987696,868219065891679038,1207185185369244764,17380414831546534926,3702519365794608100,2291671677230063135,18383591401495458294,225]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_10 : List (List Nat) := [[w20,w16,w2,w0,w6,w5],[w20,w7,w11,w0,w1,w6,w5],[w20,w2,w11,w1,w6,w24,w5],[w20,w2,w11,w0,w1,w6,w8],[w7,w235,w0,w1,w6,w5,w4],[w20,w7,w15,w0,w6,w5,w4],[w20,w7,w0,w1,w6,w51,w4],[w20,w7,w0,w1,w24,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_10 : LevelN true stop_T 6 stop_d_6_10 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 79 [17380239373544457795,1328478322086196098,1583520216131764738,9160360077510768159,1006521483090965235,7744958828601417735,6851960684313019376,8246336117883981858,10720818492207]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_11 : List (List Nat) := [[w20,w29,w7,w0,w1,w5,w4],[w20,w7,w0,w1,w6,w8,w4],[w20,w7,w0,w1,w8,w4],[w20,w108,w0,w1,w6,w5,w4],[w2,w0,w1,w84,w6,w4],[w2,w11,w0,w61,w3,w42,w4],[w2,w11,w0,w1,w6,w42],[w7,w0,w1,w6,w42,w4],[w2,w78,w0,w1,w6,w42,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_11 : LevelN true stop_T 6 stop_d_6_11 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 124 [2315424978753026383,9942629521896254527,8134097355030378992,6877004388360794028,17358886229589829618,6893918642282625009,2031057396322730528,1774220418952017905,1240169474012934420,16937493702734303988,14102000934027751341,17560784951563178433,8337112768003917581,4313641135670277047,832875600924]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_12 : List (List Nat) := [[w2,w0,w1,w6,w24,w42,w4],[w62,w2,w0,w1,w6,w42,w4],[w29,w2,w0,w1,w6,w42,w4],[w9,w2,w11,w0,w61,w6,w5],[w9,w2,w11,w0,w1,w6,w26],[w9,w2,w0,w1,w6,w26],[w9,w7,w11,w0,w1,w6,w5],[w9,w2,w11,w1,w6,w24,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_12 : LevelN true stop_T 6 stop_d_6_12 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 77 [5699502621852814655,16427673644711330240,14179883820078191345,1297635046343050806,6195705002404408078,1006590660684026643,3886649853530234754,3450590878966338482,8496078534108671]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_13 : List (List Nat) := [[w62,w9,w2,w11,w1,w6,w5],[w9,w2,w11,w0,w6,w55,w5],[w9,w2,w11,w0,w1,w6,w8],[w9,w2,w0,w3,w39,w4],[w9,w2,w21,w0,w6,w5],[w9,w2,w21,w3,w39,w4],[w9,w2,w21,w6,w5],[w23,w9,w7,w0,w6,w5],[w23,w9,w29,w2,w0,w6,w5],[w23,w9,w2,w0,w6,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_13 : LevelN true stop_T 6 stop_d_6_13 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 193 [1390583138468644595,2170706414675126258,16364703603159464723,1384416194713432496,18357605561220215059,7419716529099059988,8498644078642307299,12804723361203696124,2662501710883917361,1217117470483145779,1130057225621990452,4193221787443723973,18023336655594467391,3817374645120408082,17431748543127660943,5835041394648365942,6123383938175268111,1437002256221597866,11614631650180860848,13810999618733478174,4742008748]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_14 : List (List Nat) := [[w7,w90,w0,w1,w6,w5,w4],[w9,w7,w0,w30,w6,w5,w4],[w9,w7,w0,w1,w6,w51,w4],[w9,w7,w0,w1,w24,w5,w4],[w9,w29,w7,w0,w1,w5,w4],[w9,w7,w0,w55,w5,w4],[w9,w7,w0,w1,w6,w8,w4],[w9,w7,w0,w1,w8,w4],[w9,w2,w0,w1,w6,w247,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_14 : LevelN true stop_T 6 stop_d_6_14 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 132 [17316953003914223419,12341534973943574473,14928591187277041835,3117891030461837345,3304092016994762498,11462780833117692912,4296614064770741180,18052413001247157248,17306663903413201650,742828575855414541,12745783067441019535,193903458533746162,16072518001796814576,13141362010735425392,5704746786445507234,50540218]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_15 : List (List Nat) := [[w9,w2,w78,w1,w24,w5,w4],[w9,w108,w0,w1,w6,w5,w4],[w9,w163,w0,w1,w6,w5,w4],[w9,w2,w0,w1,w6,w124,w4],[w2,w0,w40,w1,w6,w8,w4],[w2,w0,w40,w1,w6,w4],[w9,w165,w0,w1,w6,w8,w4],[w9,w164,w0,w1,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_15 : LevelN true stop_T 6 stop_d_6_15 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 70 [225267530568298531,4754234411329269983,12748004631099341407,15704245388859926011,12373217364050427551,13523107564203221691,12694678867690882810,16080949887824811986,42864]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_16 : List (List Nat) := [[w16,w2,w0,w61,w6,w5],[w2,w0,w61,w6,w26],[w95,w2,w0,w61,w3,w5],[w132,w16,w2,w0,w3,w26,w4],[w16,w2,w0,w1,w6,w26],[w16,w2,w0,w6,w26],[w16,w95,w2,w0,w3,w5],[w16,w7,w0,w1,w6,w5],[w16,w2,w0,w1,w6,w24,w5],[w62,w16,w2,w0,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_16 : LevelN true stop_T 6 stop_d_6_16 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 143 [3545705535356657715,1422581464404409860,5484822722307294403,16179165032890766529,16185568878459797809,4753199626368651059,246731453990731628,71501064056040478,12682798319386444275,17362420962592296451,756330961552259903,15634403380527954462,4701792124154233344,2831466605445937]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_17 : List (List Nat) := [[w16,w2,w0,w6,w55,w5],[w16,w2,w0,w1,w6,w8],[w16,w2,w0,w3,w39,w4],[w16,w2,w21,w0,w6,w5],[w16,w2,w0,w6,w236,w5],[w16,w7,w0,w6,w5],[w16,w2,w0,w6,w24,w5],[w62,w16,w2,w0,w6,w5],[w16,w2,w0,w6,w8],[w95,w2,w0,w1,w3,w26],[w2,w11,w0,w189,w1,w6,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_17 : LevelN true stop_T 6 stop_d_6_17 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 226 [17515393980700292064,2458404791122923717,2808592205753152992,3679470559486402747,3726714514245360411,15419973694393683505,1385842031510921267,4661242985308175100,11736492790644605952,119925949652218160,3093987646682233406,15563561406066303200,10308188180499636448,4701944936304535800,3810157492910821311,4831503795957543392,1086391168412967648,18138845246479589434,18005592497965883591,56007635553509608,400549196521724]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_18 : List (List Nat) := [[w132,w2,w11,w0,w1,w6,w26],[w7,w0,w1,w6,w26],[w2,w0,w1,w6,w24,w26],[w62,w2,w0,w1,w6,w26],[w125,w2,w0,w1,w6,w26],[w95,w47,w0,w1,w3,w5],[w95,w69,w0,w1,w3,w5],[w7,w11,w0,w1,w24,w5],[w7,w11,w0,w1,w55,w5],[w7,w11,w0,w1,w8],[w238,w2,w0,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_18 : LevelN true stop_T 6 stop_d_6_18 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 218 [17302795167852987024,16712864123120066449,16189314906990375136,2021570390062283504,3810157497207883343,2368946258514682080,3544339530352093993,1010425756476703596,3422513642531336195,5484826631398760451,434041012850008172,15562609685496201822,17442160878027058976,16151280602184810722,3238666520283373600,25599873243982880,144323055637749794,454618237741403982,10332941100745166622,2157838238075384353,2162326918144319735,3761243311]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_19 : List (List Nat) := [[w158,w2,w0,w1,w6,w5],[w67,w2,w11,w0,w1,w6,w5],[w2,w11,w0,w133,w1,w6,w5],[w33,w2,w11,w0,w1,w6,w8],[w2,w11,w0,w93,w1,w6,w8],[w75,w2,w11,w0,w1,w6,w8],[w2,w0,w1,w6,w122],[w7,w0,w86,w1,w6,w5],[w2,w78,w0,w86,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_19 : LevelN true stop_T 6 stop_d_6_19 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 108 [9156608857628532787,5532097849895042565,2158005921919237954,14920074680268246247,11466757285668133364,2065447853276918218,17448861809293335586,1306362810743316860,10888829719525154,17471466425055913787,13916820977833140828,29245158416]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_20 : List (List Nat) := [[w29,w2,w0,w86,w1,w6,w5],[w2,w0,w86,w1,w6,w8],[w7,w92,w0,w1,w6,w5],[w92,w0,w1,w6,w5],[w54,w7,w0,w46,w1,w6,w5],[w54,w7,w25,w0,w1,w6,w5],[w54,w7,w0,w30,w6,w5],[w54,w7,w15,w0,w6,w5],[w54,w7,w0,w1,w6,w51],[w54,w29,w7,w0,w1,w5],[w54,w7,w0,w1,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_20 : LevelN true stop_T 6 stop_d_6_20 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 235 [17449143060336951617,6782908123049554635,39670976267435553,17446393891644284151,1009434391075750076,10011516055379378402,2328928043758782639,135673276234414878,625756265751912482,2490209724341879326,8840576853371105024,12730301787286450347,12461577819546890250,506292876951436139,17775715084012487311,2787481929455370460,153124595528901056,2461764813316616224,17448598815732343008,17311317651005432012,14928037138474397753,16297250703717556013,5]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_21 : List (List Nat) := [[w109,w7,w0,w1,w6,w5],[w109,w2,w0,w1,w6,w24,w5],[w109,w2,w0,w1,w6,w8],[w7,w0,w1,w6,w70],[w2,w0,w1,w6,w24,w70],[w62,w2,w0,w1,w6,w70],[w7,w0,w58,w1,w24,w5],[w7,w0,w58,w1,w8],[w2,w43,w0,w58,w1,w6,w8],[w33,w2,w0,w58,w1,w6,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_21 : LevelN true stop_T 6 stop_d_6_21 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 172 [8592313320452805088,12614035890411867055,14924368551650320491,8591462904589521006,8543855219533873211,2483469142753615351,7353445109956833504,13835622251864532192,4760868170059751727,175079694931202562,2337946558547078926,16069122755657731247,3132019408463857376,17441880610119495087,1161277183674671204,12833526459]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_22 : List (List Nat) := [[w2,w0,w239,w1,w3,w39,w4],[w2,w21,w0,w1,w6,w39],[w2,w0,w1,w6,w39],[w7,w21,w0,w1,w6,w5],[w29,w2,w21,w0,w1,w6,w5],[w2,w21,w0,w1,w6,w8],[w7,w45,w0,w1,w6,w5],[w45,w0,w1,w6,w5],[w23,w7,w0,w46,w1,w6,w5],[w23,w7,w25,w0,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_22 : LevelN true stop_T 6 stop_d_6_22 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 249 [12186164074412261599,16413683283249804415,12624218123935108113,16299409200894587454,17420227370219936816,17203348014037605447,12624212557657588017,16938643763762031422,10511158448604520113,16080698343119911679,2711694008062440353,13771479952357716053,4261224512282500592,13766976498144967455,12817941758485138976,17447793773756071717,2234315904268790541,13513646565184555004,5791102659737287711,15492569763721911792,16078379234660429836,1130361853644377249,159018102394061342,18022825229442555906,12876318117188383199,8336692896910593395,135673277802854349,11664078952436998178,13186813616002309625,18424044251875373091,2157226675893381661,91]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_23 : List (List Nat) := [[w23,w7,w0,w30,w6,w5],[w23,w7,w15,w0,w6,w5],[w23,w7,w0,w1,w6,w51],[w23,w29,w7,w0,w1,w5],[w23,w7,w0,w1,w8],[w2,w410,w0,w1,w6,w5],[w159,w2,w0,w1,w6,w5],[w25,w0,w46,w1,w6,w5,w4],[w7,w0,w46,w1,w24,w5,w4],[w7,w0,w46,w1,w55,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_23 : LevelN true stop_T 6 stop_d_6_23 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 174 [12321912480920817835,7718597044722121392,7710210917753598123,13015930048744136176,17429011854950886150,17775715084014422813,11664090633655681083,17671881808859373573,2157259415009493572,2368930787592635051,2395828096858923015,16175273940680842738,8096097672226684448,3148542959132803775,568109904444913451,230211407549694768,17338765235500098078,16198055810167267461,17015645086582505505,32]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_24 : List (List Nat) := [[w7,w0,w46,w1,w5,w8,w4],[w7,w0,w46,w1,w8,w4],[w25,w15,w0,w1,w6,w5,w4],[w25,w15,w0,w6,w5,w4],[w7,w25,w0,w1,w24,w5,w4],[w7,w25,w0,w1,w55,w5,w4],[w7,w25,w0,w1,w5,w8,w4],[w7,w25,w0,w1,w8,w4],[w15,w0,w30,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_24 : LevelN true stop_T 6 stop_d_6_24 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 176 [2099271283445014000,10305237800348409632,13969917557728022019,8264169022940782065,17428962590798508727,536187779181191225,17319751187352526320,16072792168745525065,17924853193997420481,17314634149920742429,13969884745000057885,17351276389046427130,17356908210281217053,17441810095996886045,2025545475758812189,16203686343281220898,2158033706616942606,2166163109507620716,59073607743797035,2157736452229279518,17704176803862601773,2157351629330902541,517358733845329725,30568464240]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_25 : List (List Nat) := [[w7,w85,w0,w1,w6,w5,w4],[w74,w7,w0,w1,w6,w5,w4],[w7,w0,w1,w30,w24,w5,w4],[w7,w0,w1,w30,w8,w4],[w7,w85,w0,w30,w6,w5,w4],[w74,w7,w0,w30,w6,w5,w4],[w7,w0,w30,w24,w5,w4],[w7,w0,w30,w6,w5,w110,w4],[w7,w0,w30,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_25 : LevelN true stop_T 6 stop_d_6_25 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 157 [15122894043468779999,14773252429952392694,11321476282098176479,8843048625880560831,8096336532103178928,16111336811984335344,12394029994638538705,12394679161766521771,15122813779024152354,16117571603961396435,773137895623670737,2159108644817461197,15122839104989688045,552547138381094394,1004490779309117099,770393841314016264,17356888485629640510,2170170772813233437,769867059031944107,1009579402183027628,57516]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_26 : List (List Nat) := [[w7,w0,w64,w1,w6,w5,w4],[w123,w7,w0,w1,w6,w5,w4],[w7,w15,w0,w1,w24,w5,w4],[w7,w15,w0,w55,w5,w4],[w7,w15,w0,w6,w5,w134,w4],[w7,w15,w0,w1,w5,w8,w4],[w7,w15,w0,w1,w8,w4],[w7,w15,w0,w64,w6,w5,w4],[w123,w7,w15,w0,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_26 : LevelN true stop_T 6 stop_d_6_26 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 151 [5765183052400869855,351808034507579871,16275946441020681474,30125979195296757,1004830942143045383,12712287374435016472,7714104202534723062,7745661336505222832,514004214719644592,534638815317194418,8072352545747512171,17487487119282537919,2499504260860562973,3099042456585248242,13164781130465277743,269937465667493366,8133309545639178283,12684028474629692923,14852291490381438454,18190284756559620971,56861]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_27 : List (List Nat) := [[w7,w15,w0,w6,w5,w411,w4],[w7,w15,w0,w24,w5,w4],[w7,w15,w0,w8,w4],[w7,w0,w1,w24,w51,w4],[w7,w0,w1,w55,w51,w4],[w7,w412,w0,w1,w5,w4],[w7,w0,w1,w124,w4],[w7,w413,w0,w1,w5,w4],[w67,w7,w0,w1,w5,w4],[w7,w0,w248,w1,w5,w4],[w7,w0,w1,w249,w4],[w7,w50,w0,w1,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_27 : LevelN true stop_T 6 stop_d_6_27 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 296 [17323944447862109887,7718614166425956427,7712046989345481183,6625041802140377195,1144440974577890016,16005215539506916110,13771445749381032747,3395140958637121283,2585184868419564000,16148819777843093536,10806105968906084384,2026657078814121458,16202559417430843616,2306421361154860918,12032152298424827394,2066029429488688162,16148797769117641756,1064241353086955553,9267165586792990,17294436980311917058,8006821803522678557,16275866949489729008,2842395947374157302,16174570313360759538,535936112492945520,8584431665251025662,873119849048469984,1017236405341658608,16069122875140988672,17428681514747548800,16077289927418016440,17428685019440884209,2162238132511568427]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_28 : List (List Nat) := [[w7,w50,w0,w1,w4],[w7,w43,w0,w1,w8,w4],[w33,w7,w0,w1,w8,w4],[w7,w0,w93,w1,w8,w4],[w75,w7,w0,w1,w8,w4],[w414,w2,w0,w1,w5,w4],[w67,w2,w0,w1,w6,w131,w4],[w67,w2,w0,w161,w1,w6,w5],[w2,w0,w415,w133,w1,w6,w5],[w7,w2,w43,w0,w1,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_28 : LevelN true stop_T 6 stop_d_6_28 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 206 [16149064243045335552,12744949392963472880,12744956111113625102,2026041284050677774,17433960952972300767,17487726220898639645,17230200287041933085,16285579400092704555,12931227406314993,1021665243227627919,13218823707281923568,3471696840770989554,16275777184990355200,9286188174981144050,16078922754216353574,2589815037762675714,13771430119513041922,12878829021986033138,16350069906049280706,13190515554561163888,3312124426642800162,2170778048988575568,1004909625341865991,2157822553257734792,9697565618631415,206921504968093187,2157910514122825207,434175348947312495,11008864831]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_29 : List (List Nat) := [[w2,w43,w0,w106,w6,w8,w4],[w2,w0,w106,w6,w8,w4],[w76,w2,w43,w0,w6,w8,w4],[w76,w2,w0,w6,w8,w4],[w33,w2,w43,w0,w1,w6,w4],[w103,w2,w43,w0,w1,w6,w8],[w75,w2,w43,w0,w1,w6,w4],[w33,w2,w0,w241,w1,w6,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_29 : LevelN true stop_T 6 stop_d_6_29 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 58 [11173888269671526879,11212801017105235867,11173882910108344081,207072136717606385,18054981418881891244,16887847889104731933,16078607331012828932,18139376558629843202,16072832163684274221,12351042306]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6_30 : List (List Nat) := [[w33,w7,w2,w0,w1,w8,w4],[w33,w2,w0,w93,w1,w6,w4],[w7,w2,w0,w93,w1,w8,w4],[w2,w0,w121,w1,w6,w8,w4],[w2,w160,w0,w1,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_30 : LevelN true stop_T 6 stop_d_6_30 := levelStep_fast (nl := 281) (nx := stop_x_5) (decHints stop_P 32 [2468023109379317766,206972266146301446,206913391165590781,1700358]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_6 : List (List Nat) := ((((stop_d_6_0 ++ (stop_d_6_1 ++ stop_d_6_2)) ++ ((stop_d_6_3 ++ stop_d_6_4) ++ (stop_d_6_5 ++ stop_d_6_6))) ++ (((stop_d_6_7 ++ stop_d_6_8) ++ (stop_d_6_9 ++ stop_d_6_10)) ++ ((stop_d_6_11 ++ stop_d_6_12) ++ (stop_d_6_13 ++ stop_d_6_14)))) ++ ((((stop_d_6_15 ++ stop_d_6_16) ++ (stop_d_6_17 ++ stop_d_6_18)) ++ ((stop_d_6_19 ++ stop_d_6_20) ++ (stop_d_6_21 ++ stop_d_6_22))) ++ (((stop_d_6_23 ++ stop_d_6_24) ++ (stop_d_6_25 ++ stop_d_6_26)) ++ ((stop_d_6_27 ++ stop_d_6_28) ++ (stop_d_6_29 ++ stop_d_6_30)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_0 (LevelN_append stop_l_6_1 stop_l_6_2)) (LevelN_append (LevelN_append stop_l_6_3 stop_l_6_4) (LevelN_append stop_l_6_5 stop_l_6_6))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_7 stop_l_6_8) (LevelN_append stop_l_6_9 stop_l_6_10)) (LevelN_append (LevelN_append stop_l_6_11 stop_l_6_12) (LevelN_append stop_l_6_13 stop_l_6_14)))) (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_6_15 stop_l_6_16) (LevelN_append stop_l_6_17 stop_l_6_18)) (LevelN_append (LevelN_append stop_l_6_19 stop_l_6_20) (LevelN_append stop_l_6_21 stop_l_6_22))) (LevelN_append (LevelN_append (LevelN_append stop_l_6_23 stop_l_6_24) (LevelN_append stop_l_6_25 stop_l_6_26)) (LevelN_append (LevelN_append stop_l_6_27 stop_l_6_28) (LevelN_append stop_l_6_29 stop_l_6_30)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 283 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_0 : List (List Nat) := [[w17,w18,w0,w72,w1,w3,w5,w4],[w17,w0,w72,w1,w14,w3,w5,w4],[w20,w17,w0,w72,w1,w3,w5,w4],[w9,w17,w0,w72,w1,w3,w5,w4],[w17,w0,w72,w1,w3,w5,w110,w4],[w192,w17,w0,w72,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 36 [8932050938969989343,15055627014135922959,17655523078070076812,35911]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_1 : List (List Nat) := [[w17,w0,w72,w1,w3,w5,w134,w4],[w190,w17,w0,w72,w1,w3,w5,w4],[w135,w17,w0,w72,w1,w3,w5],[w17,w107,w0,w1,w5,w4],[w17,w94,w0,w1,w14,w3,w5,w4],[w9,w17,w94,w0,w1,w3,w5,w4],[w17,w94,w0,w1,w3,w5,w110,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 84 [5452158297187415218,4468983763011764565,6188043491707212116,1094989544754796000,16077293289781874487,16163715922441401616,14875164516524548179,255722178040832761,3712358559968867599,908]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_2 : List (List Nat) := [[w17,w94,w0,w1,w3,w5,w134,w4],[w190,w17,w94,w0,w1,w3,w5,w4],[w135,w17,w94,w0,w1,w3,w5],[w9,w17,w0,w250,w3,w5,w4],[w17,w416,w0,w1,w3,w5,w4],[w242,w17,w0,w1,w3,w5,w4],[w17,w0,w243,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_2 : LevelN true stop_T 7 stop_d_7_2 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 187 [16082693685337276752,1091018222903884336,5827746223232132286,14203796897685132256,13927599968648954456,5836224298813032648,3481315579733946828,3521865715244028213,3544388991248786945,3459139470103798547,1068289140234258016,1217412332199015760,17358286338571261775,2334553667363071348,657259808235342667]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_3 : List (List Nat) := [[w244,w17,w0,w1,w3,w5,w4],[w17,w191,w0,w1,w5,w4],[w17,w136,w0,w14,w3,w5,w4],[w17,w136,w0,w1,w3,w5,w110,w4],[w192,w17,w136,w0,w1,w3,w5,w4],[w135,w17,w136,w0,w1,w3,w5],[w17,w18,w0,w14,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_3 : LevelN true stop_T 7 stop_d_7_3 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 174 [7353818751339529040,3833410058070569776,4747731899490979843,18304036642234626275,3743352624795214860,377741498013585631,17365898678598832398,1244141606820212596,135390067448747059,14415834069862649637,17456325529866596680,361701315224685363,6980615661512113669,10088134794833682528,16383141738585091980,4753265591004945]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_4 : List (List Nat) := [[w417,w0,w1,w3,w5,w4],[w17,w0,w1,w3,w41,w4],[w17,w0,w1,w193,w3,w5],[w20,w9,w17,w0,w3,w5,w4],[w17,w0,w1,w3,w42,w4],[w17,w0,w194,w1,w3,w5],[w17,w0,w61,w3,w5,w4],[w16,w17,w0,w3,w5,w4],[w17,w0,w1,w3,w26,w4],[w17,w11,w0,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_4 : LevelN true stop_T 7 stop_d_7_4 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 315 [5777647932851685093,2184774815835885582,1094812666748098017,14132540950953725425,1858231966726622713,16086680929488161582,7931370089849040960,77426569768132915,85909104405710590,3405651510464471390,3755508816828125427,4482710872534369043,2256881743800962545,16131187231685873992,13093288709239330080,1719774551771005156,12772561778802799793,1244219776006041108,936190946654752996,1005359206143901972,16149368267371053372,1374475301747875866,4698626730173011424,503844606698397187,16212252789249884659,3593991461163491396,5410429403047928651,5426279065613348865,13177810981949071328,12915765390681850101,1090857572631093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_5 : List (List Nat) := [[w17,w0,w1,w3,w70,w4],[w17,w0,w58,w1,w6,w5],[w17,w0,w1,w6,w8,w4],[w2,w0,w1,w3,w245,w4],[w2,w251,w0,w1,w6,w5],[w57,w2,w18,w0,w3,w5,w4],[w57,w2,w0,w3,w5,w4],[w2,w18,w0,w14,w6,w5,w4],[w2,w18,w0,w1,w3,w26,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_5 : LevelN true stop_T 7 stop_d_7_5 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 281 [8463903576047584,1116330857717648897,135390631995461129,10444249978604950046,9080840068248184800,2171263589430267394,16150436158766064096,720015191142621216,13105496129328399123,1152375114134801172,1085344893045260289,16146526380199449374,4072240202731494929,3581236013905851272,4072200243502790712,8899147822582051256,13097461924536486415,13100047385620492720,3581262185583330759,13596850724662379291,3709570929521848497,12988120616827670753,5977142232450216249,16364703383666504113,229704794651364530,56839380874003]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_6 : List (List Nat) := [[w2,w18,w11,w0,w1,w6,w5],[w7,w18,w0,w1,w6,w5,w4],[w2,w18,w0,w1,w6,w24,w5,w4],[w29,w2,w18,w0,w1,w6,w5,w4],[w2,w18,w0,w1,w6,w8,w4],[w252,w0,w1,w6,w5,w4],[w16,w2,w11,w0,w14,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_6 : LevelN true stop_T 7 stop_d_7_6 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 198 [3459822182012487174,3869439941903844622,4260207556779322930,17535906386971668750,4556235924853284706,13905724780230656949,4285005780575740127,12885361737500700731,8151236409106119459,8591673972684354487,13904370997566323515,14780744654978407439,4085362111793837310,441442861987724623,17622830846760685318,13524713515527847794,17450234841449345307,1526441185395129316,13526350081365834673,18306674795223576859,80503909721956614,1009261519143297326,161565981806696]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_7 : List (List Nat) := [[w16,w2,w0,w14,w3,w5,w4],[w2,w11,w0,w1,w14,w3,w26,w4],[w2,w11,w0,w1,w14,w6,w5],[w2,w195,w0,w14,w3,w5,w4],[w2,w21,w0,w14,w3,w5,w4],[w23,w2,w0,w14,w6,w5],[w2,w0,w1,w3,w246,w4],[w2,w0,w1,w253,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_7 : LevelN true stop_T 7 stop_d_7_7 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 225 [434058822673117489,459417825720371969,6998399313410982369,438683113661935376,10588492224658342150,13944253581714846961,1179841883970547988,1234023685960962865,9812834242642698738,16364703431664894435,3680356987334373394,1373933309938234139,1373932906177753315,997252516233022769,3549647546263367579,1328436627683668891,1288062581326274574,16147085680467894302,2167041012975669503,6851910302911451872,32257]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_8 : List (List Nat) := [[w7,w0,w1,w14,w6,w5,w4],[w2,w78,w0,w1,w14,w6,w5,w4],[w2,w0,w1,w14,w6,w24,w5,w4],[w62,w2,w0,w1,w14,w6,w5,w4],[w29,w2,w0,w1,w14,w6,w5,w4],[w125,w2,w0,w14,w6,w5,w4],[w2,w0,w1,w14,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_8 : LevelN true stop_T 7 stop_d_7_8 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 216 [13400240722082312951,15552633718315360013,14050174703610827260,11177505154668591423,8214689838178433463,6880707492793288487,14082546054079301491,8002267550127950868,2306441283579978740,1208494340075548939,5485419810490703622,2315048104170490353,7016943794601079620,6226620542851862,7016856206990905345,3890317390896959584,17418531467932290124,2806272099095798241,4822784452665345,21411382382567954]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_9 : List (List Nat) := [[w9,w2,w0,w3,w41,w4],[w2,w11,w0,w1,w3,w41,w4],[w63,w2,w0,w1,w3,w41,w4],[w2,w0,w1,w6,w41,w4],[w2,w0,w1,w193,w6,w5],[w9,w57,w2,w0,w3,w5,w4],[w20,w9,w2,w0,w3,w42,w4],[w20,w9,w2,w11,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_9 : LevelN true stop_T 7 stop_d_7_9 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 305 [800263600068135880,3713992907147181240,800263093035238252,13561390419064697099,4555452809194717023,800456676137176638,16082691891110555727,3567945035367625760,5409722222727487251,2175588535617397043,4039227729837749019,1004552870883440696,9508216115773366213,15047021002968061155,3536227177952498112,3854859588512715537,3710424116368453937,1374462012596232673,16145932511628033537,135440063310934322,16743404609559462238,9829097083565617584,8900107046398357371,9531236120541039935,15273871173473566916,4925825340181218440,16424924933358029896,1963061126833050595,3347699]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_10 : List (List Nat) := [[w20,w9,w63,w2,w3,w5,w4],[w20,w9,w2,w0,w6,w5,w4],[w20,w16,w2,w0,w3,w5,w4],[w20,w2,w11,w0,w1,w6,w5],[w20,w7,w0,w1,w6,w5,w4],[w20,w2,w0,w1,w6,w24,w5,w4],[w20,w29,w2,w0,w1,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_10 : LevelN true stop_T 7 stop_d_7_10 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 211 [1045648700475499395,3764801356432159619,3545249774967010211,3553091823583707924,6919291627218499059,12768643862957023283,3581260767974929167,232272956655612495,4480821251975220784,2661959639248927011,3392601600072692491,13188678190661309233,3420237656685479795,8029926185830066047,8318394202391179479,3410616072594749389,8775114819110907504,942360777581219598,2702094849587477663,364832181250]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_11 : List (List Nat) := [[w20,w2,w0,w1,w6,w8,w4],[w2,w11,w0,w1,w3,w42,w4],[w63,w2,w0,w1,w3,w42,w4],[w2,w0,w1,w6,w42,w4],[w2,w0,w1,w3,w418,w4],[w2,w0,w194,w1,w6,w5],[w9,w2,w11,w0,w61,w3,w5,w4],[w9,w2,w11,w0,w1,w3,w26,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_11 : LevelN true stop_T 7 stop_d_7_11 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 236 [2382441591033913350,4752160809337102,1496541357507928639,17501353272753479454,17709597253402628489,4689455397413540365,868259105038109039,10355951290825145261,6666534022041571598,13293360321802438088,14128047417345492103,5228924481028616640,14452296983969383441,13744622925121129969,6906819857640133701,6865102874808936954,1446008703882772761,10034683985393987905,2197879629967081796,13293322115639390688,2162872688990740612,4963000603101629937,4468100167964166335,1276193374035089137,12709742955705]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_12 : List (List Nat) := [[w9,w2,w0,w1,w3,w26,w4],[w9,w2,w11,w0,w1,w6,w5],[w9,w2,w254,w0,w3,w5,w4],[w9,w2,w21,w0,w3,w5,w4],[w9,w2,w21,w3,w5,w4],[w23,w9,w2,w0,w6,w5],[w9,w7,w0,w1,w6,w5,w4],[w9,w2,w78,w0,w1,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_12 : LevelN true stop_T 7 stop_d_7_12 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 358 [1013879876355186694,12181656669105384523,3732299998997277869,1585380072855923885,5287044826617885486,6863802078222743844,14480422517154188875,9154394514508721484,15744385099253865176,9359354255669461898,14070425093803311331,15636413119735741644,2175590133484597987,12974327248319804187,14070147114852237745,10055160398153989324,3581281115666628529,1289149977834009371,4844605774403177243,4867248685172593691,17596482125252805380,1459097219218767813,3751749255091327460,14199760311509389292,9167694215424103934,1135367456279493692,2571620513814396287,4298389885410097934,10304301172201103931,17861204667015283646,4572197543097358093,18046978824493649776,6891556618370906822,13679639697343506429,4684638199777579955,272714440591]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_13 : List (List Nat) := [[w9,w2,w0,w1,w6,w24,w5,w4],[w62,w9,w2,w0,w1,w6,w5,w4],[w9,w29,w2,w0,w1,w6,w5,w4],[w9,w2,w0,w6,w55,w5,w4],[w9,w2,w0,w1,w6,w8,w4],[w16,w2,w0,w61,w3,w5,w4],[w2,w11,w0,w1,w61,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_13 : LevelN true stop_T 7 stop_d_7_13 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 210 [13893325756467126274,1781758640047213310,16857268297369711471,8642443015384199218,9202818665659240482,18297253244507756,10949149964843486634,1243858942068629825,13475369025715396614,1040858441913000635,16138400706530960059,16085448844431457936,17399077780990000784,3096994039869389735,3594125371991023377,16169662097729127304,17573078821014614326,17374325915787780121,3544338133950926873,2162257090028059487,8466]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_14 : List (List Nat) := [[w2,w0,w61,w3,w26,w4],[w2,w11,w0,w61,w3,w5,w137],[w2,w11,w0,w61,w6,w5],[w2,w0,w61,w6,w5,w4],[w16,w2,w0,w1,w3,w26,w4],[w16,w2,w11,w0,w1,w6,w5],[w16,w2,w0,w3,w26,w4],[w16,w2,w11,w0,w3,w5,w137],[w16,w2,w11,w0,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_14 : LevelN true stop_T 7 stop_d_7_14 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 236 [16198094567799546592,129228581784242993,3460468784459272078,7928092392999149696,7928797262107500038,16192115298714111820,135422454294175539,3593893475017164430,2162256883818037553,4468638539055209985,487377167526218514,17573183145293868062,12843706765821599850,16148203050091020869,4120582282235540950,17527447415124409860,15475528768772336770,16143420328885550597,216281498588817912,1869803514884715310,10323890946185965360,188972642626633216,644961649033083934,992]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_15 : List (List Nat) := [[w16,w2,w0,w1,w6,w5],[w16,w2,w21,w0,w3,w5,w4],[w16,w2,w0,w6,w5,w4],[w16,w2,w0,w6,w5],[w2,w11,w0,w1,w3,w26,w137],[w2,w11,w0,w189,w1,w3,w26,w4],[w132,w2,w11,w0,w1,w3,w26,w4],[w2,w11,w0,w1,w6,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_15 : LevelN true stop_T 7 stop_d_7_15 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 271 [4774344007345070086,459473132876153090,472016909790742112,17313003489134199814,17365915140298035100,18164178111971738812,3750990498329591744,459400360775147620,229959640884968243,3593928753612010259,4629946794533323585,2166184006674030560,5467440595009225203,2951252986254721088,434311833609083632,17295518750218423280,18184794207348187100,440796272098211280,7197012733088423984,2957931567733935280,473404729201800080,16167065875883166462,4053021403029400305,12618533332183813007,1091167008961980]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_16 : List (List Nat) := [[w2,w0,w1,w6,w26,w4],[w2,w0,w1,w6,w26],[w95,w2,w11,w0,w1,w3,w5],[w95,w2,w0,w1,w3,w5],[w2,w11,w0,w1,w196,w5],[w7,w11,w0,w1,w6,w5],[w2,w11,w0,w1,w6,w24,w5],[w2,w11,w1,w6,w24,w5],[w62,w2,w11,w0,w1,w6,w5],[w62,w2,w11,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_16 : LevelN true stop_T 7 stop_d_7_16 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 362 [4680612315252408288,1009438205508240147,16149540319237877851,25630422966404528,16148234738434704902,14180461962445004272,16995476479195269364,16954938318775912939,14249634445625674987,17582172757666029623,7600669813852332154,12710850860549355008,16068949437508180791,3485905485353061265,12710856035722987576,16163542072113004935,12817389138664241213,10156989491963789703,16075868116485016239,17307214604071208849,10311257626493518073,1797514657013891105,1121923080405393807,17356912410577776542,12619362073953816476,49278986934677517,3463870775220510768,144957443208765952,16149384759314080382,3544579541762596962,14919866249104207924,18226646043677236730,16149961624206570240,2531935612311843376,135696218988884000,62]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_17 : List (List Nat) := [[w2,w11,w0,w1,w6,w55,w5],[w125,w2,w11,w0,w1,w6,w5],[w2,w11,w0,w1,w6,w8],[w419,w0,w1,w196,w5,w4],[w2,w0,w1,w3,w122,w4],[w2,w0,w86,w1,w6,w5],[w420,w0,w1,w255,w5,w4],[w63,w95,w2,w0,w1,w3,w5],[w54,w7,w0,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_17 : LevelN true stop_T 7 stop_d_7_17 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 367 [161573649929597920,117620419065606414,16082970036638057666,135671084268651169,2158070854557500974,157065107212350010,17296797706385114126,10511127743331959905,13473872119137699343,18311463400904599264,11664079889241898804,3362468187282948,2306061864557346313,16150154699849212128,1289360865172135456,2585500815901543198,1306854829587119634,2387209210997641761,2382987114261190834,1519143633211540754,2672193815347277509,2493338268406571265,2171032241007403487,2382986369018421537,3144039266672255262,16637198728159250,161568952184528957,3315702667514339854,2467412958037345027,2472723422836990431,2473079888121290533,16100643674352393712,2329770245700124849,2322581128697000415,2810494665195515918,248509476249630]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_18 : List (List Nat) := [[w54,w2,w78,w0,w1,w6,w5],[w54,w29,w2,w0,w1,w6,w5],[w54,w2,w0,w1,w6,w8],[w109,w2,w0,w1,w6,w5],[w2,w0,w58,w1,w6,w70],[w2,w0,w1,w6,w70,w4],[w2,w0,w1,w6,w70],[w7,w0,w58,w1,w6,w5],[w2,w0,w58,w1,w6,w24,w5],[w62,w2,w0,w58,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_18 : LevelN true stop_T 7 stop_d_7_18 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 397 [259552858042205024,76564827260768479,16155010022166627392,12258219844213338146,2441021436083577346,216203507775176795,16081827466469049870,2307538482021411745,172437695478300704,2170772454003945990,5984727553584267808,1238792272654373169,16211285133217891846,1238792289100963312,76582166047956464,864129347470033377,8463903576031489,720015057345412609,16149372867321114847,2383494987416346129,6917812418190052866,1009282263338213472,13764145329344131551,4688178079236562419,18304827636092771856,16738119008247563,16095317451537625567,17645344261966669280,3316687857646525965,256527117752215410,2158315375328091998,2311012921980878955,16285051514859160511,1297603207560048129,1009372625180426818,1091450476563971]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_19 : List (List Nat) := [[w2,w0,w58,w6,w55,w5],[w125,w2,w0,w58,w6,w5],[w2,w0,w58,w1,w6,w8],[w2,w21,w0,w1,w3,w39,w4],[w2,w0,w1,w3,w39,w4],[w2,w21,w0,w1,w6,w5],[w421,w0,w1,w256,w5,w4],[w23,w7,w0,w1,w6,w5],[w23,w2,w78,w0,w1,w6,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_19 : LevelN true stop_T 7 stop_d_7_19 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 374 [16150999383781960928,135779653492400165,135680825820840526,197980288550114558,2511634141883863483,16175846705660342751,13813066933669604279,18101034613607177012,13034299343393993631,873121200927349503,1029935954488766691,5418743272447875867,3581444721434366811,13813071268174672667,5409721542345691569,2026045606767315739,17531162375629826867,1528227764035214093,17703895680001373509,17366818262745426973,2531648334642234353,18352381646586757599,4548376384496671773,2157842300455405044,1234305440332587836,431792657184714978,4468100855119224459,3089508789861277757,2675796519287528946,2675790060439388639,17800690690833899266,382995212968959005,8804383005423181298,3225104003059507003,17357437985893523486,13969888280215346205,1153851704868864830,3611893163717050369,188430]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_20 : List (List Nat) := [[w23,w29,w2,w0,w1,w6,w5],[w23,w2,w0,w1,w6,w8],[w7,w0,w46,w1,w6,w5,w4],[w7,w25,w0,w1,w6,w5,w4],[w7,w0,w1,w30,w6,w5,w4],[w7,w0,w30,w6,w5,w4],[w7,w15,w0,w1,w6,w5,w4],[w7,w15,w0,w6,w5,w4],[w7,w0,w1,w6,w51,w4],[w7,w0,w1,w24,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_20 : LevelN true stop_T 7 stop_d_7_20 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 497 [270742807185055490,2162854829918134304,18213083688040662450,6926642742890889139,463343959387534306,12744905608458012166,1995664192379674411,2170772415326130799,59073590190015008,16072793669421289951,8591476802537259473,3252126837388472379,16069422508807160365,4403940426507092689,945175442944296127,15122907172432584176,13219102890152377862,15191237487144066819,16068879729074233378,15122823261642950609,16113067960781631496,17811189935275641553,8598494100514192669,18289645267363692175,2163705902803250461,11249411816132671403,8205601892152248064,16172955114598236192,16138383156573969908,16275727707692036321,1084791236711878146,16172672600239104171,703088336968317616,17789304418616794910,17798326815628988173,16085686949043551517,2337614970158822881,2322483027771204064,9087687592282092464,12817400798735514368,266240604157910518,16275919021944783327,16194132755485498891,4311930535093804530,16069087690682589663,12952037928054163681,16275743017705348614,16171137594521488911,17428767769538272753,1009370357519314432,1134701438898861647,3255289926536601072,16072787083107631567,2085961375989760753,6481473576898523616,16072415642506286816,17306803398311348177,2590096657460723229,17477045332816813856,16288957791639191505,2823229204572581633,279787100652302366,144363737848142594]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_21 : List (List Nat) := [[w29,w7,w0,w1,w5,w4],[w7,w0,w1,w55,w5,w4],[w257,w7,w0,w1,w5,w4],[w7,w0,w1,w6,w8,w4],[w7,w0,w1,w8,w4],[w2,w0,w422,w6,w5,w4],[w423,w2,w0,w6,w5,w4],[w2,w0,w1,w6,w247,w4],[w2,w78,w0,w1,w24,w5,w4],[w108,w0,w1,w6,w5,w4],[w163,w0,w1,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_21 : LevelN true stop_T 7 stop_d_7_21 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 378 [17428698827375781344,17676561420496076292,16151017530306982582,4543555814947822577,17356606936864202242,635534225639939587,2734211815471804535,17802148930934398752,2806269432235503218,16293461476446695454,12691212057104746241,17717196179128716845,17428773190907232029,2162421758585011720,16172673041584058887,17748420070874226703,148071778621402994,2315378119543758850,1009384668740575744,2157307723729864271,16070217722505326765,2160023436634487777,4568046741306269615,3166557457387304438,11467001508228177394,17361128014526668548,165824004741866040,1374445601326761551,16225907735843123680,3765939482264673793,3494758409400369632,11520289074340471645,2588217253173611568,6623646453825122784,16169295864740032992,17518457132022816817,217032613094875383,5403368780150540286,2171544406444614112,986411326960050656,1009369459544421166,16149383659833533219,3760840737]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_22 : List (List Nat) := [[w62,w29,w2,w0,w1,w5,w4],[w2,w0,w1,w6,w124,w4],[w2,w0,w1,w424,w6,w5,w4],[w425,w2,w0,w1,w6,w5,w4],[w2,w0,w1,w6,w426,w4],[w427,w0,w1,w6,w5,w4],[w2,w428,w0,w1,w6,w5,w4],[w67,w2,w0,w1,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_22 : LevelN true stop_T 7 stop_d_7_22 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 250 [224623757601398531,2161411380835967024,409629982176305231,3316252277801165342,11386702810049145691,4963042028706455787,13741078415824593184,3810118815942041646,224619499731419697,2162572464578833925,13092492161856306691,2455638292042202814,2166442390798221792,2171544406444614112,2332971122869412320,3616445481474866738,2531921499097595954,6919256573850357987,12932464895852834,1165855416905508274,1234671422258618880,1374467550736866]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_23 : List (List Nat) := [[w429,w0,w1,w6,w5,w4],[w2,w0,w133,w1,w6,w5,w4],[w2,w430,w0,w1,w6,w5,w4],[w2,w0,w248,w1,w6,w5,w4],[w2,w431,w0,w1,w6,w5,w4],[w2,w0,w1,w6,w249,w4],[w164,w0,w1,w6,w8,w4],[w2,w43,w0,w1,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_23 : LevelN true stop_T 7 stop_d_7_23 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 273 [2162260182563839968,16288959161433981410,434049818491493889,3531448958102815714,3459330621080347136,16366650619968357682,12840610402298696449,1022320642437030709,16150807329846125348,85006619259117047,80504115945280035,1379137230727093765,3532232910162702816,16135837942349312736,135422457224759537,16145932503292444958,17717271848820662297,2441035612191551332,2440984133172846622,2332971122751971552,12962132812863909362,3310515359345290747,3310183139625646944,16285174779577762432,18015206800256675314,81976093]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7_24 : List (List Nat) := [[w33,w2,w0,w1,w6,w8,w4],[w2,w0,w93,w1,w6,w8,w4],[w75,w2,w0,w1,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_24 : LevelN true stop_T 7 stop_d_7_24 := levelStep_fast (nl := 283) (nx := stop_x_6) (decHints stop_P 127 [153328072159027206,793441804852134623,16343314501194347040,17458799825884556787,68929393765044269,16081794476758402594,13527489798177959409,1019398873311736396,16285221990634160672,206908298881055506,148656180226613023,17428686737495822818,13774825567457058350,153542543011810848]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_7 : List (List Nat) := ((((stop_d_7_0 ++ (stop_d_7_1 ++ stop_d_7_2)) ++ (stop_d_7_3 ++ (stop_d_7_4 ++ stop_d_7_5))) ++ ((stop_d_7_6 ++ (stop_d_7_7 ++ stop_d_7_8)) ++ (stop_d_7_9 ++ (stop_d_7_10 ++ stop_d_7_11)))) ++ (((stop_d_7_12 ++ (stop_d_7_13 ++ stop_d_7_14)) ++ (stop_d_7_15 ++ (stop_d_7_16 ++ stop_d_7_17))) ++ ((stop_d_7_18 ++ (stop_d_7_19 ++ stop_d_7_20)) ++ ((stop_d_7_21 ++ stop_d_7_22) ++ (stop_d_7_23 ++ stop_d_7_24)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append stop_l_7_0 (LevelN_append stop_l_7_1 stop_l_7_2)) (LevelN_append stop_l_7_3 (LevelN_append stop_l_7_4 stop_l_7_5))) (LevelN_append (LevelN_append stop_l_7_6 (LevelN_append stop_l_7_7 stop_l_7_8)) (LevelN_append stop_l_7_9 (LevelN_append stop_l_7_10 stop_l_7_11)))) (LevelN_append (LevelN_append (LevelN_append stop_l_7_12 (LevelN_append stop_l_7_13 stop_l_7_14)) (LevelN_append stop_l_7_15 (LevelN_append stop_l_7_16 stop_l_7_17))) (LevelN_append (LevelN_append stop_l_7_18 (LevelN_append stop_l_7_19 stop_l_7_20)) (LevelN_append (LevelN_append stop_l_7_21 stop_l_7_22) (LevelN_append stop_l_7_23 stop_l_7_24)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 201 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_0 : List (List Nat) := [[w17,w0,w72,w1,w3,w5,w4],[w17,w94,w0,w1,w3,w5,w4],[w17,w0,w1,w250,w3,w5,w4],[w17,w136,w0,w1,w3,w5,w4],[w17,w18,w0,w1,w3,w5,w4],[w17,w0,w1,w14,w3,w5,w4],[w20,w17,w0,w1,w3,w5,w4],[w9,w17,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_0 : LevelN true stop_T 8 stop_d_8_0 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 756 [3171947022542449664,1084810402745831648,10089858053385998577,4972067449461667919,5931242796606623973,7353817324607331086,23935028641724608,17077901596861728262,372675892911014117,6126308387375464533,7304843359541342432,3870091341061973723,3607154625472365141,39462843227439887,10734346805914427443,5827746292675326092,72145899420136752,361700902807023184,15196822951370613077,16164836062953235983,632968059836964450,1031975233707181392,5791735636495959377,3170785994791211232,16153287064408839429,1032466906165039184,362097449947236623,16501225204132765455,13863773180158623745,16573340124962595064,6125050026441608193,1031413239019233504,1221411202002011120,15979043878713178047,8934032373994026943,3909178232656940097,5981661303255740486,15939436660181238611,4702289159932592371,3765502959825400801,1113792149545227331,1157459386966177021,14361788933107437868,2000409247261981129,18307670976514560497,1310004401910714378,6003584030549021968,100030282481275649,257283606466060579,2518569853490795795,11241562952386486495,13559803882361642908,4162342215457300785,3696913470543769905,311966650640445665,4760382073667993825,4685030321390024116,8142067251923931541,8017555429061099119,17857191977200506846,1305777882681590246,1447863099982732669,4675089893550199873,1459470025761820993,8196417]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_1 : List (List Nat) := [[w17,w11,w0,w1,w3,w5,w4],[w63,w17,w0,w1,w3,w5,w4],[w17,w0,w58,w1,w3,w5,w4],[w197,w17,w0,w1,w3,w5,w4],[w17,w0,w1,w6,w5,w4],[w9,w2,w18,w0,w3,w5,w4],[w2,w251,w0,w1,w3,w5,w4],[w432,w2,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_1 : LevelN true stop_T 8 stop_d_8_1 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 411 [2163204542031790048,2441181851350511860,2547684853475905033,17861434460703482000,16145651345042759761,647957655636729920,10583497998906442515,697505016777351904,2440984052119966718,3393990440751464977,72639394075516423,1010141129251110814,10367322489068998660,80504115945283088,16148465785564631598,12745458457458528337,2451103106101216525,42033363201776416,42034600147492898,402238578075153650,812948405554273417,9546369501117919672,13309759263510901811,14390636572317364657,1959544173837431621,1959984218822146947,10023740765365612979,16159821134625457179,17634372776364085519,16159780838939156676,17933366795491867441,5827729249979588820,18303207249031479520,2164041407822791433,927813955739528708]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_2 : List (List Nat) := [[w2,w18,w0,w14,w3,w5,w4],[w2,w18,w11,w0,w1,w3,w5,w4],[w63,w2,w18,w0,w1,w3,w5,w4],[w2,w18,w0,w1,w6,w5,w4],[w252,w0,w1,w3,w5,w4],[w2,w11,w0,w1,w14,w3,w5,w4],[w63,w2,w0,w1,w14,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_2 : LevelN true stop_T 8 stop_d_8_2 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 542 [6667591739035039875,8866192502454705163,2286759594895826123,1961193441911640369,1374504756826354099,16394091221379925123,3569024070310801601,3562078044272950147,17511690880685224371,3674952902531861627,3487479420426605369,9359324672118760283,14642076713786553099,16083217265626136143,4049707977906468288,3581350729554660920,17478715370789287992,9476425052500225037,4631492862272537392,4689442121669619766,16135334297045360620,4750234439018279824,3620947856505193268,17312717965719908418,3537279555037516756,3895401812193129537,4891262427447377713,17393174711997895731,13862344859513828448,12745235335782345730,13529059760350989312,13598830444094206224,1783492784642132172,4540701809732290753,8427853985490865673,716090346888974172,428303725530845343,17847940197359678484,1374591946615206241,6931903164360166932,2238463850844328454,9332318820596744478,9441802679116308355,7027788584116030601,4049035960032190568,3709702965058580712,4048745444014753376,49417]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_3 : List (List Nat) := [[w23,w2,w0,w14,w3,w5,w4],[w2,w0,w1,w253,w3,w5,w4],[w2,w0,w1,w14,w6,w5,w4],[w2,w0,w1,w3,w41,w4],[w2,w0,w1,w193,w3,w5,w4],[w20,w9,w2,w0,w3,w5,w4],[w20,w2,w11,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_3 : LevelN true stop_T 8 stop_d_8_3 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 479 [16258822462829048083,1238792337062302000,13308344448363318211,3549084116568813752,495710630614971275,1385770651299676467,199531388247028510,16230415609177956830,5621900466089627649,2162412949490106849,15051052907345993874,99362707260445152,8038392274352968689,17464882335426297361,16267838453057774019,1301560161098380283,1824262488414294574,5426292957211980048,813756326583487420,5410147724866309099,12757308765334409660,13020201105593415152,2211561291335823124,16938396573586115454,3547744764302582027,16146270246079368705,8466103438270481,391670239894552065,14054388153015384174,16071960702720623669,4841571568972069568,12806004806717834051,13897962825969270977,12803933592022692746,14251559436696989873,9447199288778801979,1980181893822542723,12732154663362304971,3716366908564837175,17380242396622815285,17510052058484585270,1746888344761795085,12768579268810830131,16362690088354779964,13944959409]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_4 : List (List Nat) := [[w20,w63,w2,w0,w1,w3,w5,w4],[w20,w2,w0,w1,w6,w5,w4],[w9,w2,w0,w1,w3,w42,w4],[w2,w0,w1,w3,w42,w4],[w433,w2,w0,w1,w3,w5,w4],[w2,w0,w194,w1,w3,w5,w4],[w9,w2,w11,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_4 : LevelN true stop_T 8 stop_d_8_4 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 465 [3487483818573587507,4036123119158849299,9476447969192971832,3331626746361278691,6990432579434513656,2522335890996335635,1370099300801310945,3517543679324803989,1383697338515640801,9166372466454552881,9084626035432042806,3535521289138725171,13097748397337088305,5227285297020843140,5192167271169755916,13097743546571054094,13100891845044519112,4576928824956306887,9549804375443508302,5207563629474120836,14143476224184815176,1005627058387422272,4953032382113336153,5120017425547452235,16090030582233189229,10046770717097391504,4706256436441345419,13021230932948157428,6876305361578171983,16162087277946254407,2162377957283463191,9777842687609659538,2665576930691909755,293085841042833519,8656317271896350,13321819170539916804,301180292268428804,3666317152387870574,10539572073475368451,16133852982081749808,828995762972711312,5727361618395598408,9870618994687933619,15569378059449471763,75277701821258]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_5 : List (List Nat) := [[w9,w63,w2,w0,w1,w3,w5,w4],[w9,w2,w0,w3,w5,w4,w258],[w23,w9,w2,w0,w3,w5,w4],[w9,w2,w0,w1,w6,w5,w4],[w2,w11,w0,w1,w61,w3,w5,w4],[w2,w11,w0,w61,w3,w5,w4],[w2,w0,w61,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_5 : LevelN true stop_T 8 stop_d_8_5 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 541 [6919218449681186824,9241240784540283784,9639955567501940664,901990414250207324,13889317338005340360,1218359490223768389,9302264504614336440,9242284204195349636,831911438967145284,3595054770181419275,5705559592037528643,4842567841797587764,17380570820430279454,307260658514412296,1437830545022399555,1459079642316289359,4687755860332592707,10033119207836828420,12917505998888874302,13308451570727488312,3534836666928247832,2179990039327695891,8499898067565298240,4922879974174769476,1008469388693340912,1008121183016654041,1004732615495773401,17357187703724174553,1828345976634077525,17369892381721193837,4702061574177768614,1647648329481712705,7928254078151865453,4686662905496068198,17515343448801743840,6773943177243202322,16171547657404162322,13393876791437824079,1009598922980620284,3661671902357943059,10344207461842116353,794323166062603787,846683352970690736,1181632712720858894,2166343571236572107,12745407880193114384,4352]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_6 : List (List Nat) := [[w16,w2,w11,w0,w1,w3,w5,w4],[w16,w2,w11,w0,w3,w5,w4],[w16,w2,w0,w1,w3,w5,w4],[w16,w2,w0,w3,w5,w4],[w2,w11,w0,w1,w3,w26,w4],[w2,w0,w1,w3,w26,w4],[w63,w2,w11,w0,w1,w3,w5],[w2,w11,w0,w1,w3,w5,w137]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_6 : LevelN true stop_T 8 stop_d_8_6 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 487 [6567339195899056608,7929254624318382116,11813787325829193565,4467728360428930115,11813798386699468975,1143924150981746740,16118911415885619265,684266283466968581,1612816872112816030,1153456064978370837,366216545823902530,10019953230439538784,16433076489985503456,1181636686074896144,8550764775603195,4702040564325921089,4615502735484149984,17583729013392740416,306521094402498757,6946187663396308486,12710859157587738368,434034706409182687,418937023012908893,9208486872884437060,691267942538485255,6571279849336468238,6583075143480111251,434155418341474991,7908567279450719750,18239312411735556192,13673040659950062564,14629486017198986420,6944556933383408459,15856541036918144448,18305162350980084912,4049264395440490772,6775838322707865096,16157241937689445894,10403480091851820528,3317322516442645843,8039153180640894811,2164041401472923707,6944694904119865446,12913994278589888768,7]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_7 : List (List Nat) := [[w2,w11,w0,w1,w6,w5,w4],[w2,w11,w0,w1,w6,w5],[w434,w0,w1,w3,w5,w4],[w2,w0,w435,w1,w3,w5,w4],[w2,w0,w1,w196,w5,w4],[w436,w0,w1,w3,w5,w4],[w2,w0,w86,w1,w3,w5,w4],[w2,w0,w1,w255,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_7 : LevelN true stop_T 8 stop_d_8_7 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 597 [5905591620055646176,12628621983766938880,16182029458979134977,649140340250652976,652461268654919824,434041277597203977,497631129953497094,833141730248288518,15780815393970974895,1134868451353952432,8066789293617433052,10397403614840860423,15893303083892595932,364168163096267228,15928652302681179397,293095775280320592,23927964414524733,4395606703679225149,6363679770853049296,13048481736412390860,1031696298978882856,13008674463867307137,1217525859385246344,1333313438709327488,2889097104864058960,6134225198052286033,16069016135938148818,11315820119399990944,2315417630708467968,2450122421521505115,649083496744227104,22606304012208398,10377706603117727967,2323080070471794912,2323080054428556123,649591731688636945,1611380248003545358,10039239700735071824,16213258709598803339,1236433985565966658,99749898430272786,10525495032175190306,2441268903193732353,6146553171530554961,707237807006228769,15104807101150462109,293095775385197833,2450051665900544034,649083496744227104,5572878]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_8 : List (List Nat) := [[w54,w63,w2,w0,w1,w3,w5],[w54,w2,w0,w1,w6,w5],[w63,w2,w0,w1,w437,w3,w5,w4],[w63,w2,w195,w0,w1,w3,w5,w4],[w2,w195,w0,w1,w3,w5,w4],[w63,w2,w0,w1,w6,w5,w4],[w2,w0,w1,w438,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_8 : LevelN true stop_T 8 stop_d_8_8 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 469 [16183132235446472595,8877220515949918256,1012729580988215776,434087397040189664,1004549669167040006,9441339786784015886,6198650838358319235,5878686312338904469,10777778910424878321,5862174746134765394,14963788058525228884,17449143159688092502,2382987099293201002,3738043630823317262,280206153230451760,88066694726475824,16392543006672227843,3459663779099524609,6944656205902406368,27136706654961760,3314989320526630404,181467021889765862,325369646360638768,1181632171412566118,289925883264763928,16145651336446411790,16072786379380678720,3738061439718261920,148938610612118363,434041071448492318,3175044746881099270,449812340999327216,16145659854183206918,6755982356711009,1764010688840734744,8863117468089849864,16163797295305306498,34639086800101472]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_9 : List (List Nat) := [[w109,w2,w0,w1,w3,w5,w4],[w2,w0,w58,w1,w3,w70,w4],[w2,w0,w1,w3,w70,w4],[w2,w0,w58,w1,w6,w5,w4],[w2,w0,w58,w1,w6,w5],[w439,w0,w1,w3,w5,w4],[w2,w254,w0,w1,w3,w5,w4],[w440,w2,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_9 : LevelN true stop_T 8 stop_d_8_9 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 622 [1373970681026437222,1238791369903177742,6944656590925803522,7269055050043940608,77424520981446752,7353818746255913062,1004408682390232592,16155257392122753358,16221404973715427631,2167604236160941569,6944663740029198352,472048932073963616,1473504873152376838,76837248309813313,434034487133800032,635162581500809101,17645150678912327697,2162256686500339811,16163946897216643346,1235922065933586201,4534250930962690,3102399626992289286,1284915702380949728,261152635666827183,796486264249964753,15099737012192473344,14996442066897662216,5787213828065372920,198246688317375168,14636766121224653070,1234053630107386571,1011343784232899842,6354638793696367881,795759562129168467,4851847203168345269,12696849081457905848,9562069456362627937,1373800403538620466,12955592905882551544,9403992884471214988,3716062474076893569,3904761847725893915,7521864886630172757,5981663537334003715,2356866418429068115,5996920817132286133,4375308852100536377,9779610860460914891,3716168030565380481,36928402]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_10 : List (List Nat) := [[w2,w0,w1,w441,w5,w4],[w442,w0,w1,w3,w5,w4],[w2,w0,w443,w1,w3,w5,w4],[w2,w21,w0,w1,w3,w5,w4],[w2,w0,w1,w256,w5,w4],[w23,w2,w0,w1,w6,w5],[w2,w0,w444,w1,w3,w5,w4],[w2,w445,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_10 : LevelN true stop_T 8 stop_d_8_10 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 717 [49550387493589149,10439502308073868046,5777199894735372564,10759293165870653445,5788542851939959296,1011023889755557968,1243768517829133612,6125558890118331652,23927645598989568,3482699842726383677,6077695891345912664,16203871254877548767,6141031072646126424,2898105407963150403,218445576855172403,2903472350236795752,1764147182548767491,2538103511124030232,7279137371225012153,17673555631322034947,1007804520158939917,6141031072555971998,13784497293084520707,17704265979336437817,10561586756705012700,4873723016889193219,12840240942049870143,1274998310141370933,17445574630259630354,3643897205350833677,17296585216786210083,707238782476253965,12826850152594595984,2382969489383761333,5805386829299451216,13472898259246208261,10777765614332206993,5861910863328370514,12653722924645146452,9652369859096697692,13092660236243079647,3291865387831010341,432457716125271698,4613381512836984838,7352152885202796768,9547632859435206576,9402108777525969285,16163797295308700491,18375073093846624,7352039547678754310,12683832023475840512,4674806807825944064,2188754389009969376,5980824608620159744,9441339776826540115,9331746916036444291,3477025479429456688,3]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_11 : List (List Nat) := [[w197,w2,w0,w1,w6,w5,w4],[w7,w0,w1,w6,w5,w4],[w2,w78,w0,w1,w6,w5,w4],[w2,w0,w1,w6,w24,w5,w4],[w62,w2,w0,w1,w6,w5,w4],[w29,w2,w0,w1,w6,w5,w4],[w2,w0,w446,w1,w6,w5,w4],[w2,w0,w1,w6,w55,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_11 : LevelN true stop_T 8 stop_d_8_11 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 591 [112032539377420512,503843166991811086,16145932571742437857,2162183024018592036,18127515211632938959,15784714134885550365,12703846378203566299,607816604226613485,5570145293242137330,2157787639383490306,165873576717517354,5340690818350066639,15781970222461869901,2382369349257994459,8799457656650535392,658053904385553632,16072396213704462094,14924368679443237281,2157752183817383431,434041071518474345,12622658327438958598,2157787609564915311,17955606386331485866,2349223075091152825,3426961891637997058,16290331575283933198,153137918170156801,5919187519731015714,16069413438402727433,2463716229024582561,1018673484439757361,6944560874089656352,27129410066866272,2308498546140253698,17865818355221520130,2170772463954381552,2315415494920976880,76000983934771970,2165564976516695054,117621210094821522,16183111864635314046,144379135841148402,2310066174018629406,16141175806995853792,70401664734851407,2162446408389509396,50066654121561604,1309985644090528286,6944797233304952865,2364392011989386848,28711388866322911,2368928614241213938,3106905408907178721,1018604072734552802,17298359303868121344,2450556392281530920,671640172590300704,33612302]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8_12 : List (List Nat) := [[w125,w2,w0,w1,w6,w5,w4],[w257,w2,w0,w1,w6,w5,w4],[w2,w0,w1,w6,w8,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8_12 : LevelN true stop_T 8 stop_d_8_12 := levelStep_fast (nl := 201) (nx := stop_x_7) (decHints stop_P 228 [3293861960150425702,482411886960303886,10746241868091679246,16149915274848896512,3392372566298854944,2715391170537604124,288760345086976014,2315415498643089839,1009579883124285954,269957455508189663,11664285689358357022,16150209658817183235,80504115915120657,17295518041904120222,5340694796385775705,12816969685738562015,3423856458687946506,13483196888465237757,11806709656031010,1058872728206831650,14393672775467412143,33288602119]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_8 : List (List Nat) := (((stop_d_8_0 ++ (stop_d_8_1 ++ stop_d_8_2)) ++ (stop_d_8_3 ++ (stop_d_8_4 ++ stop_d_8_5))) ++ ((stop_d_8_6 ++ (stop_d_8_7 ++ stop_d_8_8)) ++ ((stop_d_8_9 ++ stop_d_8_10) ++ (stop_d_8_11 ++ stop_d_8_12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := (LevelN_append (LevelN_append (LevelN_append stop_l_8_0 (LevelN_append stop_l_8_1 stop_l_8_2)) (LevelN_append stop_l_8_3 (LevelN_append stop_l_8_4 stop_l_8_5))) (LevelN_append (LevelN_append stop_l_8_6 (LevelN_append stop_l_8_7 stop_l_8_8)) (LevelN_append (LevelN_append stop_l_8_9 stop_l_8_10) (LevelN_append stop_l_8_11 stop_l_8_12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 94 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_0 : List (List Nat) := [[w17,w0,w1,w3,w5,w4],[w2,w18,w0,w1,w3,w5,w4],[w2,w0,w1,w14,w3,w5,w4],[w20,w2,w0,w1,w3,w5,w4],[w9,w2,w0,w1,w3,w5,w4],[w2,w11,w0,w1,w3,w5,w4],[w2,w0,w1,w3,w5,w4,w137],[w54,w2,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_0 : LevelN true stop_T 9 stop_d_9_0 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 803 [13992451843200978732,5570157634531389682,2271205015906176300,10726938471884120311,15802447168810863949,17983453393944399323,13372101321035725104,14753023655631492317,14729581969746545708,10045838366006331039,14312434534675701643,9581020373462077372,13118782989942394379,18426836382934319288,5280839217237259360,17586005977062387529,1151620751090388864,10038475531809939702,10086689118113974452,17921023650056158223,1203001811376864096,15072454697804673201,12771658310410748091,13195472217585753276,826957953944470256,139927213192294702,16073541550685085873,12732134578686138560,17369003947365108496,12795168141064899597,797493310075423504,805039052386656523,12757302561242549181,1004497953467601120,12789256131894648732,1203001807615891728,2002907540325982385,17343556826005830593,2026369954092026801,14684969620126507505,4747087624389456049,16193779614213786813,4663678437569335104,17784838054803770123,12750953432432956499,18214702919967872148,13310282923527423097,13603017101715901944,17618635480670797007,13310055250838555520,4922997028446779096,15307166998187427631,13813864918794129334,7893478384642602968,851228758826108155,17946263998802822700,1121641499926053088,10364182760199417102,18324890631802515638,13838155039631748979,15856980621772310797,17483219511220673993,10405009623042953205,9507114864738950364,6920221309868246624,990792328794718304,1005809107779293404,12633258920723682650,1033948117534051832,10576023317733031257,16078639079479133727,10779717080918469840,2382987101120552734,2355828551064819025,2277925168429226286,2473933843089414495,3212638395057133913,16112150749192673839,10787231154921103248,18433479095499819922,16094059200192353574,16092576809599588512,6904264137345673376,16087161956503725403,2717274750118408144,1234305470172861849,3431691098049828114,160299128155]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9_1 : List (List Nat) := [[w63,w2,w0,w1,w3,w5,w4],[w2,w0,w58,w1,w3,w5,w4],[w2,w0,w1,w3,w5,w4,w258],[w23,w2,w0,w1,w3,w5,w4],[w197,w2,w0,w1,w3,w5,w4],[w2,w0,w1,w6,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9_1 : LevelN true stop_T 9 stop_d_9_1 := levelStep_fast (nl := 94) (nx := stop_x_8) (decHints stop_P 612 [65791489085279184,6897808943187753743,4222880749457154,4542320093279748345,17295518041919524344,17295518020073957901,17302827096634042893,67571107272011553,459526999444569865,6944561141902147833,435037172733625328,444743451922911238,6947032089100152838,5693129431965556480,1246106271197441817,1157708286679606788,10415982269277196441,11011737609793517041,805599413630185596,5114066489225971993,14195645698372797535,12733119484380167259,11229040561642392400,1465632697628149211,14636894642520408331,11049965688467067595,6416241958899043903,2964873984485300505,15821341846488217867,6455226812062639442,13535941161183791449,17950837500354206045,10562589343817779725,10562509673791676639,6390853443256277397,15496311447966667857,10440915298807374047,3089715312658616084,10761674246895570418,10426279062897037860,2978398851616862946,15000367485692302633,1621085517010701067,10379390522304278681,16071949662491119089,16143997703173467296,3526565606295888048,1161010272456950036,12795020119034454017,49786328625209488,18284456002679844881,13794515753358056438,18282885490347603709,4896555410861824502,17460303955061175855,11026494413722863874,17982650047606815535,11044502421321009526,14518555129762215519,2191978595937719]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_9 : List (List Nat) := (stop_d_9_0 ++ stop_d_9_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := (LevelN_append stop_l_9_0 stop_l_9_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_9 : 14 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w2,w0,w1,w3,w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 14) (nx := stop_x_9) (decHints stop_P 56 [12718124700085026779,13240844246784346109,9153563702154954749,17451396814841839024,17503184691514593136,15842393473735855985,3743352349567954556,14823615202422741884,48745911]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 11227363700020022284
def wit : Circuit := ⟨[⟨.and, [3,5]⟩, ⟨.or, [1,4]⟩, ⟨.or, [4,5]⟩, ⟨.not, [6]⟩, ⟨.or, [0,9]⟩, ⟨.or, [6,7]⟩, ⟨.and, [1,8]⟩, ⟨.and, [2,10]⟩, ⟨.or, [12,13]⟩, ⟨.and, [10,12]⟩, ⟨.not, [14]⟩, ⟨.and, [11,16]⟩, ⟨.or, [15,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 6) (p2 := 22) (p3 := 62) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_127264__k13

theorem PEqualNP.Outside.V_meta_127264__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11227363700020022284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11227363700020022284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127264__k13.upper, PEqualNP.Outside.V_meta_127264__k13.lower⟩
