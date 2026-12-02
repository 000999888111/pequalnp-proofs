import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez. Namespace and row payload changed. -/
namespace PEqualNP.Outside.V_meta_128049__k13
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
def w0 : Nat := 18374966859414961920
def w1 : Nat := 17361641481138401520
def w2 : Nat := 14757395258967641292
def w3 : Nat := 12297829382473034410
def w4 : Nat := 18446462603027742720
def w5 : Nat := 15987159432502824140
def w6 : Nat := 868082074056920076
def w7 : Nat := 5787213827046133840
def w8 : Nat := 18446727516610621680
def w9 : Nat := 4919131752989213764
def w10 : Nat := 1085086035472220160
def w11 : Nat := 13889313184910721216
def w12 : Nat := 187647121205930
def w13 : Nat := 12295014589755599520
def w14 : Nat := 18229723555195321596
def w15 : Nat := 6149008514797120170
def w16 : Nat := 18442521884633399280
def w17 : Nat := 18302062624226802940
def w18 : Nat := 723401728380766730
def w19 : Nat := 11574427654092267680
def w20 : Nat := 1085350949055099120
def w21 : Nat := 15914838024376868060
def w22 : Nat := 3472328296227680304
def w23 : Nat := 18085043209519168250
def w24 : Nat := 5497853135693827148
def w25 : Nat := 6124988953138320640
def w26 : Nat := 12297641735351828480
def w27 : Nat := 12249977906276641280
def w28 : Nat := 17294086455919964160
def w29 : Nat := 9838263505978427528
def w30 : Nat := 18446650250148948650
def w31 : Nat := 6148820867675914240
def w32 : Nat := 12731870419501494448
def w33 : Nat := 1080880403494997760
def w34 : Nat := 12610271374108307200
def w35 : Nat := 67555025218437360
def w36 : Nat := 18446742978492890880
def w37 : Nat := 71776119077928960
def w38 : Nat := 2459565876494606882
def w39 : Nat := 14699973487531969536
def w40 : Nat := 3674993371882992384
def w41 : Nat := 17361376567555522560
def w42 : Nat := 18442428082547632800
def w43 : Nat := 264913582878960
def w44 : Nat := 18422818335611355050
def w45 : Nat := 17361652519204354810
def w46 : Nat := 17216961135462248174
def w47 : Nat := 16927600444109941482
def w48 : Nat := 12153149036796881064
def w49 : Nat := 6076574518398440532
def w50 : Nat := 10127624197330734220
def w51 : Nat := 18433514479218130880
def w52 : Nat := 15046738289414422720
def w53 : Nat := 47851476196393130
def w54 : Nat := 18397485201154441040
def w55 : Nat := 18442334280461866320
def w56 : Nat := 18446650207199275680
def w57 : Nat := 6151635617443676160
def w58 : Nat := 3526372316402430192
def w59 : Nat := 4629771061636907072
def w60 : Nat := 15987177093408349404
def w61 : Nat := 18446473641093696010
def w62 : Nat := 17723071912712929280
def w63 : Nat := 12297818344407081120
def w64 : Nat := 11574438692158220970
def w65 : Nat := 17651002172490708212
def w66 : Nat := 14468034567615334600
def w67 : Nat := 11596945995831746800
def w68 : Nat := 6510615555426900570
def w69 : Nat := 8102099357864587376
def w70 : Nat := 922126094231669964
def w71 : Nat := 71214251456135420
def w72 : Nat := 15914595186925895680
def w73 : Nat := 18446705440478715100
def w74 : Nat := 940421143088401420
def w75 : Nat := 12295108391841366000
def w76 : Nat := 1085102528146640640
def w77 : Nat := 17365863605790044400
def w78 : Nat := 17072280789786094828
def w79 : Nat := 5832250510525092080
def w80 : Nat := 18158790778715962368
def w81 : Nat := 18226345803934399728
def w82 : Nat := 17654379923751630080
def w83 : Nat := 12587190073825341102
def w84 : Nat := 9857404096456984780
def w85 : Nat := 18446648042535757992
def w86 : Nat := 18446687779573189836
def w87 : Nat := 18437173705455828940
def w88 : Nat := 62206846040867020
def w89 : Nat := 18446639212082995360
def w90 : Nat := 6872211557990727680
def w91 : Nat := 242837450972380
def w92 : Nat := 2531867416101847040
def w93 : Nat := 12249978636421081770
def w94 : Nat := 6147694899049332720
def w95 : Nat := 71777149870080240
def w96 : Nat := 18085032171453214960
def w97 : Nat := 17723336826295808240
def w98 : Nat := 18062524867779689130
def w99 : Nat := 13455272147882261178
def w100 : Nat := 4957412933946328268
def w101 : Nat := 18230848372770667520
def w102 : Nat := 15987722382456376524
def w103 : Nat := 18084767257870336000
def w104 : Nat := 275951648832250
def w105 : Nat := 3689292520605548544
def w106 : Nat := 17361564214676728490
def w107 : Nat := 17361464872083148880
def w108 : Nat := 2314903191723978800
def w109 : Nat := 18442240478376099840
def w110 : Nat := 281406257299440
def w111 : Nat := 12297828652328593920
def w112 : Nat := 18379188984066604800
def w113 : Nat := 3038287259199220266
def w114 : Nat := 13599952493558414524
def w115 : Nat := 12176793295623334140
def w116 : Nat := 17940362863843014904
def w117 : Nat := 17197820544983690922
def w118 : Nat := 13892690936171643084
def w119 : Nat := 13902824189954408688
def w120 : Nat := 17721934948970067440
def w121 : Nat := 17577817561837401072
def w122 : Nat := 18432388630850633676
def w123 : Nat := 5787390436101386480
def w124 : Nat := 6148909172203540560
def w125 : Nat := 12659524727630441130
def w126 : Nat := 49258851080274090
def w127 : Nat := 18377781652132396810
def w128 : Nat := 1083695196212432650
def w129 : Nat := 723578337436019370
def w130 : Nat := 17364456273855836410
def w131 : Nat := 18422817605466914560
def w132 : Nat := 71776849222369450
def w133 : Nat := 1085097073538173450
def w134 : Nat := 18374967589559402410
def w135 : Nat := 6147507294877799760
def w136 : Nat := 17506321826814554866
def w137 : Nat := 15046755950319947984
def w138 : Nat := 3617008641903833650
def w139 : Nat := 15625477333024561368
def w140 : Nat := 6655295901103053916
def w141 : Nat := 12442509728149187756
def w142 : Nat := 12538212680541974016
def w143 : Nat := 13763210471169638144
def w144 : Nat := 12658122850304700330
def w145 : Nat := 16204198715729174752
def w146 : Nat := 11719107999768421026
def w147 : Nat := 13522827173100698538
def w148 : Nat := 14178673876263027908
def w149 : Nat := 18082228416801733360
def w150 : Nat := 6123863036051346684
def w151 : Nat := 9259542123273814144
def w152 : Nat := 4340410370284600380
def w153 : Nat := 4539697694678990592
def w154 : Nat := 2532110253552819420
def w155 : Nat := 3255324334812380220
def w156 : Nat := 15983500206265126080
def w157 : Nat := 15987740043361901788
def w158 : Nat := 18377501233717575680
def w159 : Nat := 280418414821130
def w160 : Nat := 2531905899008828160
def w161 : Nat := 15924689648564034780
def w162 : Nat := 1085086078421893130
def w163 : Nat := 1083695153262759680
def w164 : Nat := 57421771435671756
def w165 : Nat := 15987212415219399932
def w166 : Nat := 2459581329786941488
def w167 : Nat := 18379095568527895050
def w168 : Nat := 1085273682593426090
def w169 : Nat := 1080880446444670730
def w170 : Nat := 2459021678368273200
def w171 : Nat := 15996166837918092540
def w172 : Nat := 6151723921971302480
def w173 : Nat := 12659524684680768160
def w174 : Nat := 18085043166569495280
def w175 : Nat := 12249977949226314250
def w176 : Nat := 12252792656044403200
def w177 : Nat := 17723341293061797120
def w178 : Nat := 792363097690933770
def w179 : Nat := 18422801799987261600
def w180 : Nat := 17339139675023015850
def w181 : Nat := 18446463333172183210
def w182 : Nat := 18398611856975790080
def w183 : Nat := 18398876083363901520
def w184 : Nat := 1130122761900851370
def w185 : Nat := 12320160764286075120
def w186 : Nat := 12297906648934707440
def w187 : Nat := 18378908608601456640
def w188 : Nat := 67741985144875770
def w189 : Nat := 18446463633819894000
def w190 : Nat := 12297652773417781770
def w191 : Nat := 12749885092893077744
def w192 : Nat := 18400299993871875930
def w193 : Nat := 11889684438444975360
def w194 : Nat := 17676898265491109200
def w195 : Nat := 7668058320836127338
def w196 : Nat := 17908837185407744136
def w197 : Nat := 10342674360942759816
def w198 : Nat := 16348879061405328098
def w199 : Nat := 1075813776603614958
def w200 : Nat := 16208139425533583598
def w201 : Nat := 17447774138291909154
def w202 : Nat := 3396328892856938274
def w203 : Nat := 17582321230185296896
def w204 : Nat := 16493559407081481444
def w205 : Nat := 17169109659265855044
def w206 : Nat := 13310591802206107832
def w207 : Nat := 17601461820663854148
def w208 : Nat := 5711777382218878788
def w209 : Nat := 5476460711041321984
def w210 : Nat := 12898506148373639936
def w211 : Nat := 17050888365133589664
def w212 : Nat := 12943542831852598176
def w213 : Nat := 4195730024608447034
def w214 : Nat := 14612714913291487946
def w215 : Nat := 3673304496252531450
def w216 : Nat := 14482108531202509050
def w217 : Nat := 14846905667382070794
def w218 : Nat := 4254277713131092746
def w219 : Nat := 18037191733322775120
def w220 : Nat := 15875430926332779600
def w221 : Nat := 8309268101867795280
def w222 : Nat := 4665800408420073664
def w223 : Nat := 12695841072718327856
def w224 : Nat := 14465782733441386688
def w225 : Nat := 10091594850547567628
def w226 : Nat := 16915778314696714944
def w227 : Nat := 12541590431802895884
def w228 : Nat := 13416428008381659696
def w229 : Nat := 9277556796665397440
def w230 : Nat := 8084084684473004080
def w231 : Nat := 14177547959176053952
def w232 : Nat := 5479838462302243852
def w233 : Nat := 15402545749803718080
def w234 : Nat := 6704836252929907980
def w235 : Nat := 8444378152304670000
def w236 : Nat := 16909585770718358186
def w237 : Nat := 3074316605982386858
def w238 : Nat := 12322036599842974464
def w239 : Nat := 16186184042337591456
def w240 : Nat := 6075448601311466576
def w241 : Nat := 12727366751153598624
def w242 : Nat := 14450019894223751304
def w243 : Nat := 10126498280243760264
def w244 : Nat := 1012762419733073422
def w245 : Nat := 17149969068787297792
def w246 : Nat := 289360691352306692
def w247 : Nat := 13474975696904305408
def w248 : Nat := 18014673391583296000
def w249 : Nat := 13835269164735971328
def w250 : Nat := 17510262536618963712
def w251 : Nat := 216176080698999552
def w252 : Nat := 1084258154755919628
def w253 : Nat := 3688504376926679856
def w254 : Nat := 14973571339666640844
def w255 : Nat := 70932776479359228
def w256 : Nat := 12286007253059807872
def w257 : Nat := 18289395992573836480
def w258 : Nat := 12666631652966460
def w259 : Nat := 15982411741292981964
def w260 : Nat := 9857329329666278604
def w261 : Nat := 17721940446528207600
def w262 : Nat := 11596858034901504240
def w263 : Nat := 18429010879589711808
def w264 : Nat := 18216212550151634124
def w265 : Nat := 6147601096963566240
def w266 : Nat := 12294920787669833040
def w267 : Nat := 18301877184718787668
def w268 : Nat := 18436986204363511108
def w269 : Nat := 12610353837480409600
def w270 : Nat := 49259194677657850
def w271 : Nat := 14829751988904647900
def w272 : Nat := 14467968339219614860
def w273 : Nat := 14920422201698024688
def w274 : Nat := 220448714166055152
def w275 : Nat := 9838265713591618186
def w276 : Nat := 14771750620222180588
def w277 : Nat := 3680341396441740032
def w278 : Nat := 16131858461286719436
def w279 : Nat := 1374463202319078144
def w280 : Nat := 17077628814344842476
def w281 : Nat := 2320233555377201184
def w282 : Nat := 3090701416594170
def w283 : Nat := 18084767300820008970
def w284 : Nat := 18374403686123110092
def w285 : Nat := 3617008427155468800
def w286 : Nat := 18360330152032665342
def w287 : Nat := 3602934893065024050
def w288 : Nat := 18302063517580000716
def w289 : Nat := 3544668258612359424
def w290 : Nat := 14915867878505828046
def w291 : Nat := 158472619538186754
def w292 : Nat := 18436610978840576000
def w293 : Nat := 281320357953500
def w294 : Nat := 18446463547920548060
def w295 : Nat := 18384538108136980480
def w296 : Nat := 2459715994191571626
def w297 : Nat := 12297791853048793224
def w298 : Nat := 15914837079484062720
def w299 : Nat := 15852913529486105820
def w300 : Nat := 17289301157976469452
def w301 : Nat := 1167294389596393488
def w302 : Nat := 14974187212207226862
def w303 : Nat := 216791953239585570
def w304 : Nat := 18441955618965093612
def w305 : Nat := 3684560359997452320
def w306 : Nat := 18441906012092813262
def w307 : Nat := 3684510753125171970
def w308 : Nat := 18225223193972244462
def w309 : Nat := 3467827935004603170
def w310 : Nat := 3689064028345348144
def w311 : Nat := 3472331603352498994
def w312 : Nat := 17361377297699963050
def w313 : Nat := 14974412474652019918
def w314 : Nat := 3688782553368571952
def w315 : Nat := 48115659634831600
def w316 : Nat := 18230233668461186286
def w317 : Nat := 3472838409493544994
def w318 : Nat := 18437170475640421596
def w319 : Nat := 3679775216672780304
def w320 : Nat := 14767018399484542206
def w321 : Nat := 9623140516900914
def w322 : Nat := 14983419811347811566
def w323 : Nat := 226024552380170274
def w324 : Nat := 4919206811837696136
def w325 : Nat := 15987196961927065326
def w326 : Nat := 1229801702959424034
def w327 : Nat := 9838188447129945156
def w328 : Nat := 5787302131573760160
def w329 : Nat := 17723347864361761530
def w330 : Nat := 361706383223360010
def w331 : Nat := 11574339349564641360
def w332 : Nat := 6125082411626703360
def w333 : Nat := 18398892962585378730
def w334 : Nat := 23926103170416810
def w335 : Nat := 12249884447788258560
def w336 : Nat := 187604171532960
def w337 : Nat := 15986934238777507836
def w338 : Nat := 1229538979809866544
def w339 : Nat := 17221427411824856316
def w340 : Nat := 2464032152857215024
def w341 : Nat := 1229817156251758640
def w342 : Nat := 17216976588754582780
def w343 : Nat := 18445880875477167852
def w344 : Nat := 3688485616509526560
def w345 : Nat := 18433214372673220302
def w346 : Nat := 3675819113705579010
def w347 : Nat := 14974449995486326510
def w348 : Nat := 217054736518685218
def w349 : Nat := 18229708101902986990
def w350 : Nat := 3472312842935345698
def w351 : Nat := 17294097493985917450
def w352 : Nat := 12294826985584066560
def w353 : Nat := 18445862115060014556
def w354 : Nat := 3688466856092373264
def w355 : Nat := 14770943655996616446
def w356 : Nat := 13548397028975154
def w357 : Nat := 1084539629732695820
def w358 : Nat := 17365300707376099580
def w359 : Nat := 15928611812699655180
def w360 : Nat := 2459584422163395328
def w361 : Nat := 17216416937335914492
def w362 : Nat := 1238771578950451248
def w363 : Nat := 17216398176918761196
def w364 : Nat := 18446725300407496428
def w365 : Nat := 3689330041439855136
def w366 : Nat := 1230327123488735232
def w367 : Nat := 9836086765012700364
def w368 : Nat := 723567299370066080
def w369 : Nat := 12659613032158067450
def w370 : Nat := 361783649685033040
def w371 : Nat := 11574262083102968330
def w372 : Nat := 868280759244079296
def w373 : Nat := 14974465448778661116
def w374 : Nat := 217070189811019824
def w375 : Nat := 13889114499723561996
def w376 : Nat := 1081127793611304960
def w377 : Nat := 18379190014858756080
def w378 : Nat := 4223155443794160
def w379 : Nat := 17293839065803656960
def w380 : Nat := 15986934255957377024
def w381 : Nat := 2459563668881416224
def w382 : Nat := 18374950366740541440
def w383 : Nat := 14974412466062085324
def w384 : Nat := 13889326430589865164
def w385 : Nat := 3617008633313899056
def w386 : Nat := 3616445691950281266
def w387 : Nat := 15915119499353644252
def w388 : Nat := 71776806272696480
def w389 : Nat := 18401706982208700160
def w390 : Nat := 6872316011595390720
def w391 : Nat := 11601167776886005920
def w392 : Nat := 18085042135777344000
def w393 : Nat := 18014674465325120250
def w394 : Nat := 18436892299198529500
def w395 : Nat := 61925439783567580
def w396 : Nat := 12659529495044140800
def w397 : Nat := 5836471947981967440
def w398 : Nat := 18446479138651836170
def w399 : Nat := 17362783942439403520
def w400 : Nat := 1083959766197927850
def w401 : Nat := 18422553765625859850
def w402 : Nat := 18445320141726740720
def w403 : Nat := 17361658016762494970
def w404 : Nat := 17364191317323284480
def w405 : Nat := 264956532551930
def w406 : Nat := 18443912766842859760
def w407 : Nat := 17364192047467724970
def w408 : Nat := 48115702584504570
def w409 : Nat := 70369774986199280
def w410 : Nat := 15914873346187918588
def w411 : Nat := 6149085781258793200
def w412 : Nat := 18379189027016277770
def w413 : Nat := 67555068168110330
def w414 : Nat := 68962400102318320
def w415 : Nat := 6193857894752256240
def w416 : Nat := 12659530225188581290
def w417 : Nat := 11574427697041940650
def w418 : Nat := 18082228459751406330
def w419 : Nat := 11577242403860029600
def w420 : Nat := 5788621201930014800
def w421 : Nat := 723390690314813440
def w422 : Nat := 11038065953290
def w423 : Nat := 18446550907555369040
def w424 : Nat := 12659337080509235200
def w425 : Nat := 18422537230001766400
def w426 : Nat := 281105609588650
def w427 : Nat := 12252792698994076170
def w428 : Nat := 18446744069414584320

def s0_T : Nat := 1736164148113840152
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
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
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [8,16]
def s0_QM : List Nat := [1,2,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 4095 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_P : List (List Nat) := [[0,9,1,2,3,4,5,6,7,8,10,11,14,12,13]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_2 : List (List Nat) := [[w29,w46,w1],[w3,w2,w136],[w3,w2,w137],[w3,w2,w65],[w3,w32,w2],[w3,w78,w1],[w24,w3,w1],[w3,w66,w1],[w138,w3,w1],[w18,w7,w2],[w2,w47,w1],[w113,w2,w1],[w48,w2,w1],[w49,w2,w1],[w6,w22,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_2 : 15 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_3 : List (List Nat) := [[w29,w3,w2,w1],[w3,w2,w46,w1],[w38,w3,w2,w1],[w9,w3,w2,w1],[w19,w3,w2,w1],[w3,w2,w1,w23],[w18,w3,w2,w1],[w7,w3,w2,w1],[w3,w11,w2,w1],[w3,w2,w1,w14],[w6,w3,w2,w1],[w22,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_3 : LevelN true s0_T 3 s0_d_3 := levelStep_fast (nl := 15) (nx := s0_x_2) (decHints s0_P 18 [12734510242861429248,28423090]) s0_cfg s0_l_2 s0_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_3 := toC16 s0_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_3 : 12 = s0_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_d_4 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_4 : LevelN true s0_T 4 s0_d_4 := levelStep_fast (nl := 12) (nx := s0_x_3) (decHints s0_P 12 [204618808509216]) s0_cfg s0_l_3 s0_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_x_4 := toC16 s0_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_n_4 : 1 = s0_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T : Nat := 10272304543006887566
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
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
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,7],[0,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,128]
def s1_QM : List Nat := [1,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 7 3 3 8 73 511 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_d_3 : List (List Nat) := [[w3,w2,w1]]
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

def s2_T : Nat := 7378697629483820646
def s2_R : List Nat := [0,1]
def s2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [2,4]
def s2_QM : List Nat := [1,8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 3 2 2 4 5 15 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_d_2 : List (List Nat) := [[w3,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_x_2 := toC16 s2_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_n_2 : 1 = s2_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s3_s_0 : SliceProp true s3_R s3_T (3689348814741910323,3,[0,2],false) := mkSlice (w := 0) s3_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := [(3689348814741910323,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := by
  intro p hp
  simp only [s3_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s3_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [8,16]
def s3_QM : List Nat := [1,4,32,64,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 1 1 31 2 5 32 33 1023 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_d_3 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 2 [480]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_x_3 := toC16 s3_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_n_3 : 1 = s3_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 13599952493558414524
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,7],[1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,128]
def s4_QM : List Nat := [2,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 1 1 3 5 2 4 341 1023 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_d_3 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 2 [480]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_n_3 : 1 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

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
def s5_d_2 : List (List Nat) := [[w3,w2,w1]]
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

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,5],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,32]
def s6_QM : List Nat := [1,2,16,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 2 4 16 17 255 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_d_2 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 1782326748679772348
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (14757395258967641292,4,[2,3,0],true) := mkSlice (w := 2) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (6148914691236517205,4,[2,3,1],false) := mkSlice (w := 0) s7_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_3 : SliceProp true s7_R s7_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s7_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_4 : SliceProp true s7_R s7_T (12297829382473034410,3,[1,2,3],false) := mkSlice (w := 1) s7_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_5 : SliceProp true s7_R s7_T (17361641481138401520,3,[3,1,0],true) := mkSlice (w := 4) s7_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false),(14757395258967641292,4,[2,3,0],true),(6148914691236517205,4,[2,3,1],false),(71777214294589695,4,[0,1,2],false),(12297829382473034410,3,[1,2,3],false),(17361641481138401520,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
  · exact s7_s_3
  · exact s7_s_4
  · exact s7_s_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(1,0,1)]),(0,[(2,0,1),(1,2,3)]),(0,[(2,0,1),(2,2,3)]),(0,[(0,1,2),(1,0,3)]),(0,[(3,0,1)]),(0,[(3,0,1),(1,2,3)]),(0,[(3,0,1),(2,2,3)]),(0,[(0,0,2),(1,1,3)]),(0,[(0,0,2),(2,1,3)]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(3,0,2)]),(0,[(1,0,2),(0,1,3)]),(0,[(1,0,2)]),(0,[(2,0,2),(3,0,2)]),(0,[(0,1,2)]),(0,[(3,1,2)]),(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(2,1,2),(3,1,2)]),(1,[]),(2,[]),(2,[(3,0,1)]),(2,[(0,1,2)]),(2,[(3,0,1),(2,2,3)]),(2,[(0,1,2),(1,0,3)]),(3,[]),(3,[(0,0,1),(2,2,3)]),(3,[(0,0,1)]),(3,[(3,0,2)]),(3,[(3,0,1)]),(3,[(0,0,2)]),(3,[(0,0,2),(2,1,3)]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[2,3,4,5,7,11,12],[0,1,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [4,8,16,32,128,2048,4096]
def s7_QM : List Nat := [1,2,64,256,512,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 41 41 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_P : List (List Nat) := [[26,27,0,32,39,40,14,41,35,28,18,44,42,34,46,36],[11,48,75,45,49,50,51,57,37,7,13,19,21,43,53,55],[56,20,93,47,52,54,58,59,29,60,61,70,2,73,74,103],[12,148,64,65,66,67,68,69,83,85,90,91,94,100,101,128],[139,149,16,9,62,63,38,72,76,78,82,84,86,87,88,92],[97,98,99,104,107,109,110,111,112,113,120,121,122,123,124,125],[126,127,131,132,134,135,140,141,150,152,154,155,160,163,165,167],[168,171,172,178,1,71,77,79,80,81,89,95,96,105,106,108],[114,115,116,119,129,130,133,137,138,142,143,145,146,147,151,153],[156,157,158,159,161,162,164,166,169,170,173,176,177,180,181,182],[194,208,214,215,218,24,3,31,33,6,17,22,5,102,10,117],[118,136,15,144,174,175,179,185,186,189,191,193,196,197,198,201],[202,207,209,210,217,219,220,222,224,225,226,30,4,8,183,184],[187,188,190,192,195,199,200,203,204,205,206,211,212,213,216,23],[221,223,25,227,228,229,230,231]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_0 : List (List Nat) := [[w6,w3,w32,w0],[w2,w139,w1,w54],[w3,w114,w1,w0],[w6,w27,w32,w0],[w6,w25,w32,w0],[w6,w3,w114,w0],[w3,w32,w114,w0],[w9,w140,w1,w0],[w9,w141,w1,w0],[w9,w34,w1,w14],[w6,w9,w34,w1],[w6,w9,w79,w0],[w9,w67,w14,w0],[w9,w115,w1,w0],[w6,w9,w142,w1],[w78,w1,w98,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_0 : LevelN true s7_T 3 s7_d_3_0 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3_1 : List (List Nat) := [[w24,w47,w1,w0],[w24,w49,w1,w0],[w24,w3,w1,w80],[w24,w3,w81,w0],[w58,w24,w3,w0],[w24,w3,w143,w1],[w24,w3,w191,w0],[w68,w2,w1,w192],[w68,w193,w2,w1],[w7,w2,w1,w194],[w22,w7,w2,w82],[w68,w2,w1,w54],[w68,w34,w2,w1],[w195,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3_1 : LevelN true s7_T 3 s7_d_3_1 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 1 [3183]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_3 : List (List Nat) := (s7_d_3_0 ++ s7_d_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := (LevelN_append s7_l_3_0 s7_l_3_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_3 : 30 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_0 : List (List Nat) := [[w3,w32,w2,w1,w0],[w6,w9,w3,w1,w0],[w3,w11,w2,w116,w0],[w3,w66,w2,w1,w0],[w3,w2,w28,w116,w0],[w50,w3,w2,w1,w0],[w25,w69,w2,w1,w0],[w69,w3,w11,w2,w0],[w6,w69,w3,w2,w0],[w69,w3,w2,w28,w0],[w33,w69,w3,w2,w0],[w7,w2,w139,w1,w0],[w7,w29,w2,w1,w54],[w7,w29,w34,w2,w1],[w29,w34,w2,w1],[w29,w67,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_0 : LevelN true s7_T 4 s7_d_4_0 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 17 [1989868798654509425,11588094235]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_1 : List (List Nat) := [[w29,w2,w47,w1,w0],[w29,w83,w2,w1,w0],[w29,w2,w117,w1,w0],[w3,w2,w1,w196,w0],[w197,w3,w2,w1,w0],[w29,w144,w2,w1,w0],[w29,w3,w118,w1,w0],[w6,w3,w198,w1,w0],[w6,w3,w145,w1,w0],[w70,w3,w46,w1,w0],[w199,w3,w2,w1,w0],[w3,w2,w200,w1,w0],[w3,w2,w1,w201,w0],[w38,w2,w1,w98,w0],[w202,w3,w2,w1,w0],[w38,w3,w118,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_1 : LevelN true s7_T 4 s7_d_4_1 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 11 [194256219508637739]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_2 : List (List Nat) := [[w59,w27,w2,w1,w0],[w59,w3,w1,w14,w0],[w6,w59,w3,w1,w0],[w6,w9,w3,w65,w0],[w9,w3,w2,w1,w203],[w7,w2,w65,w0],[w3,w11,w2,w65,w0],[w6,w9,w3,w32,w0],[w27,w32,w2,w1,w0],[w25,w32,w2,w1,w0],[w3,w32,w1,w14,w0],[w24,w3,w32,w1,w0],[w3,w32,w11,w2,w0],[w6,w3,w32,w2,w0],[w6,w3,w32,w1,w0],[w6,w3,w32,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_2 : LevelN true s7_T 4 s7_d_4_2 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 29 [1536929545983897199,2842194645475659531,9555107099335]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_3 : List (List Nat) := [[w9,w2,w204,w1,w0],[w9,w19,w1,w14,w0],[w6,w9,w19,w1,w0],[w9,w34,w2,w1],[w9,w7,w1,w14,w0],[w6,w9,w7,w1,w0],[w9,w2,w205,w1,w0],[w9,w79,w2,w1,w0],[w9,w27,w1,w14,w0],[w6,w9,w27,w1,w0],[w9,w67,w2,w1,w0],[w9,w25,w1,w14,w0],[w6,w9,w25,w1,w0],[w9,w3,w206,w1,w0],[w6,w24,w3,w1,w0],[w6,w9,w83,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_3 : LevelN true s7_T 4 s7_d_4_3 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 29 [13383496022629987504,11244109224333784762,21515840981812160]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_4 : List (List Nat) := [[w6,w9,w146,w1,w0],[w3,w2,w1,w207,w0],[w70,w9,w3,w1,w0],[w208,w3,w2,w1,w0],[w3,w78,w28,w1,w0],[w33,w3,w78,w1,w0],[w24,w25,w2,w1,w0],[w24,w3,w11,w1,w0],[w24,w3,w1,w14,w0],[w22,w24,w3,w1,w0],[w24,w3,w39,w1,w0],[w40,w24,w3,w1,w0],[w59,w24,w3,w1,w0],[w209,w24,w3,w1,w0],[w24,w3,w210,w1,w0],[w24,w25,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_4 : LevelN true s7_T 4 s7_d_4_4 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 30 [14682239607458837680,1106702420615636412,12751303596769869513,96145169]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_5 : List (List Nat) := [[w24,w3,w28,w1,w0],[w33,w24,w3,w1,w0],[w68,w2,w1,w0],[w19,w66,w2,w1,w0],[w84,w19,w2,w1,w0],[w19,w2,w47,w1,w0],[w140,w3,w2,w1,w0],[w49,w19,w2,w1,w0],[w19,w3,w2,w1,w80],[w3,w141,w2,w1,w0],[w6,w22,w19,w3,w0],[w19,w99,w2,w1,w0],[w3,w2,w211,w1,w0],[w19,w3,w2,w81,w0],[w58,w19,w3,w2,w0],[w3,w212,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_5 : LevelN true s7_T 4 s7_d_4_5 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 29 [13865194344228428559,13835347377326705675,136428581950]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_6 : List (List Nat) := [[w19,w147,w2,w1,w0],[w19,w2,w1,w98,w0],[w7,w66,w2,w1,w0],[w213,w3,w2,w1,w0],[w3,w214,w2,w1,w0],[w215,w3,w2,w1,w0],[w3,w119,w2,w23,w0],[w3,w216,w2,w1,w0],[w7,w148,w2,w1,w0],[w7,w2,w1,w82],[w3,w11,w2,w1,w82],[w22,w3,w2,w1,w82],[w7,w68,w2,w1,w0],[w18,w7,w2,w1,w54],[w18,w7,w34,w2,w1],[w18,w22,w7,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_6 : LevelN true s7_T 4 s7_d_4_6 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 20 [17795320098728265152,12505609803559452077]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_7 : List (List Nat) := [[w3,w2,w217,w1,w0],[w18,w2,w117,w1,w0],[w18,w58,w3,w2,w0],[w218,w3,w2,w1,w0],[w3,w2,w21,w1,w54],[w3,w34,w2,w21,w1],[w50,w3,w2,w1,w54],[w50,w3,w34,w2,w1],[w50,w27,w2,w1,w0],[w25,w50,w2,w1,w0],[w50,w3,w11,w1,w0],[w22,w50,w3,w1,w0],[w3,w34,w11,w2,w1],[w3,w34,w2,w1,w14],[w6,w3,w34,w2,w1],[w22,w3,w34,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_7 : LevelN true s7_T 4 s7_d_4_7 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 22 [3180184865901591986,638799006123]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_8 : List (List Nat) := [[w7,w2,w1,w219,w0],[w100,w7,w2,w1,w0],[w7,w84,w2,w1,w0],[w7,w2,w120,w0],[w7,w3,w2,w1,w80],[w3,w2,w220,w1,w0],[w221,w3,w2,w1,w0],[w7,w3,w2,w121,w0],[w7,w3,w119,w2,w0],[w222,w3,w2,w1,w0],[w3,w223,w2,w1,w0],[w100,w3,w1,w14,w0],[w6,w100,w3,w1,w0],[w3,w11,w2,w149,w0],[w3,w224,w2,w1,w0],[w225,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_8 : LevelN true s7_T 4 s7_d_4_8 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 21 [3614212833530893400,1249584]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_9 : List (List Nat) := [[w79,w3,w11,w2,w0],[w6,w79,w3,w2,w0],[w3,w2,w226,w1,w0],[w150,w3,w2,w1,w0],[w49,w27,w2,w1,w0],[w3,w227,w2,w1,w0],[w27,w83,w2,w1,w0],[w3,w228,w2,w1,w0],[w27,w99,w2,w1,w0],[w229,w3,w2,w1,w0],[w230,w3,w2,w1,w0],[w84,w3,w11,w1,w0],[w22,w84,w3,w1,w0],[w22,w3,w2,w120,w0],[w3,w231,w2,w1,w0],[w232,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_9 : LevelN true s7_T 4 s7_d_4_9 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 9 [975546886592]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_10 : List (List Nat) := [[w67,w3,w2,w14,w0],[w22,w67,w3,w2,w0],[w3,w2,w233,w1,w0],[w115,w3,w2,w1,w0],[w234,w3,w2,w1,w0],[w235,w3,w2,w1,w0],[w151,w2,w47,w1,w0],[w6,w3,w47,w1,w0],[w3,w47,w1,w14,w0],[w113,w59,w2,w1,w0],[w3,w143,w11,w2,w1],[w11,w2,w236,w1,w0],[w237,w11,w2,w1,w0],[w70,w3,w11,w1,w0],[w58,w3,w11,w2,w0],[w152,w3,w11,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_10 : LevelN true s7_T 4 s7_d_4_10 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 16 [940631837324293180,9177657471]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4_11 : List (List Nat) := [[w152,w3,w1,w0],[w3,w11,w28,w14,w0],[w3,w11,w2,w81,w0],[w48,w2,w28,w1,w0],[w49,w238,w2,w1,w0],[w49,w2,w28,w1,w0],[w6,w3,w142,w2,w1],[w6,w3,w99,w1,w0],[w6,w58,w3,w2,w0],[w70,w22,w3,w1,w0],[w3,w2,w239,w1,w0],[w240,w2,w1,w0],[w3,w241,w2,w1,w0],[w3,w242,w2,w1,w0],[w243,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4_11 : LevelN true s7_T 4 s7_d_4_11 := levelStep_fast (nl := 30) (nx := s7_x_3) (decHints s7_P 10 [54241649506124]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_4 : List (List Nat) := (((s7_d_4_0 ++ (s7_d_4_1 ++ s7_d_4_2)) ++ (s7_d_4_3 ++ (s7_d_4_4 ++ s7_d_4_5))) ++ ((s7_d_4_6 ++ (s7_d_4_7 ++ s7_d_4_8)) ++ (s7_d_4_9 ++ (s7_d_4_10 ++ s7_d_4_11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := (LevelN_append (LevelN_append (LevelN_append s7_l_4_0 (LevelN_append s7_l_4_1 s7_l_4_2)) (LevelN_append s7_l_4_3 (LevelN_append s7_l_4_4 s7_l_4_5))) (LevelN_append (LevelN_append s7_l_4_6 (LevelN_append s7_l_4_7 s7_l_4_8)) (LevelN_append s7_l_4_9 (LevelN_append s7_l_4_10 s7_l_4_11))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_4 : 191 = s7_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_0 : List (List Nat) := [[w9,w3,w2,w1,w0],[w3,w2,w1,w116,w0],[w69,w3,w2,w1,w0],[w7,w29,w2,w1,w0],[w25,w29,w2,w1,w0],[w29,w3,w11,w2,w1,w0],[w6,w29,w3,w2,w1,w0],[w29,w3,w39,w2,w1,w0],[w29,w3,w2,w28,w1,w0],[w33,w29,w3,w2,w1,w0],[w6,w3,w46,w1,w0],[w3,w2,w145,w1,w0],[w244,w3,w2,w1,w0],[w3,w2,w245,w1],[w3,w2,w46,w28,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_0 : LevelN true s7_T 5 s7_d_5_0 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 208 [1009142919364608256,72344764438036801,3858196214662376529,2526865738192454434,14680250129802387762,5488669945301631001,6641402183927534913,797650271651053793,13552522126277946433,2072538882735034801,3103871540955890140,6489407310098579755,635037294533876155,1011289976098341166,4467927154296938637,14185246143054885411,15004252418386288717,8970]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_1 : List (List Nat) := [[w33,w3,w2,w46,w1,w0],[w3,w2,w1,w136,w0],[w3,w2,w137,w1,w0],[w38,w3,w2,w28,w1,w0],[w33,w38,w3,w2,w1,w0],[w59,w3,w2,w1,w0],[w9,w3,w2,w1,w65,w0],[w3,w2,w1,w65,w0],[w246,w3,w2,w1,w0],[w9,w3,w32,w2,w1,w0],[w3,w32,w2,w1,w0],[w9,w3,w247,w2,w1,w0],[w9,w19,w2,w1,w0],[w9,w7,w2,w1,w0],[w9,w27,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_1 : LevelN true s7_T 5 s7_d_5_1 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 217 [17680574551554772995,2548478704044090137,15214018054082101042,12746524982451105808,4414322805305521987,12966159160273486971,360575071830689259,3830862630478765119,2464947499542127907,131713813627294803,17297712576787858433,2296252184624632065,4839134846118732273,2143068356691096577,4611967307399368928,324510828009164864,1115839326876602688,2604457116552987889,5431892140170211584,4975595]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_2 : List (List Nat) := [[w9,w25,w2,w1,w0],[w9,w3,w11,w2,w1,w0],[w9,w3,w1,w14,w0],[w6,w9,w3,w2,w1,w0],[w6,w9,w3,w1,w0],[w9,w3,w39,w2,w1,w0],[w9,w3,w2,w28,w1,w0],[w33,w9,w3,w2,w1,w0],[w3,w78,w1,w0],[w24,w3,w2,w1,w0],[w24,w3,w1,w0],[w7,w3,w2,w1,w0],[w19,w2,w1,w23,w0],[w25,w19,w2,w1,w0],[w19,w3,w11,w2,w1,w0],[w19,w3,w2,w1,w14,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_2 : LevelN true s7_T 5 s7_d_5_2 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 228 [4675386290098671136,3526898025785212932,12776391356374641483,1715818853232267265,4674766241575927824,1014664519304168465,17848293167493935483,1081131225608699856,12773089398922109425,2235109305345068852,4468893685717946169,17545804220668446177,3612854488799379889,5714471979478807265,9159784321720739061,6582951969161077236,6582858575099336783,16303894021116346671,4675089224393896768,6727728122968551249,2288377135292939697,288265275748520991,18258435248433069343,67533488369]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_3 : List (List Nat) := [[w6,w19,w3,w2,w1,w0],[w22,w19,w3,w2,w1,w0],[w19,w3,w39,w2,w1,w0],[w40,w19,w3,w2,w1,w0],[w19,w3,w2,w28,w1,w0],[w33,w19,w3,w2,w1,w0],[w7,w2,w1,w23,w0],[w3,w11,w2,w1,w23,w0],[w22,w3,w2,w1,w23,w0],[w3,w66,w2,w1,w23,w0],[w3,w66,w2,w1,w0],[w138,w3,w2,w1,w23,w0],[w3,w39,w2,w1,w23,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_3 : LevelN true s7_T 5 s7_d_5_3 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 105 [8102802628100299343,5699075895312527120,3448872285925999387,17301790800332497657,5706678795197095796,10534253444763933469,3406992106412319201,1026891375927345915,3612732495458530095,4833558718076911445,2352371]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_4 : List (List Nat) := [[w40,w3,w2,w1,w23,w0],[w3,w2,w28,w1,w23,w0],[w3,w2,w1,w248,w23,w0],[w3,w148,w2,w1,w0],[w3,w2,w1,w23,w0],[w3,w2,w1,w82],[w18,w7,w2,w1,w0],[w18,w3,w11,w2,w1,w0],[w18,w22,w3,w2,w1,w0],[w18,w3,w39,w2,w1,w0],[w18,w40,w3,w2,w1,w0],[w18,w3,w2,w28,w1,w0],[w7,w3,w2,w21,w1,w0],[w7,w50,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_4 : LevelN true s7_T 5 s7_d_5_4 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 120 [2896480348785407221,5769399129763545396,811000744444568324,1251840249889361984,6985468086628540190,1583030748357530159,17795379045425032977,3417401654954142767,17662888156191912286,4838853032078077955,17600139118562898864,1141981061]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_5 : List (List Nat) := [[w50,w3,w2,w1,w0],[w7,w3,w2,w1,w54],[w7,w3,w34,w2,w1,w0],[w7,w3,w34,w2,w1],[w3,w34,w2,w1],[w7,w27,w2,w1,w0],[w7,w25,w2,w1,w0],[w7,w3,w11,w2,w1,w0],[w7,w3,w2,w1,w14,w0],[w6,w7,w3,w2,w1,w0],[w22,w7,w3,w2,w1,w0],[w7,w3,w39,w2,w1,w0],[w40,w7,w3,w2,w1,w0],[w7,w3,w2,w28,w1,w0],[w33,w7,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_5 : LevelN true s7_T 5 s7_d_5_5 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 194 [4914028695062316096,17358198915847289183,16446079655209202789,2182065789208023793,12414335186273432614,17623795431273525732,18185310951518587201,1267185853226368835,7387048385814466086,4765953710129996360,5080364150888358900,275074992830349568,17722814059251157583,1099988543012430582,6048557908462141697,17330998308306370095,2536114762074570919,36912940600013330]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_6 : List (List Nat) := [[w100,w3,w2,w1,w0],[w3,w2,w1,w149,w0],[w79,w3,w2,w1,w0],[w27,w3,w11,w2,w1,w0],[w27,w3,w2,w1,w14,w0],[w6,w27,w3,w2,w1,w0],[w22,w27,w3,w2,w1,w0],[w84,w3,w2,w1,w0],[w3,w2,w1,w120,w0],[w67,w3,w2,w1,w0],[w25,w3,w11,w2,w1,w0],[w25,w3,w2,w1,w14,w0],[w6,w25,w3,w2,w1,w0],[w22,w25,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_6 : LevelN true s7_T 5 s7_d_5_6 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 229 [2573795471429541890,3690403507089760562,17674083245623496929,1234868167177687097,3613629715648119794,4431480400033149198,5113906738974897718,17294146857155239039,6313785262226087785,18266410349881325553,2319934964693069921,1306494645893542658,10311257237082091332,2672674535037013554,5812444591044109601,2454784095880027696,13916706945319851761,17357815196214915573,5257179715392173001,11471288453046071299,3529115876049634142,97803102122004]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_7 : List (List Nat) := [[w151,w3,w11,w2,w1,w0],[w3,w11,w2,w47,w1,w0],[w3,w2,w47,w1,w0],[w113,w3,w11,w2,w1,w0],[w59,w3,w11,w2,w1,w0],[w6,w3,w11,w2,w1,w0],[w6,w3,w11,w1,w0],[w6,w3,w2,w1,w0],[w3,w249,w11,w2,w1,w0],[w153,w3,w11,w2,w1,w0],[w3,w11,w1,w14,w0],[w3,w11,w39,w2,w1,w0],[w3,w11,w2,w28,w1,w0],[w33,w3,w11,w2,w1,w0],[w48,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_7 : LevelN true s7_T 5 s7_d_5_7 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 119 [8018253513638007284,13722261712640723734,2522315300730242048,12659286771021845554,7417431051719970624,3612746741058699387,8008155617663406512,16158204054055061239,25173342758648561,2463617406874038819,3316070543164113696,23836705825883873]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_8 : List (List Nat) := [[w49,w3,w2,w1,w0],[w49,w2,w1,w0],[w3,w2,w28,w1,w14,w0],[w3,w2,w1,w80],[w6,w3,w83,w2,w1,w0],[w3,w83,w2,w1,w0],[w6,w146,w3,w2,w1,w0],[w3,w11,w2,w1,w0],[w6,w3,w2,w1,w250,w0],[w6,w22,w3,w1,w0],[w6,w3,w39,w2,w1,w0],[w6,w3,w2,w28,w1,w0],[w3,w99,w2,w1,w0],[w22,w3,w2,w28,w1,w0],[w33,w22,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_8 : LevelN true s7_T 5 s7_d_5_8 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 163 [1089311605260620768,4746875849167291716,6775013948677951301,8054964526668274831,6869560573191999945,9363341096335187519,17673457838429239216,2536670087671428343,1446305622555636260,5989875478791512148,8283528021357989637,14884206703845814101,16159073003196252726,2453774615608299889,690677023523]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5_9 : List (List Nat) := [[w3,w2,w117,w1,w0],[w3,w2,w1,w81,w0],[w58,w3,w2,w1,w0],[w3,w147,w2,w1,w0],[w3,w2,w1,w121,w0],[w3,w119,w2,w1,w0],[w3,w2,w1,w98,w0],[w70,w3,w2,w1,w0],[w3,w144,w2,w1,w0],[w3,w118,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5_9 : LevelN true s7_T 5 s7_d_5_9 := levelStep_fast (nl := 191) (nx := s7_x_4) (decHints s7_P 216 [2315768572053501132,17510630869815298800,11165902599928491958,3832053247567787715,3602916278108758019,10342217750410174979,153178790168494910,4685702058014493359,3612136490829668417,1009404549629165889,5570685846331339299,2463786893557035491,15213777467382776851,10444379669291569657,2455588568488424772,1099231678355869233,3612733663409848570,10543957]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_5 : List (List Nat) := (((s7_d_5_0 ++ s7_d_5_1) ++ (s7_d_5_2 ++ (s7_d_5_3 ++ s7_d_5_4))) ++ ((s7_d_5_5 ++ s7_d_5_6) ++ (s7_d_5_7 ++ (s7_d_5_8 ++ s7_d_5_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := (LevelN_append (LevelN_append (LevelN_append s7_l_5_0 s7_l_5_1) (LevelN_append s7_l_5_2 (LevelN_append s7_l_5_3 s7_l_5_4))) (LevelN_append (LevelN_append s7_l_5_5 s7_l_5_6) (LevelN_append s7_l_5_7 (LevelN_append s7_l_5_8 s7_l_5_9))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_5 : 142 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6_0 : List (List Nat) := [[w29,w3,w2,w1,w0],[w3,w2,w46,w1,w0],[w38,w3,w2,w1,w0],[w9,w3,w2,w1,w0],[w19,w3,w2,w1,w0],[w3,w2,w1,w23,w0],[w18,w3,w2,w1,w0],[w7,w3,w2,w1,w0],[w27,w3,w2,w1,w0],[w25,w3,w2,w1,w0],[w3,w11,w2,w1,w0],[w3,w2,w1,w14,w0],[w6,w3,w2,w1,w0],[w22,w3,w2,w1,w0],[w3,w39,w2,w1,w0],[w40,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_0 : LevelN true s7_T 6 s7_d_6_0 := levelStep_fast (nl := 142) (nx := s7_x_5) (decHints s7_P 665 [3174494238736978144,5625242294734102753,482039107740164363,4467864064174436381,843545601097416967,775496562307537982,14659136474423894018,16193833807837663237,16167377385563365408,16216915565725613253,15625191220023655488,1009109425865012041,4701988690468786433,1083031953432705599,2166209343357250317,16428356357994049614,3320017219057815313,2300497144519135677,18301498535924670961,1243346723850399759,1447853469758394845,4980722735250739444,1112660820579286336,17685905327232458999,1170394129246602023,2387503841409060112,17429270272139391761,2260065538179814801,14159871126055272955,1014805122858930687,5185700512554874420,14128299186179889139,17434582618673049879,7219044743451439151,1216606276363965174,1895749470009692174,3319384789737746190,10591146372503578703,63910365047761455,17357933927702459139,17412028953414210260,5832973038394807297,2171630221764262703,6850360987455790927,17370363700707573698,17786139528385277841,3038297381965475680,27292989751574063,16165102003675598639,6845754211382194898,7833158738933394950,15202428608150450028,2348049963524887536,15358394440544690688,1009720427151472119,13477237139847650357,10588577716590064592,17429037171296115740,5892350914723135299,3743300603395567840,5706608148037509344,5695941522721031408,13890859498823695886,7724539732936586224,3432296107642523392,17357884449677517604,4476670323939476135,1215979531012023072,2900052084370833634,5979407156855824416,7567767896546]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6_1 : List (List Nat) := [[w3,w2,w28,w1,w0],[w33,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6_1 : LevelN true s7_T 6 s7_d_6_1 := levelStep_fast (nl := 142) (nx := s7_x_5) (decHints s7_P 76 [4287199500823186587,2751631147019596593,17311558958456103726,16300183132391169811,63913387778839348,14252399898086798083,16299161423829786878,3324551696030717425]) s7_cfg s7_l_5 s7_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_6 : List (List Nat) := (s7_d_6_0 ++ s7_d_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_6 : LevelN true s7_T 6 s7_d_6 := (LevelN_append s7_l_6_0 s7_l_6_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_6 := toC16 s7_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_6 : 18 = s7_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_d_7 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_7 : LevelN true s7_T 7 s7_d_7 := levelStep_fast (nl := 18) (nx := s7_x_6) (decHints s7_P 24 [13166488708623548855,2651146602134811177,50502350274]) s7_cfg s7_l_6 s7_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_x_7 := toC16 s7_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_n_7 : 1 = s7_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 8 := lowSearch s7_B s7_l_7 (by decide +kernel)

def s8_T : Nat := 4485090715960753726
def s8_R : List Nat := [0,1,2]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (6148914691236517205,3,[1,2],false) := mkSlice (w := 0) s8_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(6148914691236517205,3,[1,2],false)]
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
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,4,5],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,16,32]
def s8_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 3 5 2 4 341 1023 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_d_3 : List (List Nat) := [[w3,w2,w1]]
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

def s9_T : Nat := 7957419012188434030
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (17361641481138401520,3,[0,1],false) := mkSlice (w := 4) s9_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(17361641481138401520,3,[0,1],false)]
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
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,32,64]
def s9_QM : List Nat := [1,128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 3 5 2 4 341 1023 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_d_3 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [480]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 2016517502770355196
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (6148914691236517205,4,[2,1,3],false) := mkSlice (w := 0) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_1 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_2 : SliceProp true s10_R s10_T (3689348814741910323,4,[2,3,0],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_3 : SliceProp true s10_R s10_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s10_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_s_4 : SliceProp true s10_R s10_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s10_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(6148914691236517205,4,[2,1,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[2,3,0],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s10_s_0
  · exact s10_s_1
  · exact s10_s_2
  · exact s10_s_3
  · exact s10_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(0,[(1,0,2)]),(1,[]),(1,[(1,0,1)]),(1,[(1,0,2)]),(2,[]),(2,[(0,1,2)]),(2,[(2,1,2)]),(3,[]),(3,[(0,0,2)]),(3,[(3,0,2)]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,4,5,6,7,8,9,11,12],[0,1,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,16,32,64,128,256,512,2048,4096]
def s10_QM : List Nat := [1,2,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 13 13 63 10 6 64 18300341342965825 1152921504606846975 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_P : List (List Nat) := [[0,3,6,12,9,13,14,7,15,8,16,17,18,24,10,11],[19,21,22,4,1,20,23,5,25,26,2,27,28]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_3 : List (List Nat) := [[w150,w2,w1,w0],[w115,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_3 : 2 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_4 : List (List Nat) := [[w27,w2,w1,w14,w0],[w40,w27,w2,w1,w0],[w33,w27,w2,w1,w0],[w25,w2,w1,w14,w0],[w40,w25,w2,w1,w0],[w33,w25,w2,w1,w0],[w48,w2,w1,w14,w0],[w49,w2,w1,w14,w0],[w40,w3,w1,w14,w0],[w33,w3,w2,w14,w0],[w3,w2,w1,w80,w0],[w251,w3,w2,w1,w0],[w252,w3,w2,w1,w0],[w3,w2,w1,w121,w0],[w253,w3,w2,w1,w0],[w3,w2,w254,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 2) (nx := s10_x_3) (decHints s10_P 12 [1168835174736]) s10_cfg s10_l_3 s10_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_4 : 16 = s10_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_5 : List (List Nat) := [[w27,w2,w1,w0],[w25,w2,w1,w0],[w3,w2,w1,w14,w0],[w3,w2,w1,w0,w122],[w40,w3,w2,w1,w0],[w3,w2,w1,w0,w16],[w33,w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_5 : LevelN true s10_T 5 s10_d_5 := levelStep_fast (nl := 16) (nx := s10_x_4) (decHints s10_P 145 [3726222313785858528,3716799728223510915,12725838337289702155,4774064803758014725,14639851894017762994,2525992935355515698,12980219719827800899,2464074486536880830,2531358345974202292,13979472603454170124,3767175017390088881,68]) s10_cfg s10_l_4 s10_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_5 := toC16 s10_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_5 : 7 = s10_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_d_6 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_6 : LevelN true s10_T 6 s10_d_6 := levelStep_fast (nl := 7) (nx := s10_x_5) (decHints s10_P 26 [9394791741050064912,1605404026118722]) s10_cfg s10_l_5 s10_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_x_6 := toC16 s10_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_n_6 : 1 = s10_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T : Nat := 1799778463527868666
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (18374966859414961920,5,[0,1,2],false) := mkSlice (w := 8) s11_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(18374966859414961920,5,[0,1,2],false)]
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
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,6,11,12],[0,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,64,2048,4096]
def s11_QM : List Nat := [1,4,256,512,1024,8192,16384,32768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 255 4 8 256 16843009 4294967295 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_d_5 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_5 : LevelN true s11_T 5 s11_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [36832]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_x_5 := toC16 s11_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_n_5 : 1 = s11_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T : Nat := 167761645959119444
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (3689348814741910323,5,[0,3,2],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(3689348814741910323,5,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s12_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,4,9],[0,1,3,5,8,10,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,16,512]
def s12_QM : List Nat := [1,2,8,32,256,1024,2048,4096,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 511 3 9 512 262657 134217727 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_d_5 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [49120]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 16782920098433788136
def s13_R : List Nat := [0,1,2]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := []
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,5,6],[1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,32,64]
def s13_QM : List Nat := [2,4,16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 0 0 7 3 3 8 73 511 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_P : List (List Nat) := []
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_d_3 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 0 []) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 434041037028460038
def s14_R : List Nat := [0,1,2]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (1085102592571150095,3,[0,1],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(1085102592571150095,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s14_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,2],[0,3,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,4]
def s14_QM : List Nat := [1,8,32,64]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 15 2 4 16 17 255 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_d_3 : List (List Nat) := [[w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [480]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_x_3 := toC16 s14_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_n_3 : 1 = s14_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T : Nat := 161569101980762686
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (12297829382473034410,4,[1,2,3],true) := mkSlice (w := 1) s15_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s15_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (3689348814741910323,3,[0,2,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (1085102592571150095,3,[0,1,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(12297829382473034410,4,[1,2,3],true),(6148914691236517205,4,[1,2,3],false),(71777214294589695,4,[0,1,2],false),(3689348814741910323,3,[0,2,3],false),(1085102592571150095,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
  · exact s15_s_3
  · exact s15_s_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,4,5,9],[0,7,8,11,12,13])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,16,32,512]
def s15_QM : List Nat := [1,128,256,2048,4096,8192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 5 5 63 6 6 64 1090785345 68719476735 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_P : List (List Nat) := [[0,2,1,3,5,4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_3 : List (List Nat) := [[w255,w3,w2,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_4 : List (List Nat) := [[w3,w2,w1,w14,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 1) (nx := s15_x_3) (decHints s15_P 5 [267040]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_4 : 1 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_d_5 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 1) (nx := s15_x_4) (decHints s15_P 14 [1527902111824617952,94]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_n_5 : 1 = s15_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T : Nat := 16784608974064249070
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s16_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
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
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,11,13,14],[0,9,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,2048,8192,16384]
def s16_QM : List Nat := [1,512,1024,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 15 5 4 16 69905 1048575 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_d_4 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_4 : LevelN true s16_T 4 s16_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [736]) s16_cfg (LevelN_nil true s16_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_x_4 := toC16 s16_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_n_4 : 1 = s16_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 5 := lowSearch s16_B s16_l_4 (by decide +kernel)

def s17_T : Nat := 283168147373949934
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s17_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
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
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,5,6,8,9],[0,4,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,32,64,256,512]
def s17_QM : List Nat := [1,16,2048,4096,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 63 5 6 64 17043521 1073741823 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_d_4 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [1504]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_x_4 := toC16 s17_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_n_4 : 1 = s17_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 499344228072949486
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(1085102592571150095,4,[0,1,3],false)]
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
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[3,5,6,9,10],[4,11,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [8,32,64,512,1024]
def s18_QM : List Nat := [16,2048,8192,16384]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 15 5 4 16 69905 1048575 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_d_4 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 17213583384201326306
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (1085102592571150095,3,[3,0,1],false) := mkSlice (w := 0) s19_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(1085102592571150095,3,[3,0,1],false)]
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
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,11,13,14],[2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,2048,8192,16384]
def s19_QM : List Nat := [4,8,16,256,4096]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 31 4 5 32 33825 1048575 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_d_3 : List (List Nat) := [[w3,w2,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_n_3 : 1 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 157437403570590844
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (3689348814741910323,8,[0,4,2,3],false) := mkSlice (w := 0) s20_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_1 : SliceProp true s20_R s20_T (71777214294589695,7,[0,4,1,2],false) := mkSlice (w := 0) s20_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_2 : SliceProp true s20_R s20_T (1085102592571150095,6,[4,0,1,3],false) := mkSlice (w := 0) s20_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_3 : SliceProp true s20_R s20_T (18374966859414961920,6,[0,1,2,4],false) := mkSlice (w := 8) s20_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_4 : SliceProp true s20_R s20_T (12297829382473034410,6,[4,1,2,3],false) := mkSlice (w := 1) s20_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_5 : SliceProp true s20_R s20_T (18446462603027742720,5,[2,3,1,0],true) := mkSlice (w := 16) s20_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_6 : SliceProp true s20_R s20_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s20_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_7 : SliceProp true s20_R s20_T (281470681808895,5,[1,2,3,0],false) := mkSlice (w := 0) s20_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_s_8 : SliceProp true s20_R s20_T (17361641481138401520,4,[4,0,1,3],true) := mkSlice (w := 4) s20_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(3689348814741910323,8,[0,4,2,3],false),(71777214294589695,7,[0,4,1,2],false),(1085102592571150095,6,[4,0,1,3],false),(18374966859414961920,6,[0,1,2,4],false),(12297829382473034410,6,[4,1,2,3],false),(18446462603027742720,5,[2,3,1,0],true),(6148914691236517205,5,[1,2,3,4],false),(281470681808895,5,[1,2,3,0],false),(17361641481138401520,4,[4,0,1,3],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s20_s_0
  · exact s20_s_1
  · exact s20_s_2
  · exact s20_s_3
  · exact s20_s_4
  · exact s20_s_5
  · exact s20_s_6
  · exact s20_s_7
  · exact s20_s_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(2,0,2)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,4)]),(0,[(0,0,2),(1,1,4),(2,1,3)]),(0,[(0,0,2),(2,1,4)]),(0,[(0,0,2),(2,1,4),(1,1,3)]),(0,[(1,1,3),(2,0,2)]),(0,[(1,1,3),(0,0,2)]),(0,[(1,1,3),(3,0,2)]),(0,[(0,0,2),(2,1,3)]),(0,[(0,0,2),(3,1,3)]),(0,[(0,0,2),(0,1,3)]),(0,[(2,1,3),(2,0,2)]),(0,[(2,1,3),(3,0,2)]),(0,[(1,0,2)]),(0,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,0,4),(1,0,2)]),(0,[(1,2,3),(1,0,2)]),(0,[(1,1,2),(0,0,4)]),(0,[(1,1,2),(1,0,2)]),(0,[(0,0,1),(1,2,4)]),(0,[(2,1,2),(2,0,4),(1,0,2)]),(0,[(1,0,2),(2,1,2)]),(0,[(2,0,1),(1,2,4)]),(0,[(1,0,2),(0,1,4)]),(0,[(1,0,2),(3,1,4)]),(0,[(1,1,3),(1,0,2)]),(0,[(1,0,2),(2,1,3)]),(0,[(1,0,2),(3,1,3)]),(0,[(1,0,2),(0,1,3)]),(0,[(2,0,2),(1,3,4)]),(0,[(0,0,1),(3,2,4)]),(0,[(2,0,2),(1,1,4)]),(0,[(2,0,2),(1,1,4),(2,1,2)]),(0,[(2,0,1),(3,2,4)]),(0,[(2,0,2),(2,1,4)]),(0,[(2,0,2),(2,1,4),(1,1,2)]),(0,[(1,2,3),(2,0,2)]),(0,[(1,1,2),(2,0,2)]),(0,[(2,1,2),(2,0,2)]),(0,[(2,0,2),(3,1,3)]),(0,[(2,0,2),(0,1,3)]),(0,[(3,0,2)]),(0,[(3,0,2),(0,0,3)]),(0,[(3,0,2),(2,0,3)]),(0,[(3,0,2),(1,3,4)]),(0,[(3,0,2),(1,2,3)]),(0,[(3,0,2),(3,2,3)]),(0,[(3,0,2),(3,3,4)]),(0,[(1,0,1),(2,2,4)]),(0,[(3,0,2),(1,1,4)]),(0,[(3,0,2),(0,0,1)]),(0,[(3,0,2),(2,0,1)]),(0,[(3,0,2),(1,1,2)]),(0,[(3,0,2),(2,1,2)]),(0,[(3,0,2),(3,1,3)]),(0,[(3,0,2),(0,1,3)]),(0,[(3,0,2),(2,1,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(3,0,2),(1,1,3),(0,0,5)]),(0,[(2,1,3),(2,0,4),(3,0,2)]),(0,[(1,0,3)]),(0,[(1,0,3),(3,2,4)]),(0,[(0,1,2),(2,0,4),(1,0,3)]),(0,[(0,1,2),(3,0,3)]),(0,[(1,0,3),(0,1,2)]),(0,[(1,0,3),(3,1,2)]),(0,[(1,0,3),(2,1,2)]),(0,[(0,1,2),(2,0,3)]),(0,[(1,1,2),(3,0,3)]),(0,[(1,1,2),(1,0,3)]),(0,[(1,1,2),(2,0,3)]),(0,[(3,1,2),(3,0,3)]),(0,[(3,1,2),(2,0,3)]),(0,[(2,1,2),(3,0,3)]),(0,[(2,1,2),(2,0,3)]),(0,[(1,0,3),(0,1,4)]),(0,[(1,0,3),(3,1,4)]),(0,[(2,0,3)]),(0,[(2,0,3),(1,2,4)]),(0,[(2,0,3),(1,1,4)]),(0,[(2,0,3),(1,1,4),(2,1,2)]),(0,[(2,0,3),(2,1,4)]),(0,[(2,0,3),(2,1,4),(1,1,2)]),(0,[(0,1,2),(0,0,3)]),(0,[(1,1,2),(0,0,3)]),(0,[(3,1,2),(0,0,3)]),(0,[(2,1,2),(0,0,3)]),(0,[(2,0,1),(0,0,1)]),(0,[(2,0,1)]),(0,[(0,0,1)]),(0,[(0,0,1),(2,2,4)]),(0,[(0,0,1),(1,3,4)]),(0,[(1,0,1),(0,0,1)]),(0,[(1,2,3),(2,0,1)]),(0,[(1,2,3),(0,0,1)]),(0,[(1,2,3),(3,0,1)]),(0,[(0,0,1),(3,2,3)]),(0,[(0,0,1),(2,2,3)]),(0,[(0,0,1),(0,2,3)]),(0,[(2,2,3),(2,0,1)]),(0,[(2,2,3),(3,0,1)]),(0,[(1,1,2),(0,0,1)]),(0,[(1,1,2),(3,0,1)]),(0,[(0,0,1),(3,1,2)]),(0,[(1,1,3),(0,0,1)]),(0,[(1,0,1)]),(0,[(1,2,3),(1,0,1)]),(0,[(1,0,1),(1,2,3),(0,0,5)]),(0,[(1,0,1),(3,2,3)]),(0,[(1,0,1),(2,2,3)]),(0,[(1,0,1),(0,2,3)]),(0,[(2,2,3),(2,1,4),(1,0,1)]),(0,[(0,1,2),(1,0,1)]),(0,[(1,0,1),(2,1,2)]),(0,[(1,0,1),(3,3,4)]),(0,[(1,0,1),(3,3,4),(0,1,2)]),(0,[(1,0,1),(1,1,2)]),(0,[(1,0,1),(3,3,4),(2,1,2)]),(0,[(1,0,1),(3,2,4)]),(0,[(1,0,1),(2,1,3)]),(0,[(1,2,3),(2,0,1),(1,2,5)]),(0,[(2,0,1),(1,2,4),(2,2,3)]),(0,[(2,0,1),(2,2,4)]),(0,[(2,0,1),(1,3,4)]),(0,[(2,0,1),(3,0,1)]),(0,[(3,0,1),(2,0,1),(0,2,5)]),(0,[(3,0,1),(2,0,1),(0,3,5)]),(0,[(1,2,3),(3,0,4)]),(0,[(2,0,1),(3,2,3)]),(0,[(2,0,1),(0,2,3)]),(0,[(0,1,2),(2,0,1)]),(0,[(2,1,2),(2,0,1)]),(0,[(2,1,3),(2,0,1)]),(0,[(3,0,1)]),(0,[(3,0,1),(1,2,4)]),(0,[(3,0,1),(0,0,2)]),(0,[(3,0,1),(2,0,2)]),(0,[(3,0,1),(3,1,2)]),(0,[(3,0,1),(3,2,4)]),(0,[(3,0,1),(0,0,3)]),(0,[(3,0,1),(2,0,3)]),(0,[(3,0,1),(1,1,3)]),(0,[(3,0,1),(3,1,3)]),(0,[(3,0,1),(3,2,3)]),(0,[(3,0,1),(0,2,3)]),(0,[(1,2,3),(3,0,1),(1,2,5)]),(0,[(3,0,1),(1,2,4),(2,2,3)]),(0,[(1,2,3),(0,0,4),(3,0,1)]),(0,[(3,0,1),(2,2,3),(1,1,5)]),(0,[(3,0,1),(2,1,2)]),(0,[(1,1,3),(3,2,4)]),(0,[(1,2,3)]),(0,[(1,2,3),(0,0,4),(1,0,1),(0,3,6)]),(0,[(1,2,3),(0,0,4),(1,1,2)]),(0,[(1,2,3),(0,0,4),(3,1,2)]),(0,[(1,2,3),(0,0,4),(2,1,2)]),(0,[(1,2,3),(0,0,4),(0,1,2)]),(0,[(1,2,3),(3,0,4),(1,1,2)]),(0,[(1,2,3),(3,0,4),(3,1,2)]),(0,[(1,2,3),(3,0,4),(2,1,2)]),(0,[(1,2,3),(3,0,4),(0,1,2)]),(0,[(1,2,3),(1,1,2)]),(0,[(1,2,3),(0,1,4),(1,1,2)]),(0,[(1,2,3),(2,1,2)]),(0,[(1,2,3),(3,1,4),(2,1,2)]),(0,[(1,2,3),(0,1,4)]),(0,[(1,2,3),(3,1,4)]),(0,[(2,2,3),(2,0,4)]),(0,[(2,2,3)]),(0,[(2,2,3),(1,1,4)]),(0,[(2,2,3),(2,1,4)]),(0,[(0,1,2)]),(0,[(0,1,2),(2,0,4)]),(0,[(2,1,2)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,3),(0,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(3,0,4)]),(0,[(1,1,2),(3,0,4),(1,0,1)]),(0,[(1,1,2),(3,3,4)]),(0,[(1,1,2),(2,1,2)]),(0,[(1,1,2),(2,1,3)]),(0,[(3,1,2),(2,0,4)]),(0,[(3,1,2)]),(0,[(3,1,2),(2,1,2)]),(0,[(2,1,3),(3,1,2)]),(0,[(2,1,2),(1,0,4)]),(0,[(2,1,2),(2,0,4)]),(0,[(2,1,2),(1,3,4)]),(0,[(1,1,3),(2,1,2)]),(0,[(1,1,3)]),(0,[(2,1,3),(2,0,4)]),(0,[(2,1,3)]),(0,[(2,1,3),(1,2,4)]),(1,[]),(1,[(0,0,3),(1,1,4)]),(1,[(2,0,1),(0,3,4)]),(1,[(0,0,3),(2,1,4)]),(1,[(0,0,1),(0,3,4)]),(1,[(0,0,3)]),(1,[(1,0,3)]),(1,[(3,1,3)]),(1,[(0,1,3)]),(1,[(1,1,3),(0,0,4)]),(1,[(2,1,3),(2,0,4)]),(1,[(1,0,3),(0,1,4)]),(1,[(1,0,3),(3,1,4)]),(1,[(2,0,3)]),(1,[(0,0,1),(3,3,4)]),(1,[(2,0,3),(1,1,4)]),(1,[(2,0,1),(3,3,4)]),(1,[(2,0,3),(2,1,4)]),(1,[(3,0,3),(1,2,4)]),(1,[(3,0,3)]),(1,[(3,0,3),(2,1,4)]),(1,[(3,0,3),(0,0,1)]),(1,[(3,0,3),(1,1,4)]),(1,[(2,0,1),(3,0,3)]),(1,[(0,1,3),(2,0,4)]),(1,[(1,1,3)]),(1,[(3,1,3),(2,0,4)]),(1,[(2,1,3)]),(1,[(0,0,1),(1,3,4)]),(1,[(0,1,3),(1,0,4)]),(1,[(1,1,3),(3,0,4)]),(1,[(2,1,3),(1,0,4)]),(1,[(2,0,1),(0,0,1)]),(1,[(0,0,1),(2,3,4)]),(1,[(0,0,1)]),(1,[(0,0,1),(1,0,1)]),(1,[(3,0,1)]),(1,[(1,0,1)]),(1,[(0,0,3),(1,0,1)]),(1,[(1,0,1),(1,1,3)]),(1,[(1,0,1),(0,3,4),(1,1,3)]),(1,[(1,0,1),(0,3,4)]),(1,[(2,1,3),(1,0,1)]),(1,[(1,0,1),(3,3,4)]),(1,[(2,0,1)]),(1,[(2,0,1),(1,3,4)]),(1,[(2,0,1),(2,3,4)]),(1,[(2,0,1),(3,0,1),(1,2,5)]),(1,[(2,0,1),(3,0,1)]),(1,[(3,0,1),(1,2,4)]),(1,[(3,0,1),(1,3,4)]),(1,[(3,0,1),(3,3,4)]),(1,[(3,0,1),(1,1,3)]),(1,[(2,1,3),(3,0,1)]),(1,[(3,0,3),(1,1,3)]),(1,[(2,1,3),(3,0,3)]),(1,[(0,1,3),(1,1,3)]),(1,[(2,1,3),(1,1,3)]),(1,[(3,1,3),(2,1,3)]),(2,[]),(2,[(2,0,3)]),(2,[(1,0,3)]),(2,[(0,0,1)]),(2,[(3,0,1)]),(2,[(1,0,3),(0,1,4)]),(2,[(2,0,3),(2,1,4)]),(2,[(1,1,3)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(1,0,3),(3,1,4)]),(2,[(2,0,3),(1,1,4)]),(2,[(1,2,3)]),(2,[(3,0,2)]),(2,[(2,0,2)]),(2,[(0,0,2)]),(2,[(2,1,3)]),(2,[(0,1,3)]),(2,[(1,0,1),(0,3,4)]),(2,[(1,0,1),(3,3,4)]),(2,[(2,0,1),(1,2,4)]),(2,[(3,1,3)]),(2,[(0,0,3)]),(2,[(3,0,3)]),(3,[]),(3,[(0,0,2),(1,3,4)]),(3,[(0,0,2),(2,3,4)]),(3,[(0,0,2)]),(3,[(1,0,2)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(3,[(2,0,2)]),(3,[(3,0,2),(1,1,4)]),(3,[(3,0,2)]),(3,[(0,2,3)]),(3,[(2,2,3)]),(3,[(0,0,3)]),(3,[(1,0,3)]),(3,[(1,1,2),(1,0,3)]),(3,[(2,0,3)]),(3,[(2,0,3),(1,2,4)]),(3,[(3,0,3),(1,1,4)]),(3,[(3,0,3),(1,2,4)]),(3,[(3,0,3)]),(4,[]),(4,[(1,0,2)]),(4,[(2,0,2)]),(4,[(1,0,3)]),(4,[(2,0,3)]),(4,[(3,0,2)]),(4,[(0,0,2)]),(4,[(0,0,1)]),(4,[(2,0,1)]),(4,[(1,0,1)]),(4,[(3,2,3)]),(4,[(3,0,3)]),(4,[(3,0,3),(1,2,4)]),(4,[(0,0,3)]),(4,[(1,2,3)]),(4,[(2,2,3),(1,0,4)]),(4,[(2,2,3)]),(4,[(2,2,3),(2,0,4)]),(4,[(2,0,2),(1,2,3)]),(4,[(2,2,3),(2,0,2)]),(4,[(0,1,2)]),(4,[(2,1,2)]),(4,[(0,1,2),(1,3,4)]),(4,[(1,1,2),(0,1,2),(1,3,5)]),(4,[(0,1,2),(1,1,2)]),(4,[(1,1,2)]),(4,[(1,1,2),(0,3,4)]),(4,[(1,1,2),(3,3,4)]),(4,[(3,1,2)]),(4,[(1,1,3)]),(4,[(2,1,3)]),(4,[(1,0,2),(3,1,4)]),(4,[(0,2,3)]),(5,[]),(5,[(3,2,3)]),(6,[]),(6,[(1,0,3)]),(7,[]),(7,[(3,2,3)]),(8,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,5,6,10,12,14,16,17,18,19,21,25],[0,1,7,8,9,11,13,15,20,22,23,24,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [4,8,16,32,64,1024,4096,16384,65536,131072,262144,524288,2097152,33554432]
def s20_QM : List Nat := [1,2,128,256,512,2048,8192,32768,1048576,4194304,8388608,16777216,67108864,134217728,268435456,536870912,1073741824]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 339 339 131071 14 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,2199040032896]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,288230376151711743]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_P : List (List Nat) := [[332,255,279,299,334,336,196,338,0,301,300,275,16,256,257,197],[214,97,19,243,24,21,271,205,296,285,284,313,206,104,263,259],[264,287,262,9,258,115,1,209,22,204,315,99,3,200,5,286],[198,203,67,333,245,272,292,179,15,33,36,283,288,62,50,199],[136,202,232,302,294,221,108,118,4,6,303,291,7,223,120,45],[102,152,195,2,10,95,111,151,339,282,64,233,231,126,80,189],[90,129,59,289,290,227,96,101,175,178,345,346,51,353,356,116],[298,63,182,91,343,351,360,364,384,305,14,407,274,201,23,25],[26,215,89,94,230,240,135,107,340,344,352,365,369,370,304,226],[412,413,238,81,83,176,186,153,341,342,347,350,354,361,362,363],[371,372,211,46,388,409,431,432,439,440,445,248,276,181,8,13],[27,28,32,35,66,68,69,71,72,74,76,184,348,349,355,366],[367,368,373,374,376,380,382,280,61,224,392,400,408,92,421,422],[434,446,241,213,31,65,167,168,188,170,173,185,192,194,357,358],[359,375,377,378,381,383,260,207,261,218,387,399,402,404,416,418],[420,427,435,314,444,109,235,447,448,113,239,474,475,489,139,246],[149,518,164,166,337,58,77,78,124,125,169]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_2 : List (List Nat) := [[w17,w51,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_2 : LevelN true s20_T 2 s20_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 1) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_2 := toC16 s20_d_2
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_2 : 1 = s20_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_3 : List (List Nat) := [[w12,w17,w51,w4],[w48,w17,w51,w4],[w256,w17,w51,w4],[w3,w257,w17,w4],[w258,w3,w17,w4],[w52,w17,w0,w85],[w5,w1,w101,w85],[w71,w5,w1,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 1) (nx := s20_x_2) (decHints s20_P 2 [13761823]) s20_cfg s20_l_2 s20_n_2 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_3 : 8 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_0 : List (List Nat) := [[w154,w3,w21,w1,w0],[w154,w3,w1,w0,w4],[w15,w259,w1,w0,w4],[w15,w260,w1,w0,w4],[w15,w2,w261,w0,w4],[w15,w262,w2,w0,w4],[w15,w2,w1,w263,w4],[w153,w15,w2,w1,w4],[w15,w2,w81,w0,w4],[w58,w15,w2,w0,w4],[w15,w1,w264,w0,w4],[w70,w15,w1,w0,w4],[w265,w2,w1,w0,w4],[w266,w2,w1,w0,w4],[w38,w14,w0,w42,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_0 : LevelN true s20_T 4 s20_d_4_0 := levelStep_fast (nl := 8) (nx := s20_x_3) (decHints s20_P 0 []) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_1 : List (List Nat) := [[w38,w1,w0,w42,w86],[w12,w5,w1,w51,w4],[w12,w52,w17,w0,w4],[w5,w1,w267,w0,w4],[w12,w71,w5,w1,w4],[w5,w1,w0,w268,w4],[w5,w1,w0,w55,w4],[w3,w5,w17,w51,w4],[w3,w17,w51,w4],[w155,w3,w5,w0,w4],[w48,w52,w17,w0,w4],[w155,w3,w17,w0,w4],[w3,w17,w0,w51,w4],[w3,w52,w101,w17,w4],[w71,w3,w52,w17,w4],[w5,w1,w17,w0,w85]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_1 : LevelN true s20_T 4 s20_d_4_1 := levelStep_fast (nl := 8) (nx := s20_x_3) (decHints s20_P 18 [6855637506567830815,6904566068466163197,16571346487918695422,4394555078975]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4_2 : List (List Nat) := [[w48,w5,w1,w101,w4],[w71,w48,w5,w1,w4],[w3,w17,w87,w16,w4],[w88,w35,w3,w17,w4],[w3,w156,w17,w0,w4],[w3,w157,w1,w0,w4],[w102,w1,w0,w4,w56],[w13,w157,w1,w0,w4],[w20,w3,w269,w2,w4],[w270,w20,w3,w2,w4],[w20,w3,w271,w0,w4],[w20,w3,w272,w0,w4],[w3,w2,w273,w0,w4],[w274,w3,w2,w0,w4],[w275,w60,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4_2 : LevelN true s20_T 4 s20_d_4_2 := levelStep_fast (nl := 8) (nx := s20_x_3) (decHints s20_P 4 [47429451567]) s20_cfg s20_l_3 s20_n_3 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_4 : List (List Nat) := (s20_d_4_0 ++ (s20_d_4_1 ++ s20_d_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := (LevelN_append s20_l_4_0 (LevelN_append s20_l_4_1 s20_l_4_2))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_4 := toC16 s20_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_4 : 46 = s20_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_0 : List (List Nat) := [[w3,w2,w276,w1,w0,w89],[w277,w90,w3,w2,w1,w0],[w3,w2,w278,w1,w0,w4],[w279,w3,w2,w1,w0,w4],[w3,w2,w280,w1,w0,w4],[w281,w3,w2,w1,w0,w4],[w13,w2,w1,w103,w0,w4],[w104,w13,w2,w1,w0,w4],[w282,w3,w2,w1,w0,w4],[w3,w2,w1,w283,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_0 : LevelN true s20_T 5 s20_d_5_0 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 5 [74016]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_1 : List (List Nat) := [[w3,w2,w1,w284,w0,w4],[w285,w3,w2,w1,w0,w4],[w3,w2,w1,w286,w0,w4],[w287,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w158,w61],[w159,w3,w2,w1,w62,w0],[w3,w2,w1,w288,w0,w4],[w289,w3,w2,w1,w0,w4],[w3,w2,w290,w1,w0,w4],[w291,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_1 : LevelN true s20_T 5 s20_d_5_1 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 4 [26146]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_2 : List (List Nat) := [[w3,w21,w1,w0,w292,w4],[w293,w3,w21,w1,w0,w4],[w3,w21,w1,w0,w4,w294],[w3,w21,w1,w0,w295,w4],[w296,w72,w21,w1,w0,w4],[w91,w3,w72,w1,w0,w4],[w92,w3,w72,w21,w1,w0],[w3,w72,w21,w1,w0,w73],[w3,w72,w1,w0,w4,w73],[w297,w21,w1,w0,w4,w73],[w91,w3,w21,w1,w0,w73]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_2 : LevelN true s20_T 5 s20_d_5_2 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 12 [16083231616015610099,5582157180433457]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_3 : List (List Nat) := [[w92,w3,w1,w0,w4,w73],[w91,w92,w3,w21,w1,w0],[w91,w92,w3,w1,w0,w4],[w3,w298,w21,w1,w0,w4],[w160,w3,w21,w1,w0,w4],[w93,w21,w1,w0,w4],[w3,w21,w161,w1,w0,w4],[w3,w299,w21,w1,w0,w4],[w3,w2,w300,w1,w0,w4],[w160,w3,w2,w1,w0,w4],[w3,w2,w161,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_3 : LevelN true s20_T 5 s20_d_5_3 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 5 [26530009585]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_4 : List (List Nat) := [[w301,w3,w2,w1,w0,w4],[w3,w2,w302,w1,w0,w4],[w303,w3,w2,w1,w0,w4],[w20,w3,w2,w0,w44,w4],[w3,w2,w1,w0,w304,w4],[w305,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w306,w4],[w307,w3,w2,w1,w0,w4],[w3,w2,w1,w308,w0,w4],[w309,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_4 : LevelN true s20_T 5 s20_d_5_4 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 3 [1542]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_5 : List (List Nat) := [[w310,w3,w2,w1,w0,w4],[w311,w3,w2,w1,w0,w4],[w10,w3,w2,w312,w1,w0],[w3,w2,w313,w1,w0,w4],[w162,w22,w3,w2,w0,w4],[w314,w3,w2,w1,w0,w4],[w315,w3,w2,w1,w0,w8],[w3,w2,w1,w316,w0,w4],[w317,w3,w2,w1,w0,w4],[w53,w20,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_5 : LevelN true s20_T 5 s20_d_5_5 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 0 []) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_6 : List (List Nat) := [[w3,w2,w1,w0,w318,w4],[w319,w3,w2,w1,w0,w4],[w3,w2,w320,w1,w0,w4],[w321,w3,w2,w1,w0,w4],[w3,w2,w322,w1,w0,w4],[w323,w3,w2,w1,w0,w4],[w26,w2,w1,w0,w55,w4],[w12,w94,w2,w1,w0,w4],[w163,w123,w3,w2,w0,w4],[w324,w15,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_6 : LevelN true s20_T 5 s20_d_5_6 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 6 [50389603]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_7 : List (List Nat) := [[w15,w2,w325,w1,w0,w4],[w326,w15,w2,w1,w0,w4],[w15,w327,w2,w1,w0,w4],[w328,w15,w2,w1,w0,w4],[w15,w2,w1,w329,w0,w4],[w330,w15,w2,w1,w0,w4],[w15,w331,w2,w1,w0,w4],[w332,w15,w2,w1,w0,w4],[w15,w2,w1,w0,w333,w4],[w334,w15,w2,w1,w0,w4],[w15,w335,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_7 : LevelN true s20_T 5 s20_d_5_7 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 6 [13762558052138335]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_8 : List (List Nat) := [[w15,w11,w2,w1,w0,w4],[w15,w2,w1,w14,w0,w4],[w6,w15,w2,w1,w0,w4],[w22,w15,w2,w1,w0,w4],[w15,w39,w2,w1,w0,w4],[w15,w2,w1,w0,w122,w4],[w164,w15,w2,w1,w0,w4],[w40,w15,w2,w1,w0,w4],[w15,w2,w28,w1,w0,w4],[w15,w2,w1,w0,w16,w4],[w35,w15,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_8 : LevelN true s20_T 5 s20_d_5_8 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 8 [17478216163938008879,4110040838]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_9 : List (List Nat) := [[w33,w15,w2,w1,w0,w4],[w94,w2,w1,w0,w4,w30],[w26,w2,w1,w0,w42,w4],[w336,w94,w2,w1,w0,w4],[w3,w2,w337,w1,w0,w4],[w338,w3,w2,w1,w0,w4],[w3,w2,w339,w1,w0,w4],[w340,w3,w2,w1,w0,w4],[w3,w2,w165,w1,w0,w4],[w341,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_9 : LevelN true s20_T 5 s20_d_5_9 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 5 [13466073663]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_10 : List (List Nat) := [[w3,w2,w342,w1,w0,w4],[w166,w3,w2,w1,w0,w4],[w13,w2,w1,w0,w30,w8],[w10,w13,w2,w1,w0,w30],[w3,w2,w1,w0,w42,w8],[w10,w3,w2,w1,w0,w42],[w38,w2,w1,w0,w42,w4],[w3,w2,w14,w0,w42,w4],[w22,w3,w2,w0,w42,w4],[w3,w2,w1,w0,w343,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_10 : LevelN true s20_T 5 s20_d_5_10 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 9 [2589973461071880000,103096799]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_11 : List (List Nat) := [[w344,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w42,w86],[w105,w3,w2,w1,w0,w42],[w3,w2,w14,w0,w167,w4],[w3,w2,w1,w0,w345,w4],[w346,w3,w2,w1,w0,w4],[w3,w2,w347,w1,w0,w4],[w348,w3,w2,w1,w0,w4],[w168,w38,w2,w1,w0,w4],[w38,w2,w106,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_11 : LevelN true s20_T 5 s20_d_5_11 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 2 [24943]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_12 : List (List Nat) := [[w3,w2,w1,w349,w0,w4],[w350,w3,w2,w1,w0,w4],[w10,w38,w2,w106,w1,w0],[w3,w2,w351,w45,w0,w4],[w169,w3,w2,w107,w0,w4],[w12,w52,w5,w1,w0,w4],[w12,w5,w1,w17,w0,w4],[w12,w74,w5,w1,w0,w4],[w12,w108,w5,w1,w0,w4],[w12,w5,w1,w0,w87,w4],[w12,w88,w5,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_12 : LevelN true s20_T 5 s20_d_5_12 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 10 [4251240677212992399,6552879154347946815]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_13 : List (List Nat) := [[w12,w5,w1,w0,w16,w4],[w12,w35,w5,w1,w0,w4],[w31,w2,w1,w0,w55,w4],[w12,w75,w2,w1,w0,w4],[w2,w46,w1,w0,w55,w4],[w38,w2,w1,w0,w55,w4],[w352,w2,w1,w0,w55,w4],[w3,w2,w1,w0,w353,w4],[w354,w3,w2,w1,w0,w4],[w3,w2,w355,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_13 : LevelN true s20_T 5 s20_d_5_13 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 8 [3455667531887099789,550]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_14 : List (List Nat) := [[w356,w3,w2,w1,w0,w4],[w3,w5,w1,w51,w4],[w3,w52,w5,w17,w0,w4],[w3,w52,w17,w0,w4],[w48,w5,w1,w17,w0,w4],[w74,w3,w5,w17,w0,w4],[w3,w1,w17,w0,w87,w4],[w88,w3,w1,w17,w0,w4],[w3,w5,w17,w0,w16,w4],[w35,w3,w5,w17,w0,w4],[w3,w5,w1,w101,w17,w4],[w71,w3,w5,w1,w17,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_14 : LevelN true s20_T 5 s20_d_5_14 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 51 [12857558070009519067,4550593231268296432,807256222472609276,17343559455550255199,17464893321418018648,10307485053255617366,8714668381781293239,13669989835395456907,115406876399352]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_15 : List (List Nat) := [[w71,w3,w5,w1,w4],[w74,w108,w3,w5,w0,w4],[w74,w3,w1,w0,w87,w4],[w88,w74,w3,w1,w0,w4],[w108,w3,w5,w0,w16,w4],[w357,w3,w5,w1,w0,w4],[w3,w5,w1,w358,w0,w4],[w13,w5,w1,w0,w4],[w3,w156,w5,w1,w0,w4],[w170,w3,w5,w1,w0,w4],[w3,w5,w171,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_15 : LevelN true s20_T 5 s20_d_5_15 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 11 [15976718068188856799,241381200672984]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_16 : List (List Nat) := [[w3,w359,w5,w1,w0,w4],[w166,w3,w5,w1,w0,w4],[w3,w5,w165,w1,w0,w4],[w360,w3,w5,w1,w0,w4],[w76,w3,w5,w1,w0,w4],[w3,w2,w361,w1,w0,w4],[w170,w3,w2,w1,w0,w4],[w75,w3,w2,w1,w0,w86],[w105,w75,w3,w2,w1,w0],[w75,w3,w2,w1,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_16 : LevelN true s20_T 5 s20_d_5_16 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 7 [2591555479073139851,8]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_17 : List (List Nat) := [[w10,w75,w3,w2,w1,w0],[w31,w13,w2,w1,w0,w8],[w10,w31,w13,w2,w1,w0],[w3,w2,w171,w1,w0,w4],[w362,w3,w2,w1,w0,w4],[w172,w3,w2,w1,w0,w4],[w3,w173,w2,w1,w0,w4],[w2,w363,w1,w0,w4,w56],[w57,w2,w1,w0,w4,w56],[w13,w2,w1,w0,w56,w86]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_17 : LevelN true s20_T 5 s20_d_5_17 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 12 [17480987718303019556,324637]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_18 : List (List Nat) := [[w105,w13,w2,w1,w0,w56],[w13,w2,w1,w0,w4,w364],[w365,w13,w2,w1,w0,w4],[w13,w2,w1,w0,w56,w8],[w10,w13,w2,w1,w0,w56],[w57,w13,w102,w1,w0,w4],[w13,w2,w102,w1,w0,w4],[w13,w102,w1,w0,w4],[w366,w13,w2,w1,w0,w4],[w57,w367,w13,w1,w0,w4],[w57,w13,w2,w1,w0,w86]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_18 : LevelN true s20_T 5 s20_d_5_18 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 12 [17418110559075340511,490097631944600]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_19 : List (List Nat) := [[w105,w57,w13,w2,w1,w0],[w57,w13,w2,w1,w0,w8],[w10,w57,w13,w2,w1,w0],[w172,w13,w2,w1,w0,w4],[w13,w173,w2,w1,w0,w4],[w368,w20,w3,w2,w0,w4],[w20,w3,w369,w2,w0,w4],[w370,w20,w3,w2,w0,w4],[w20,w371,w3,w2,w0,w4],[w372,w20,w3,w2,w0,w4],[w20,w3,w2,w373,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_19 : LevelN true s20_T 5 s20_d_5_19 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 11 [10012147502997061876,10650058977759]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_20 : List (List Nat) := [[w374,w20,w3,w2,w0,w4],[w20,w3,w375,w2,w0,w4],[w376,w20,w3,w2,w0,w4],[w20,w3,w2,w0,w377,w4],[w378,w20,w3,w2,w0,w4],[w20,w3,w2,w379,w0,w4],[w20,w29,w3,w2,w0,w4],[w20,w3,w2,w46,w0,w4],[w20,w38,w3,w2,w0,w4],[w20,w9,w3,w2,w0,w4],[w20,w27,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_20 : LevelN true s20_T 5 s20_d_5_20 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 0 []) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_21 : List (List Nat) := [[w20,w25,w3,w2,w0,w4],[w20,w3,w39,w2,w0,w4],[w20,w3,w2,w0,w122,w4],[w164,w20,w3,w2,w0,w4],[w20,w40,w3,w2,w0,w4],[w3,w2,w41,w174,w0,w4],[w3,w380,w60,w1,w0,w8],[w381,w3,w60,w1,w0,w4],[w3,w60,w1,w382,w0,w4],[w95,w3,w60,w1,w0,w4],[w124,w175,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_21 : LevelN true s20_T 5 s20_d_5_21 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 6 [852293795007101839,672223]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5_22 : List (List Nat) := [[w176,w125,w2,w1,w0,w4],[w126,w3,w2,w383,w1,w4],[w126,w3,w384,w2,w1,w4],[w385,w3,w2,w1,w0,w4],[w386,w3,w2,w1,w0,w4],[w3,w387,w1,w77,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5_22 : LevelN true s20_T 5 s20_d_5_22 := levelStep_fast (nl := 46) (nx := s20_x_4) (decHints s20_P 1 [2]) s20_cfg s20_l_4 s20_n_4 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_5 : List (List Nat) := ((((s20_d_5_0 ++ s20_d_5_1) ++ (s20_d_5_2 ++ (s20_d_5_3 ++ s20_d_5_4))) ++ ((s20_d_5_5 ++ (s20_d_5_6 ++ s20_d_5_7)) ++ (s20_d_5_8 ++ (s20_d_5_9 ++ s20_d_5_10)))) ++ (((s20_d_5_11 ++ (s20_d_5_12 ++ s20_d_5_13)) ++ (s20_d_5_14 ++ (s20_d_5_15 ++ s20_d_5_16))) ++ ((s20_d_5_17 ++ (s20_d_5_18 ++ s20_d_5_19)) ++ (s20_d_5_20 ++ (s20_d_5_21 ++ s20_d_5_22)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s20_l_5_0 s20_l_5_1) (LevelN_append s20_l_5_2 (LevelN_append s20_l_5_3 s20_l_5_4))) (LevelN_append (LevelN_append s20_l_5_5 (LevelN_append s20_l_5_6 s20_l_5_7)) (LevelN_append s20_l_5_8 (LevelN_append s20_l_5_9 s20_l_5_10)))) (LevelN_append (LevelN_append (LevelN_append s20_l_5_11 (LevelN_append s20_l_5_12 s20_l_5_13)) (LevelN_append s20_l_5_14 (LevelN_append s20_l_5_15 s20_l_5_16))) (LevelN_append (LevelN_append s20_l_5_17 (LevelN_append s20_l_5_18 s20_l_5_19)) (LevelN_append s20_l_5_20 (LevelN_append s20_l_5_21 s20_l_5_22)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_5 : 238 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_0 : List (List Nat) := [[w37,w3,w2,w1,w0,w89],[w388,w3,w2,w1,w0,w89],[w90,w3,w2,w1,w0,w36],[w90,w3,w2,w1,w0,w389],[w390,w3,w2,w1,w0,w4],[w391,w3,w2,w1,w0,w4],[w13,w2,w1,w23,w0,w4],[w3,w2,w1,w103,w0,w16,w4],[w104,w3,w2,w1,w0,w16,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_0 : LevelN true s20_T 6 s20_d_6_0 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 164 [2148495263613620132,14480392615382659761,14482766187392377958,17631675004841275677,1010130896198519752,17571155762271671654,3338206616277171680,15657065230147474447,4680292585801063923,15418146048119083953,1445481921061686879,2469115267308064609,2477298760346582916,13699751487320705894,1228910341119874228,17799342775198698308,4606093934184256498,48]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_1 : List (List Nat) := [[w3,w2,w1,w23,w0,w109,w4],[w110,w3,w2,w1,w23,w0,w4],[w63,w2,w1,w23,w0,w4],[w3,w2,w1,w103,w0,w8],[w64,w2,w1,w23,w0,w4],[w104,w10,w3,w2,w1,w0],[w3,w2,w1,w392,w0,w4],[w3,w2,w1,w393,w0,w4],[w3,w2,w1,w0,w127,w4,w61]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_1 : LevelN true s20_T 6 s20_d_6_1 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 110 [1798678388671730412,35101116215882769,4932586668454654737,3594277489901587911,10340582690934943747,7365112053839720322,2390760332068899571,2478127819671617409,7119067581323293542,2]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_2 : List (List Nat) := [[w3,w2,w1,w62,w0,w127,w4],[w18,w3,w2,w1,w0,w158,w4],[w159,w18,w3,w2,w1,w0,w4],[w3,w2,w1,w62,w0,w4,w61],[w3,w2,w1,w0,w16,w4,w61],[w10,w3,w2,w1,w0,w61],[w3,w2,w1,w62,w0,w16,w4],[w3,w2,w1,w62,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_2 : LevelN true s20_T 6 s20_d_6_2 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 63 [919885468838030530,17313750124089123830,4908975010485638166,17586926010860970207,1006347810362251235,1894060370]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_3 : List (List Nat) := [[w18,w3,w2,w1,w0,w109,w4],[w110,w18,w3,w2,w1,w0,w4],[w18,w3,w2,w1,w177,w0,w4],[w3,w2,w1,w177,w0,w4],[w18,w178,w3,w2,w1,w0,w4],[w178,w3,w2,w1,w0,w4],[w3,w21,w1,w0,w394,w4],[w395,w3,w21,w1,w0,w4],[w3,w72,w21,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_3 : LevelN true s20_T 6 s20_d_6_3 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 135 [16087108516670879222,2418465955213420801,2752034946577659937,1306501417393349730,7072361368232344312,8043461894094151686,4332708499735573719,13094338541979972639,17391688028663428805,12640578322799129101,6596704232403105477,17782585638735364443,3521554384266685478,3593653449473312177,2160671434277358642,6587759493449826752,4564667120849121375,63083371573478908]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_4 : List (List Nat) := [[w3,w21,w1,w0,w4,w73],[w91,w3,w21,w1,w0,w4],[w92,w3,w21,w1,w0,w4],[w3,w21,w1,w0,w4,w36],[w37,w3,w21,w1,w0,w4],[w3,w396,w2,w1,w0,w4],[w7,w111,w2,w1,w0,w4],[w397,w3,w2,w1,w0,w4],[w7,w93,w2,w1,w0,w4],[w128,w3,w2,w1,w0,w4,w398]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_4 : LevelN true s20_T 6 s20_d_6_4 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 212 [4836290069898981695,16083533905343557855,6409905623992841520,17376572921759527263,6587740904649483021,10102572415172337516,6564217191906802751,17514239403275021420,16097823775541444400,17524685787564473345,7137626052425110285,6871204869124337887,3683367465793887728,4039560595092402271,4258311143517909868,16099511009066464177,1111278836479539248,12788805437427051263,13344411280189690546,9449437905539151557,1004621681427085487,16075142993764574861,13472288812408305872,13471470654490161375,16083276762230681826,12657639582772296144,7975630921339642249,12614847606933557518,10334351089250654974,15050764069072328957,345530201435]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_5 : List (List Nat) := [[w128,w3,w2,w1,w399,w0,w4],[w129,w2,w1,w0,w44,w4],[w400,w3,w2,w1,w0,w4],[w3,w2,w41,w0,w44,w4,w8],[w10,w3,w2,w0,w44,w4,w8],[w3,w2,w1,w0,w179,w4,w8],[w3,w2,w1,w0,w179,w4],[w3,w2,w1,w0,w401,w4],[w43,w10,w3,w2,w0,w44,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_5 : LevelN true s20_T 6 s20_d_6_5 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 91 [1293095077400700752,9993409473825297732,15050838800209416737,13599941101703103228,9331985689472273599,1234657434137690591,12647820900950674930,9678322558136207,54258]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_6 : List (List Nat) := [[w10,w3,w2,w180,w1,w0,w4],[w3,w2,w180,w1,w0,w4],[w3,w2,w1,w0,w402,w4],[w3,w2,w1,w403,w0,w4],[w3,w2,w1,w404,w130,w0,w4],[w405,w3,w2,w1,w130,w0,w4],[w10,w3,w2,w1,w0,w181],[w162,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w406,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_6 : LevelN true s20_T 6 s20_d_6_6 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 133 [9358349809813440066,1594943871048081285,6498748120799093026,2477650383197829240,1121263854773551633,8094499128440137246,2449998939119738692,4842495573687370207,2405526934687063544,51824344340231954,7054264422393984052,34677346]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_7 : List (List Nat) := [[w3,w2,w1,w0,w182,w8],[w3,w2,w1,w407,w0,w4],[w53,w3,w2,w41,w0,w4,w8],[w3,w2,w1,w0,w183,w4,w8],[w3,w2,w1,w0,w183,w4],[w53,w10,w3,w2,w0,w4,w8],[w408,w3,w2,w1,w0,w4],[w43,w53,w10,w3,w2,w0,w4],[w10,w184,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_7 : LevelN true s20_T 6 s20_d_6_7 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 98 [1244416215017800704,17876500888365113941,13527442331555915805,9435569944078410278,3906386642660839583,1468168101091155448,1613698314096764181,1306469124722784353,2350803942880993830,4542347823]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_8 : List (List Nat) := [[w184,w3,w2,w1,w0,w4],[w12,w26,w2,w1,w0,w16,w4],[w12,w35,w26,w2,w1,w0,w4],[w3,w2,w1,w96,w0,w131,w4],[w409,w3,w2,w1,w96,w0,w4],[w3,w2,w1,w96,w0,w4,w36],[w26,w3,w2,w410,w1,w0,w4],[w123,w3,w2,w1,w0,w131,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_8 : LevelN true s20_T 6 s20_d_6_8 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 68 [9696777046553289526,2405536494789791745,11743751667420114706,15536400151127983851,14625330330061647138,4800634354141886226,2936876376141091]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_9 : List (List Nat) := [[w163,w26,w3,w2,w1,w0,w4],[w15,w2,w1,w0,w4],[w26,w2,w1,w0,w16,w4,w30],[w35,w26,w2,w1,w0,w4,w30],[w94,w26,w3,w2,w1,w0,w4],[w94,w3,w2,w1,w0,w4],[w26,w3,w185,w2,w1,w0,w4],[w3,w185,w2,w1,w0,w4],[w411,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_9 : LevelN true s20_T 6 s20_d_6_9 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 119 [16116445702970761940,16134460084030143377,16090219771248508817,17626840673617179553,16112223570576243229,15716996046761228961,16124851973934412256,8933856717962084785,338296749573719795,2158827169879556594,17519624948701075563,13767960744477810189,18261965370278609160,1373938882697259238,1777547436196069683,8447621758869811]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_10 : List (List Nat) := [[w3,w186,w2,w1,w0,w4],[w76,w26,w3,w2,w1,w0,w4],[w13,w2,w1,w0,w4,w30],[w3,w2,w1,w0,w16,w30,w8],[w10,w3,w2,w1,w0,w16,w30],[w3,w2,w1,w0,w42,w4],[w3,w2,w1,w0,w187,w30],[w3,w2,w1,w0,w167,w4],[w168,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_10 : LevelN true s20_T 6 s20_d_6_10 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 185 [13815669234235084816,3823841278694801801,17561531166546461952,1993962958493140139,12495799496207350463,5414658126987885271,14698552569060666322,13969897822314995472,14061130645709393393,4331885331085032432,16106211333285928893,1006486207076365761,13820410456152596446,1233407273726959469,13787001614646583298,17666445029831409758,9496052978657903389,18155077456888447455,125298313514071606,13970091406028648720,4545030746562310540,8067489278]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_11 : List (List Nat) := [[w132,w3,w2,w41,w1,w4],[w3,w2,w106,w1,w0,w4],[w132,w10,w3,w2,w1,w4],[w10,w3,w2,w1,w0,w112,w30],[w10,w3,w2,w106,w1,w0],[w133,w3,w2,w1,w0,w412,w4],[w37,w133,w3,w2,w1,w0,w4],[w3,w2,w1,w77,w0,w4,w30],[w3,w2,w1,w45,w0,w134,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_11 : LevelN true s20_T 6 s20_d_6_11 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 107 [4485357969574331122,6272938408877618239,13970044338118414080,10358806360119918926,3464994763316449759,85322304800555347,17829996407796504415,17942363936540030733,2098106908762234900,6036918581200056801,15513823981198837547,101866789]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_12 : List (List Nat) := [[w12,w3,w2,w45,w0,w16,w4],[w12,w35,w3,w2,w45,w0,w4],[w3,w2,w45,w0,w16,w4],[w35,w3,w2,w45,w0,w4],[w413,w3,w2,w1,w45,w0,w4],[w37,w3,w2,w1,w45,w0,w4],[w3,w2,w107,w1,w0,w134,w4],[w12,w3,w2,w107,w0,w16,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_12 : LevelN true s20_T 6 s20_d_6_12 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 73 [2157521110371790849,16101622601234227171,1055827995691711793,555928429323642727,536722062611182656,13190478373801106928,2837469035840106719,15142805150633118839,4613723542077117029]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_13 : List (List Nat) := [[w12,w169,w3,w2,w1,w0,w4],[w12,w5,w1,w0,w4],[w12,w31,w2,w1,w0,w16,w4],[w12,w35,w31,w2,w1,w0,w4],[w12,w3,w2,w1,w0,w55,w4],[w3,w2,w1,w0,w55,w4],[w12,w188,w3,w2,w1,w0,w4],[w188,w3,w2,w1,w0,w4],[w12,w3,w2,w1,w77,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_13 : LevelN true s20_T 6 s20_d_6_13 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 105 [10169958991278773712,10199961694397198895,17713184331732673419,10168557002056232221,17352240851735663071,14780234220700011292,17424364276769829071,18433760959306875396,2603328933739835149,2159701549793618191,1591566588335487006,17888602023145841458,2765217339000438301,14059670902846730594,63066018487]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_14 : List (List Nat) := [[w3,w52,w5,w1,w0,w4],[w3,w5,w1,w17,w0,w4],[w74,w3,w5,w1,w0,w4],[w108,w3,w5,w1,w0,w4],[w3,w5,w1,w0,w87,w4],[w88,w3,w5,w1,w0,w4],[w3,w5,w1,w0,w16,w4],[w35,w3,w5,w1,w0,w4],[w3,w5,w1,w0,w4,w8],[w43,w3,w5,w1,w0,w4],[w3,w5,w1,w0,w4,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_14 : LevelN true s20_T 6 s20_d_6_14 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 296 [5556878104908444523,12734122219307917067,13086768971760147965,9087684291367753398,17978615251264801547,4215614689287048733,6709787583606702559,12884655725987946975,2160568797069439200,18294149237714374404,13826578465338158621,13059579949723098621,13046696057784152886,1005828200581676472,15122810600570281928,2157419873899966646,16083365879964884783,15819750259299498624,809788951290546955,795867326816837461,16072026685212586463,16721289100769738112,16108564394268376499,10077802098388237025,17428662118367746830,652458450006948309,2157427324989159093,6248381222612622191,16113067998190754717,10060438533721422817,17428889931217755037,2157451872992222007,10312673452367142862,12734132292107099099,15803330239525359096,12618506437366166925,804189370418585355,2157734379080177003,10060209837928418270,3200700697916299866,10020034960824590187,3887504438874311643,10040048853995085675,2184441416573979611,7779983709513136143,18383113951501021663,37344349013]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_15 : List (List Nat) := [[w3,w2,w97,w0,w16,w4],[w35,w3,w2,w97,w0,w4],[w414,w3,w2,w1,w97,w0,w4],[w3,w2,w1,w97,w0,w4,w36],[w75,w3,w2,w1,w0,w4],[w31,w13,w2,w1,w0,w4],[w31,w3,w2,w1,w0,w16,w8],[w10,w31,w3,w2,w1,w0,w16],[w415,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_15 : LevelN true s20_T 6 s20_d_6_15 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 134 [1006399724252427471,1006051367328353849,4746652230163453769,7246537305298917243,11490308996289072630,17880148355103813928,1591566725048893485,3314035656728126561,206954673977089824,9159747486751604933,12499649622724900303,6698487620836205131,17582861436075243215,3311556259161307756,3312400684899572080,14128150619595434128,19701]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_16 : List (List Nat) := [[w31,w3,w2,w1,w0,w189],[w3,w186,w2,w1,w0,w8],[w95,w31,w3,w2,w1,w0,w8],[w76,w31,w3,w2,w1,w0,w4],[w13,w3,w2,w1,w0,w4,w8],[w10,w13,w3,w2,w1,w0,w4],[w13,w2,w1,w0,w4,w56],[w57,w13,w2,w1,w0,w4],[w13,w2,w1,w0,w4,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_16 : LevelN true s20_T 6 s20_d_6_16 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 144 [13772589753356041984,11534088532808172552,2158657164116559121,16095940935522066431,5407775622027475458,524401369336176482,13847996020944403157,16127440795101688292,12687448411342765570,3543754644676226545,13629214284234545069,4696675745306375234,17803537885424849631,5453146309183373613,16088212664607853346,3313262702552283410,3310729426147479489,16102369577919607985,8235804651022023568,33437905522]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_17 : List (List Nat) := [[w10,w13,w2,w1,w0,w4],[w135,w2,w1,w0,w4,w8],[w10,w135,w2,w1,w0,w4],[w63,w3,w2,w1,w0,w16,w4],[w3,w2,w1,w0,w109,w8],[w64,w3,w2,w1,w0,w16,w4],[w110,w10,w3,w2,w1,w0],[w129,w3,w2,w1,w0,w4,w36],[w20,w3,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_17 : LevelN true s20_T 6 s20_d_6_17 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 155 [13247635134601047540,15557981743496695409,10439198881763896826,1004723932796620413,1006402988718402223,16079862440566192121,17805559432203169952,17483219450044933986,7025349859191349015,5845103098696770114,1260153965900664311,13932767540799677013,2307968301044009281,17378826084847395394,17447753175559840479,16091974945128526381,3312435869019665954,18096271573108580242,16132507380429603373,16141796000922861346,3687869970191166961,1577333471]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_18 : List (List Nat) := [[w111,w3,w2,w41,w1,w0,w4],[w10,w63,w3,w2,w1,w0,w4],[w95,w63,w3,w2,w1,w0,w4],[w37,w63,w3,w2,w1,w0,w4],[w3,w2,w60,w1,w0,w4,w8],[w3,w60,w1,w0,w4,w8],[w95,w124,w3,w2,w1,w0,w4],[w64,w3,w2,w1,w0,w4,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_18 : LevelN true s20_T 6 s20_d_6_18 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 96 [5192392203616701169,11974141244173062932,334432619467950884,9281080105647263947,17556063295233645780,13200858712447476525,15578759860275165392,3220648827865135320,2485867345012252470,667957922642550731]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_19 : List (List Nat) := [[w93,w3,w2,w1,w0,w4,w8],[w175,w3,w2,w1,w0,w4,w8],[w37,w190,w3,w2,w1,w0,w4],[w43,w93,w3,w2,w1,w0,w4],[w3,w125,w2,w1,w0,w112,w4],[w126,w10,w3,w2,w1,w4],[w64,w3,w2,w1,w0,w112,w4],[w64,w3,w2,w1,w0,w4,w36]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_19 : LevelN true s20_T 6 s20_d_6_19 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 78 [3913893010889258064,17593152696378936496,17649875292725908533,16944268152248972077,3719620049131774706,3665821228702080249,5735638627094600957,2477475249349696753,41729705289270556]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6_20 : List (List Nat) := [[w10,w176,w3,w2,w1,w0,w4],[w10,w111,w3,w2,w1,w0,w4],[w3,w2,w1,w174,w0,w4],[w76,w3,w416,w2,w1,w0,w4],[w76,w417,w3,w2,w1,w0,w4],[w3,w2,w1,w418,w0,w4],[w419,w3,w2,w1,w77,w0,w4],[w420,w3,w2,w1,w77,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6_20 : LevelN true s20_T 6 s20_d_6_20 := levelStep_fast (nl := 238) (nx := s20_x_5) (decHints s20_P 96 [3246519956811428292,9292114400922370418,8151836550679036276,8445057738235312248,4837363216080396838,9732861821272210183,3699181958152249223,2234961878465194805,300500693575]) s20_cfg s20_l_5 s20_n_5 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_6 : List (List Nat) := ((((s20_d_6_0 ++ s20_d_6_1) ++ (s20_d_6_2 ++ (s20_d_6_3 ++ s20_d_6_4))) ++ ((s20_d_6_5 ++ s20_d_6_6) ++ (s20_d_6_7 ++ (s20_d_6_8 ++ s20_d_6_9)))) ++ (((s20_d_6_10 ++ s20_d_6_11) ++ (s20_d_6_12 ++ (s20_d_6_13 ++ s20_d_6_14))) ++ ((s20_d_6_15 ++ (s20_d_6_16 ++ s20_d_6_17)) ++ (s20_d_6_18 ++ (s20_d_6_19 ++ s20_d_6_20)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_6 : LevelN true s20_T 6 s20_d_6 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append s20_l_6_0 s20_l_6_1) (LevelN_append s20_l_6_2 (LevelN_append s20_l_6_3 s20_l_6_4))) (LevelN_append (LevelN_append s20_l_6_5 s20_l_6_6) (LevelN_append s20_l_6_7 (LevelN_append s20_l_6_8 s20_l_6_9)))) (LevelN_append (LevelN_append (LevelN_append s20_l_6_10 s20_l_6_11) (LevelN_append s20_l_6_12 (LevelN_append s20_l_6_13 s20_l_6_14))) (LevelN_append (LevelN_append s20_l_6_15 (LevelN_append s20_l_6_16 s20_l_6_17)) (LevelN_append s20_l_6_18 (LevelN_append s20_l_6_19 s20_l_6_20)))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_6 := toC16 s20_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_6 : 186 = s20_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_0 : List (List Nat) := [[w3,w2,w1,w0,w4,w89],[w3,w2,w1,w0,w89],[w90,w3,w2,w1,w0,w4],[w90,w3,w2,w1,w0],[w19,w3,w2,w1,w0,w4,w36],[w37,w19,w3,w2,w1,w0,w4],[w3,w2,w1,w23,w0,w16,w4],[w3,w2,w1,w23,w0,w4,w8],[w10,w3,w2,w1,w23,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_0 : LevelN true s20_T 7 s20_d_7_0 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 485 [4632878288490807764,15123422763127186144,1011060121559433697,17501070616137112840,2107932154777329873,1873572987624362452,339424861609663774,15385778697298826480,7288272689269575251,17623744312321589473,16416149873081271360,16545685530809798225,15367852397354669552,4904242282718379347,16231241974040220733,16208770872651146193,2479446815933985663,4259665635616766806,10663995306226623409,5629293602088925199,9363968246352573251,5414721704615940991,5453874533848186399,12838406080323252498,17604042139470086418,3110606491501535105,3152535083794031089,13623267896985711743,945477424830149618,5414717508664907051,17635567599085548111,8358951452920975652,16102368779210866479,8151812157136232976,7072663965535400161,8088295821321320039,1257224963884154719,3977857626131795479,1006411391510214523,9203048051640463681,264436188730507095,1157274887540375619,8308999815993112385,13218967824493778909,1015313321092452217,1662240662297762969,2589693298124485057,5]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_1 : List (List Nat) := [[w3,w2,w1,w103,w0,w4],[w104,w3,w2,w1,w0,w4],[w3,w2,w1,w23,w0,w4,w36],[w37,w3,w2,w1,w23,w0,w4],[w18,w3,w2,w1,w0,w127,w4],[w421,w3,w2,w1,w0,w4],[w18,w3,w2,w1,w0,w4,w61],[w3,w2,w1,w0,w4,w61],[w422,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_1 : LevelN true s20_T 7 s20_d_7_1 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 430 [2181140674167118051,5900928640488895877,287297187496022318,2693686544503189404,1373847605693605157,12686781851288764467,18317830742089993737,17352614684299448067,161898692647800053,4290869970008018718,6340522195983217716,9291241969023287261,17874593430108533105,1094972908774715136,69382486289157936,9213594304914460895,17438203939687065590,4107017881922974464,1144211130799353871,6985856250046116543,17762145212497457167,2450224718817464135,1108149457174986838,4615989091561836102,17596676917062017566,11093231284967760954,1691558767440415135,4960063311123333907,5383006680780851230,17298295744360497734,15050781821115529079,17099834514426272882,136364679943697908,4916820585716429808,17130828478311903537,16451029648364614007,6864545993064271568,72903316115779395,9286564187805707987,16174383128166989520,7124747456584103666,9795470214247243808,6926571826185273568,17832142649786515680,8414779151052975751,1504]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_2 : List (List Nat) := [[w18,w3,w2,w1,w62,w0,w4],[w3,w2,w1,w62,w0,w4],[w18,w3,w2,w1,w0,w16,w4],[w18,w3,w2,w1,w0,w4,w8],[w18,w10,w3,w2,w1,w0,w4],[w18,w3,w2,w1,w0,w4,w36],[w37,w18,w3,w2,w1,w0,w4],[w3,w21,w1,w0,w4],[w3,w2,w1,w54,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_2 : LevelN true s20_T 7 s20_d_7_2 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 444 [12967239868467892452,5422068181449813824,13618247849307364414,5570333126425644797,14187452619950187724,11479182058572697925,18255431180063364168,1289715410345481605,11483131183524812085,7288272674365896024,13214139611453739236,2550803647385002353,1472521426226586178,8319066910060495127,17833064993992609265,6849437859269665293,13218643211086761840,6272959425778774391,1401464196860038207,8918098419919790359,8991180599078292983,5980854467510211799,13193256041910858003,8382729662684798078,8919240583525200099,8759808099592129905,1296490475715368721,7072436987761848607,17448108571602735109,13262961211857653080,1233911608347149123,16090596160467420951,2734071233714637088,9204305615706203346,13915926136685873140,9210135150244007420,2478809317928552436,14032952491448270934,16221469758008902876,13145821450569080369,6780608403582449909,2166763081709367131,16748638670073770978,31612433]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_3 : List (List Nat) := [[w3,w2,w1,w0,w4,w423],[w3,w424,w2,w1,w0,w4],[w7,w3,w2,w1,w0,w4,w36],[w37,w7,w3,w2,w1,w0,w4],[w128,w3,w2,w1,w0,w4],[w3,w2,w41,w1,w0,w44,w4],[w3,w2,w1,w0,w44,w4,w8],[w43,w3,w2,w1,w0,w44,w4],[w10,w3,w2,w1,w0,w44,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_3 : LevelN true s20_T 7 s20_d_7_3 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 460 [4548090334111732195,1242720878537343457,16222071550002594046,12463014320866958896,1608438547686195429,2186463664451276622,14388873523277168443,13130231180691568840,4257309393832316451,2157522442867844017,5023118562512550839,16772268074256101647,1106589139894090513,1322795011465540593,1347186696569688305,14668014044287405889,17378030972695475192,7490252749827443728,4608300278325886223,2501347114724872447,17488239316087230222,12758527275852311536,3904962066365085109,17744031071495287094,12318882296321943651,3594490970245427312,7201786198123495198,3755482554812326430,17072074721324712828,10948831153229842479,18383579325952160271,8941828212464123031,14015729268949066018,14965316959191803895,11598176794120288199,5380876044549749707,2376914872957383491,17854264658893012095,15562592754590514426,9358474871801521915,18095480559993626101,9042419860034275282,1711757251275375119,9358360143493931644,17787300350316246983,8941827921864922125,4972072050907647774,17442344576145749043,3365855051706564502,12114118645397791314,16076983275867438972,9213423646143531840,18415074389185206042,1342565367]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_4 : List (List Nat) := [[w3,w2,w1,w0,w425,w4],[w426,w3,w2,w1,w0,w4],[w3,w2,w1,w130,w0,w4],[w3,w2,w1,w0,w4,w181],[w3,w2,w1,w0,w182,w4],[w53,w3,w2,w41,w1,w0,w4],[w53,w3,w2,w1,w0,w4,w8],[w43,w53,w3,w2,w1,w0,w4],[w53,w10,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_4 : LevelN true s20_T 7 s20_d_7_4 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 518 [6981530375933863395,14940781795421778915,9358287962829117531,4098945136287699291,1012411649572091406,2747492694553985288,17573923319001785902,2162257914623041228,4932641362147230690,17590534283277591739,17830647383721267997,17523373328092573490,8914561131758084658,8491570040580483003,9652373047518698992,7142133290620978676,17511687526153454050,578817203321839237,860996898912143374,7269374990235000848,10805426282484338208,4747501121881447924,10805618009643041622,2186595885126902302,10511209467432819039,16312616544550932817,18383505722547167840,13511626895736405943,13478741189224272351,12917731490573513147,17072164318164530235,9204152522593793055,17869076533321317230,18359974682301295803,9212103925222591362,1132030782361507773,70702661174164238,13155541560374309378,2248480022130130876,13407211520637523956,17316331703764724731,17508629923684088736,1269895229647993831,9169878817293709755,3149907281078904830,1006235107438521614,13524729591330995573,10589885771258867483,15739815420845845869,16116445721272685302,1004801202399685521,1689374292942249093,6822966564834934763,2303590656455750469,3364864167772095732,2027181346870246242,8051034237926632345,15409658]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_5 : List (List Nat) := [[w12,w26,w2,w1,w0,w4],[w26,w3,w2,w1,w96,w0,w4],[w3,w2,w1,w96,w0,w4],[w123,w26,w3,w2,w1,w0,w4],[w26,w3,w2,w1,w0,w131,w4],[w26,w2,w1,w0,w4,w30],[w26,w3,w2,w1,w0,w16,w4],[w35,w26,w3,w2,w1,w0,w4],[w26,w3,w2,w1,w0,w4,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_5 : LevelN true s20_T 7 s20_d_7_5 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 423 [5138400527744270563,1004830888173822862,6774786989564976974,11261747730110394596,16475661189210300225,6144069512574808112,12983881217550065453,4716475817121852234,11910513484978461120,12360036237106182059,14405028271709926718,17471407944901285241,3826302059543722269,3677950629395774453,15297235480725027508,17358051654000968178,13771525804161365033,6072275363266879300,5571198262219574853,3252195161531126239,4923613279170093780,11300954210525306795,240173171535888415,6076574522491753520,425677421129360212,17626871174591821102,352216318397767698,13488196160277403123,2251834199770232593,16069397220040000032,2251834538339649697,6861780227617669952,18067086742127833285,2742114765229346738,17996737397896514861,5314700673472764445,17499493713170412302,7346778758765626893,2477433464159263791,18187211638175825862,5765409408933498125,6896441981532594399,4975922055786268107,1010343493648429827,520105221]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_6 : List (List Nat) := [[w43,w26,w3,w2,w1,w0,w4],[w26,w3,w2,w1,w0,w4,w36],[w3,w2,w1,w0,w16,w4,w30],[w35,w3,w2,w1,w0,w4,w30],[w3,w2,w41,w1,w0,w4,w30],[w3,w2,w1,w0,w30,w8],[w10,w3,w2,w1,w0,w4,w30],[w10,w3,w2,w1,w0,w30],[w133,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_6 : LevelN true s20_T 7 s20_d_7_6 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 467 [6980302564749336400,2162519477836622601,17660193139984829941,1010214043070682514,13059301891033665013,5899839689297633891,705482802542096436,1084810118028729840,11664249693225857275,868132534414554174,18090732043759455339,1088658287041908528,6980318785574994683,2265717186979894014,372622714150544331,13628773945188334928,17596479405917196851,16074177268774805296,4327400439561830512,13920964256301406709,11528284838284754883,15126218942021881796,3403616288152334832,17743078352593097456,16139989512400283138,1010271090012713584,2256394737857459461,3412555339295223823,5827740509776035921,589691090068816129,12266748483431936479,4612460881977786172,13817315100295492576,75999393676572411,3693266159515249678,3412555339461405780,408891242247639121,12394148410763333712,17301791852751564293,6432548565933555745,5827847774075012425,12437167419835768431,8500992206932884542,8031601213141860581,8500843369133896652,3600752345291001865,7425934622764004127,16147497855746748895,3600401334234452929,14410378747176694263,2157241536434158707,187]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_7 : List (List Nat) := [[w37,w3,w2,w1,w0,w4,w30],[w132,w3,w2,w1,w4],[w12,w3,w2,w1,w45,w0,w4],[w3,w2,w1,w45,w0,w4],[w12,w3,w2,w107,w1,w0,w4],[w12,w3,w2,w1,w0,w134,w4],[w12,w31,w2,w1,w0,w4],[w12,w3,w2,w1,w0,w16,w4],[w12,w35,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_7 : LevelN true s20_T 7 s20_d_7_7 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 429 [17667891367297499956,16115269594368951707,5790450648731220336,10884619813306500352,6980680241932938064,18006479964211405408,25647157746871875,5493839249558211951,13330788972858709184,137835052590636617,1121666581131127280,8379427160589534681,5278584093586771012,13382298655656003487,698063344111302537,2026044571904352014,2157917437672948935,11463684359560000044,17356011222656217095,17429014193984815324,5606700263196871709,13677321034834129972,420181733074328825,17312083586179788851,5484804864601813228,17073153183960932832,13749378628871008740,7790652074803129593,4170434354230801120,3390053266744291134,10096495255007135202,6194103492659495391,11462147171658349359,2477285192452915062,16078415995035258630,12749914578625821377,10445132840531261983,17348082777401013300,11214519089661709341,9286243539231242783,17370471746460906962,13856465279838374941,14050156670594969876,14177826266749333773,4842691211429044500,9286243880233873307,14050156958227494083,18171914674123032159,6435191414210]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_8 : List (List Nat) := [[w12,w3,w2,w41,w1,w0,w4],[w12,w10,w3,w2,w1,w0,w4],[w12,w37,w3,w2,w1,w0,w4],[w3,w5,w1,w0,w4],[w3,w2,w1,w97,w0,w4],[w31,w3,w2,w1,w0,w16,w4],[w35,w31,w3,w2,w1,w0,w4],[w31,w3,w2,w1,w0,w4,w8],[w31,w3,w2,w1,w0,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_8 : LevelN true s20_T 7 s20_d_7_8 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 466 [16091627482898100304,1062993479636620977,235106925845941744,17654209171083448400,12817051377106015632,1184970093170197764,17673027276072816304,6726424354889226253,360384787166322437,7497913181079412229,7350631314068918512,9286233535755461122,5765951040846666582,1127296840113851888,13970128870629724169,15122820496229523255,2158299404785491441,2159992154875075917,17857299574449889117,16382364614955207965,1114448458394166040,4490362010142789877,17819882684773519605,17678255082108312588,8455071575730976332,6111346340103787969,6709790258876845836,8128839827112815467,7381664644122153228,17348467344928887795,17802644599350615891,4554335293805950035,17863168114822089781,17406658236039761776,14204104863694053232,16276005050727596117,17776889992895880210,14019951316272750417,6179006987059877557,2158666763816009669,14970260987216994157,18186140101281324277,2184801905317706765,415957409735231247,8897799484662269264,16070257216383686001,13042515794336963745,22611478105473030,11728831404623032565,17700577849008898757,11944077021994265095,4612988388508169674,572734233257632458,572208975026643423,98688768]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_9 : List (List Nat) := [[w43,w31,w3,w2,w1,w0,w4],[w10,w31,w3,w2,w1,w0],[w31,w3,w2,w1,w0,w4,w36],[w13,w3,w2,w1,w0,w4],[w13,w2,w1,w0,w4],[w135,w2,w1,w0,w4],[w3,w2,w1,w0,w16,w4,w8],[w10,w3,w2,w1,w0,w16,w4],[w3,w2,w1,w0,w109,w4],[w110,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_9 : LevelN true s20_T 7 s20_d_7_9 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 523 [7711234603931320144,12385384043638864,9042477691411091285,361815574886569409,1532654429475439902,3183583276241708357,2184578220993201125,11461086872877526047,17356695676124192665,5767405639938481657,16209961191730580981,7072405538971013407,217088539359118597,25984724173326005,1018060153751527903,5063806608757339268,4629716111303190049,3390719797453590085,11664057253231398479,2171264709345349198,12501462578727362075,17589725011481518559,2158399548407075876,2171264649488374702,16343033061042151341,2442691723363769905,2157645463881658142,17803260314304741342,8926661642408688544,1017245548742047655,4183265095582736863,1961895944189616351,1015305658941103991,17686324453604136727,7062320849167060765,2242219822309069408,1019890981658037751,1614296727561852519,16102868819502035313,18190019232448085217,6489112709397159453,1663814073392789468,5976803401744719383,1287885438609651663,3369344660255217909,9003229147047478558,17691579883903056799,2170987607182640569,5832688550282618133,1010743734973915662,580415279151186691,2747513695319229953,16108527730415947534,16312352261523699217,14553610662217457153,17501021328959734242,65154845]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_10 : List (List Nat) := [[w427,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w4,w189],[w3,w2,w1,w0,w187,w4],[w129,w3,w2,w1,w0,w4],[w3,w2,w41,w0,w4,w8],[w3,w2,w41,w1,w0,w4,w36],[w63,w3,w2,w1,w0,w4,w8],[w63,w3,w2,w1,w0,w4],[w124,w3,w2,w1,w0,w4,w8]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_10 : LevelN true s20_T 7 s20_d_7_10 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 434 [1592038204218294497,4629716111521621550,2166763851282980421,16077331567600267746,1007575824407066256,4476000649068274025,16149382564868534336,7557526218736722050,2477228717971169505,14559570938240430305,6076293032915639999,5900311519724959059,7125044634708926296,6784125445687304417,1733409359432008673,3760756807608591454,4891206401170293844,17433963391543156212,16095479001966878943,4548060983157980832,16077307418079187167,16199181720929107184,279608014193761813,17658075242110513169,17295495885474619264,1089693053818369507,361803260423245296,1010278631673299487,18143619099379052037,3504575257249893371,16186465701642861435,2157471184193616803,4818991367844573295,1029833464962382664,77690693866374721,16431088879288988737,497564474580946101,11298296705427748784,10312662659147882240,15776636844151307008,13816112744484027612,15279025854353550527,12258240042991320284,16167022165677179651,3362164828401808]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_11 : List (List Nat) := [[w10,w3,w2,w1,w0,w4,w8],[w10,w3,w2,w0,w4,w8],[w37,w3,w2,w1,w0,w4,w8],[w95,w3,w2,w1,w0,w4,w8],[w190,w3,w2,w1,w0,w4],[w43,w10,w3,w2,w0,w4],[w43,w37,w3,w2,w1,w0,w4],[w10,w3,w125,w2,w1,w0,w4],[w10,w64,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_11 : LevelN true s20_T 7 s20_d_7_11 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 380 [6320085151663388069,2158633207511954939,8354192433350246511,1017444087460098417,17356624972344072677,5972018356852594429,11893476514352853472,1708406933546802677,18131763474354667863,941235760876609360,1010219249194175984,17230208927929476646,16146936812771901307,16073270170319782160,18154536766132844001,1009570968869277223,1014119294905147627,5063701299745846404,1289212696843403842,16181185057917166654,66724919174033410,13696838308181570015,17356625255688412752,17429193401239075070,1085097096217894581,940983701428236767,206975776711909989,95333694095548240,1010219191438331984,11483509810500153829,2187112594028845661,10782455539659570591,8078839393013317861,207143174708075665,4347400053477413314,14214189342272076117,2040978214489284445,512781639856538085,5813031191116165569,10744494109549145873,5554917]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7_12 : List (List Nat) := [[w64,w3,w2,w1,w0,w4],[w10,w3,w2,w1,w0,w112,w4],[w10,w3,w2,w1,w0,w4,w36],[w111,w3,w2,w1,w0,w4],[w76,w3,w2,w1,w0,w4],[w93,w3,w2,w1,w0,w4],[w3,w2,w1,w77,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7_12 : LevelN true s20_T 7 s20_d_7_12 := levelStep_fast (nl := 186) (nx := s20_x_6) (decHints s20_P 396 [12976138144225460708,4703519713249017929,3333841593554973748,3448724753364176719,4827230085448924612,5485135795404423925,206977896263054620,3471700337611854276,6896676849580707317,206977986289476126,12745147768639504053,6156703780148477390,16093630108976473403,6921486580978766850,30668741189588514,76004819540643273,5206409719082517873,5116897598121068335,5045724032472064270,4479550208298921539,8282649810116550148,17295495884572143360,9236307180776649324,2261361667435524979,3325378533650734966,12818967558875382134,17297659723455379315,17429601223343828509,8205623659182620769,5192159717040342242,3325381720114650945,2021540390372591174,15633452550588003812,2171228563019251935,16091891835032309237,16654063091305020913,8319468123052274353,17662601033106337268,8212163422150844315,8212067112126482207,6155898912069603810,12787502948173566647,31614226]) s20_cfg s20_l_6 s20_n_6 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_7 : List (List Nat) := (((s20_d_7_0 ++ (s20_d_7_1 ++ s20_d_7_2)) ++ (s20_d_7_3 ++ (s20_d_7_4 ++ s20_d_7_5))) ++ ((s20_d_7_6 ++ (s20_d_7_7 ++ s20_d_7_8)) ++ ((s20_d_7_9 ++ s20_d_7_10) ++ (s20_d_7_11 ++ s20_d_7_12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_7 : LevelN true s20_T 7 s20_d_7 := (LevelN_append (LevelN_append (LevelN_append s20_l_7_0 (LevelN_append s20_l_7_1 s20_l_7_2)) (LevelN_append s20_l_7_3 (LevelN_append s20_l_7_4 s20_l_7_5))) (LevelN_append (LevelN_append s20_l_7_6 (LevelN_append s20_l_7_7 s20_l_7_8)) (LevelN_append (LevelN_append s20_l_7_9 s20_l_7_10) (LevelN_append s20_l_7_11 s20_l_7_12))))
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_7 := toC16 s20_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_7 : 116 = s20_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_8_0 : List (List Nat) := [[w19,w3,w2,w1,w0,w4],[w3,w2,w1,w23,w0,w4],[w18,w3,w2,w1,w0,w4],[w7,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w44,w4],[w53,w3,w2,w1,w0,w4],[w26,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w4,w30],[w12,w3,w2,w1,w0,w4],[w31,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w16,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8_0 : LevelN true s20_T 8 s20_d_8_0 := levelStep_fast (nl := 116) (nx := s20_x_7) (decHints s20_P 674 [16249235403771591697,5751644149424136545,3545516969050447389,4846523234605023969,17460277728520379923,3680304990988160915,16393979907096326881,2247036438177502080,3618149028165785103,17524226391175804466,9515571922192068448,17744432721398381756,17397163418259178228,3761713999238132792,1388027066295857937,14705852666932739260,18213524240633803761,4589746299386138950,428424026646912540,10308199201746870753,6788700561033207349,2368766625386643937,1954808033654470859,16363255642044387166,2171000978430631525,7125274225164165606,17685395983302791710,17446490199003991910,2891563997041058410,2859540744323940575,17357588681034195214,2370639652675958557,18392946352528244966,1005462832386465601,1036504062640791540,2514885439355812495,5206024796599473140,2157648491609503807,2985715165215061032,4846791569953083172,15272929121938916163,4587905758263225139,10733673870155578040,10329374597668307423,10735035458004721151,3855608557996023349,1136300255058530126,5693411692492342515,17546274303320542988,18195069951422771140,13767083905922490114,1809869879127509488,7143662711261364271,4558578452417868579,5976367918538064893,4541196186973964443,17438506161764113907,3832357876954707620,17430008028655268916,3430426773612895001,11886458471166704053,13339092891387951727,2177031926252396288,9808345834703876920,2549900385344942867,11457436969562497827,13039815720881682097,17684427353261559659,8138463981791023028,4176345331406949365,14266382290632264181,2747730228493349147,2535008315954930143,18123012013788078559,17373697675229380518,17474215602412480197,1289935985326365637,1614187637564707558,11664057144769978854,557]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_8_1 : List (List Nat) := [[w35,w3,w2,w1,w0,w4],[w3,w2,w41,w1,w0,w4],[w3,w2,w1,w0,w4,w8],[w43,w3,w2,w1,w0,w4],[w10,w3,w2,w1,w0,w4],[w3,w2,w1,w0,w4,w36],[w37,w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8_1 : LevelN true s20_T 8 s20_d_8_1 := levelStep_fast (nl := 116) (nx := s20_x_7) (decHints s20_P 429 [17402447849452548321,8002357854021411305,16041797618416684571,9358330620706954768,16857274267164286460,16857218179949027553,12245821878604009702,16074207002531331999,17053149850092048817,17402291117220175349,12249685063760970233,1593735138018025375,6481772584820411922,18315993856547443169,18018650591595690978,9358215660254637926,17632119456835878670,3941176563091921693,3421577895380509425,1022044968617772990,1088360239619629816,8063410836327756058,12816963755983229693,1345201856133374201,12616864806843847486,1589227604711837200,16248155059475309297,10961188490954995409,17856965474434531072,15690398236902718730,3834427109551828998,17713498664952659135,6786897139642617810,1015036090662002166,17722004270713336655,2448462350141821551,17382193986271120373,17532463816822181842,17396263325772477906,6466907273719386401,17415158028599214559,10319699958180159258,17458749358397660774,2241368880870210589,2427158801248819953,558198283716529704,2157805734617423344,3522393674340361804,16297104843298697442,2742941127055381120,17951113861538116070,7070195526858850276,2245881277185989621,7318897704261004025,2370687186805585182,230]) s20_cfg s20_l_7 s20_n_7 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_8 : List (List Nat) := (s20_d_8_0 ++ s20_d_8_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_8 : LevelN true s20_T 8 s20_d_8 := (LevelN_append s20_l_8_0 s20_l_8_1)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_8 := toC16 s20_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_8 : 18 = s20_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_d_9 : List (List Nat) := [[w3,w2,w1,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_9 : LevelN true s20_T 9 s20_d_9 := levelStep_fast (nl := 18) (nx := s20_x_8) (decHints s20_P 28 [7953310750902186472,17721734846459738431,4566772243880640911,17742201310440060154,51]) s20_cfg s20_l_8 s20_n_8 rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_x_9 := toC16 s20_d_9
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_n_9 : 1 = s20_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 10 := lowSearch s20_B s20_l_9 (by decide +kernel)

def stop_T : Nat := 1375586976166903036
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,18,19),(1,0,2),(2,0,4),(3,18,26),(4,3,19),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (71777214294589695,10,[4,2,1,0,5],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(71777214294589695,10,[4,2,1,0,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[13,15,18,44,49,50,56],[9,16,17,19,24,26,31,33,34,45,46,47,51,54,58])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [8192,32768,262144,17592186044416,562949953421312,1125899906842624,72057594037927936]
def stop_QM : List Nat := [512,65536,131072,524288,16777216,67108864,2147483648,8589934592,17179869184,35184372088832,70368744177664,140737488355328,2251799813685248,18014398509481984,288230376151711744]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 1 1 32767 7 15 32768 (ofL [35185445863425,1073774593]) (ofL [1152921504606846975,35184372088831]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_d_10 : List (List Nat) := [[w3,w2,w1,w0,w4,w428]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 2 [208864]) stop_cfg (LevelN_nil true stop_T 9) rfl rfl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_x_10 := toC16 stop_d_10
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 1375586976166903036
def wit : Circuit := ⟨[⟨.or, [0,1]⟩, ⟨.or, [0,2]⟩, ⟨.or, [1,2]⟩, ⟨.or, [7,3]⟩, ⟨.and, [8,9]⟩, ⟨.and, [10,4]⟩, ⟨.or, [8,5]⟩, ⟨.not, [4]⟩, ⟨.and, [5,13]⟩, ⟨.or, [14,11]⟩, ⟨.and, [6,15]⟩, ⟨.not, [16]⟩, ⟨.and, [12,17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 2) (p1 := 34) (p2 := 50) (p3 := 51) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_128049__k13

theorem PEqualNP.Outside.V_meta_128049__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1375586976166903036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1375586976166903036 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128049__k13.upper, PEqualNP.Outside.V_meta_128049__k13.lower⟩
